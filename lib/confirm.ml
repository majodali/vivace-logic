(** The checker of derivations (R10). It confirms a derivation against a theory
    and what an application knows, step by step, and shares no code with search
    or evaluation: it reads only the logic model, the interpretation and the
    outcome types.

    That something is not derivable it confirms where the derivation says how
    each rule fails ([Ruled_out]). Where it says only that a whole search found
    nothing, it cannot; nor can it a "for every" gone through on a list it
    cannot check is complete. Those are given back as taken on trust. *)

open Logic
module O = Outcome

type fault = { at : formula; says : string }

type trusted =
  | Not_derived of formula  (** "not derivable": a whole search found nothing *)
  | Range of formula  (** a quantifier over things it cannot list *)

type pattern = string * term list

type ctx = {
  theory : theory;
  known : Interpretation.t;
  mutable confirmed : ((pattern * fact list) * (string * O.failure) list) list;
      (** absences that hold by themselves *)
  mutable leans : (pattern * fact list) list;
      (** those referred back to, from inside their own explanation *)
}

exception Refused of fault

let refuse at fmt =
  Printf.ksprintf (fun says -> raise (Refused { at; says })) fmt

(** {1 Worked out values} *)

let is_function c f =
  List.exists
    (fun fn -> fn.fname = f && fn.role = Function)
    c.theory.signature.funcs

(** A term with every [Function] symbol whose value is given replaced by it. *)
let rec value c t =
  match t with
  | Apply (f, ts) -> (
      let ts = List.map (value c) ts in
      if not (is_function c f) then Apply (f, ts)
      else
        match
          List.find_opt
            (fun (v : Interpretation.function_value) ->
              v.func = f && List.map (value c) v.args = ts)
            c.known.values
        with
        | Some v -> value c v.is
        | None -> Apply (f, ts))
  | Days (n, t) -> days n (value c t)
  | t -> t

let rec worked_out c = function
  | Apply (f, ts) -> (not (is_function c f)) && List.for_all (worked_out c) ts
  | Days (_, t) -> worked_out c t
  | Var _ -> true
  | Bound _ -> false
  | Literal _ -> true

let values c f = map_terms (fun _ -> value c) f
let same c a b = equal (values c a) (values c b)

(** {1 Matching} *)

let rec walk s = function
  | Var v as t -> (
      match List.assoc_opt v.id s with Some t' -> walk s t' | None -> t)
  | Days (n, t) -> days n (walk s t)
  | t -> t

let rec apply s t =
  match walk s t with
  | Apply (f, ts) -> Apply (f, List.map (apply s) ts)
  | Days (n, t) -> days n (apply s t)
  | t -> t

let rec within v s t =
  match walk s t with
  | Var w -> w.id = v
  | Apply (_, ts) -> List.exists (within v s) ts
  | Days (_, t) -> within v s t
  | _ -> false

(** What the variables of two lists of terms must be for the lists to be the
    same, if they can be. The terms hold no [Function]. *)
let rec matching s ts us =
  match (ts, us) with
  | [], [] -> Some s
  | t :: ts, u :: us -> (
      let next =
        match (walk s t, walk s u) with
        | Var v, Var w when v.id = w.id -> Some s
        | Var v, t | t, Var v ->
            if within v.id s t then None else Some ((v.id, t) :: s)
        | Apply (f, xs), Apply (g, ys) when f = g -> matching s xs ys
        | Literal x, Literal y when x = y -> Some s
        (* So many days are taken from both sides. *)
        | Days (n, t), ((Days _ | Literal (Date_value _)) as u)
        | (Literal (Date_value _) as u), Days (n, t) ->
            matching s [ t ] [ days (-n) u ]
        | _ -> None
      in
      match next with Some s -> matching s ts us | None -> None)
  | _ -> None

(** A pattern with its variables numbered in order. *)
let numbered (f : fact) : pattern =
  let seen = ref [] in
  let rec go = function
    | Var v ->
        if not (List.mem v.id !seen) then seen := !seen @ [ v.id ];
        let rec place i = function
          | x :: r -> if x = v.id then i else place (i + 1) r
          | [] -> assert false
        in
        Bound (place 0 !seen)
    | Apply (f, ts) -> Apply (f, List.map go ts)
    | Days (n, t) -> days n (go t)
    | t -> t
  in
  let args = List.map go f.args in
  (f.pred, args)

(** {1 Steps} *)

let push_not = function
  | Not g -> Some g
  | And gs -> Some (Or (List.map (fun g -> Not g) gs))
  | Or gs -> Some (And (List.map (fun g -> Not g) gs))
  | Implies (a, b) -> Some (And [ a; Not b ])
  | Iff (a, b) -> Some (Or [ And [ a; Not b ]; And [ Not a; b ] ])
  | Forall (b, g) -> Some (Exists (b, Not g))
  | Exists (b, g) -> Some (Forall (b, Not g))
  | Atom _ -> None

let compare_values at a b =
  match (a, b) with
  | Literal (Int_value x), Literal (Int_value y) -> compare x y
  | Literal (Date_value x), Literal (Date_value y) ->
      compare (x.year, x.month, x.day) (y.year, y.month, y.day)
  | _ -> refuse at "only whole numbers and dates can be compared."

(** The truth of a comparison or equality, worked out. *)
let computed c at = function
  | Equal (a, b) ->
      let a = value c a and b = value c b in
      if a = b then true
      else if worked_out c a && worked_out c b && ground a && ground b then
        false
      else refuse at "the two sides cannot be worked out, so it is not known."
  | Less (a, b) -> compare_values at (value c a) (value c b) < 0
  | At_most (a, b) -> compare_values at (value c a) (value c b) <= 0
  | Holds _ -> refuse at "a fact is stated or derived, not worked out."

(** [path] holds the patterns ruled out of whose explanation this is part. It
    goes down through the parts of a formula, and no further: not into the
    conditions of a rule, nor into "if and only if", where a fact counts both
    ways. Everywhere else in what shows a condition false, a fact shown false is
    one that could only help the condition, so none is needed before the first
    of them is derived, and referring back is sound as it is from one fact to
    another ([absence]). *)
let rec check ?(path = []) c trusted (d : O.derivation) =
  let at = d.claim in
  let outer = path in
  let sub ?(path = outer) d = check ~path c trusted d in
  let expect ?path (d' : O.derivation) claim holds =
    if not (same c d'.claim claim) then
      refuse at "a part shows %s where %s is wanted." (Show.formula d'.claim)
        (Show.formula claim);
    if d'.holds <> holds then
      refuse at "a part shows %s %s, where it is wanted %s."
        (Show.formula d'.claim)
        (if d'.holds then "true" else "false")
        (if holds then "true" else "false");
    sub ?path d'
  in
  match d.because with
  | Stated st ->
      if not (List.memq st c.known.facts || List.mem st c.known.facts) then
        refuse at "no such fact is stated.";
      if st.fact.positive <> d.holds then
        refuse at "it is stated %s."
          (if st.fact.positive then "true" else "false");
      if not (same c d.claim (Atom (Holds st.fact.about))) then
        refuse at "the fact stated is %s." (Show.fact st.fact.about)
  | Computed -> (
      match d.claim with
      | Atom a ->
          if computed c at a <> d.holds then
            refuse at "worked out, it is %s."
              (if d.holds then "false" else "true")
      | _ -> refuse at "only an equality or a comparison is worked out.")
  | Not_derivable ->
      if d.holds then
        refuse at "\"not derivable\" shows a claim false, not true.";
      trusted := Not_derived d.claim :: !trusted
  | Ruled_out a -> (
      if d.holds then
        refuse at "\"not derivable\" shows a claim false, not true.";
      match values c d.claim with
      | Atom (Holds f) when f = a.pattern && a.but = [] ->
          absence path c trusted a
      | _ ->
          refuse at "what is shown not derivable is %s." (Show.fact a.pattern))
  | By_rule { rule; bindings; conditions } -> (
      match
        List.find_opt (fun (r : rule) -> r.rule_name = rule) c.theory.rules
      with
      | None -> refuse at "there is no rule %S." rule
      | Some r ->
          if r.conclude.positive <> d.holds then
            refuse at "rule %S concludes %s." rule
              (if r.conclude.positive then "a fact true" else "a fact false");
          let inst f = substitute bindings f in
          if not (same c d.claim (inst (Atom (Holds r.conclude.about)))) then
            refuse at "rule %S, with these bindings, concludes %s." rule
              (Show.formula (inst (Atom (Holds r.conclude.about))));
          let n = List.length r.given and k = List.length conditions in
          if k < n then
            refuse at "rule %S has %d conditions, and %d are shown." rule n k;
          (* Parts before the conditions work out the value of a function in
             the conclusion. *)
          List.iteri
            (fun i (p : O.derivation) ->
              if i < k - n then
                match (p.because, p.claim) with
                | Computed, Atom (Equal _) -> sub ~path:[] p
                | _ ->
                    refuse at "rule %S has %d conditions, and %d are shown."
                      rule n k)
            conditions;
          List.iteri
            (fun i (cond : condition) ->
              let p = List.nth conditions (k - n + i) in
              expect ~path:[] p (inst (wants cond)) true)
            r.given)
  | Instance (x, p) -> (
      match d.claim with
      | Exists (_, body) when d.holds -> expect p (instantiate x body) true
      | Forall (_, body) when not d.holds -> expect p (instantiate x body) false
      | _ ->
          refuse at
            "an example shows \"for some\" true or \"for every\" false, and \
             nothing else.")
  | Every_instance xs -> (
      let body, b =
        match d.claim with
        | Forall (b, body) when d.holds -> (body, b)
        | Exists (b, body) when not d.holds -> (body, b)
        | _ ->
            refuse at
              "going through every case shows \"for every\" true or \"for \
               some\" false, and nothing else."
      in
      List.iter (fun (x, p) -> expect p (instantiate x body) d.holds) xs;
      match b.ranges_over with
      | Named s when List.mem_assoc s c.known.things ->
          let listed = List.assoc s c.known.things in
          let gone = List.map fst xs in
          List.iter
            (fun x ->
              if not (List.mem x gone) then
                refuse at "%s is %s, and is not gone through." (Show.term x) s)
            listed
      | _ -> trusted := Range d.claim :: !trusted)
  | From_parts parts -> (
      let one () =
        match parts with
        | [ p ] -> p
        | _ ->
            refuse at "one part is wanted, and %d are shown."
              (List.length parts)
      in
      let all gs holds =
        if List.length gs <> List.length parts then
          refuse at "%d parts are wanted, and %d are shown." (List.length gs)
            (List.length parts);
        List.iter2 (fun g p -> expect p g holds) gs parts
      in
      let any gs holds =
        let p = one () in
        match List.find_opt (fun g -> same c g p.claim) gs with
        | Some g -> expect p g holds
        | None ->
            refuse at "the part shown, %s, is not one of its own."
              (Show.formula p.claim)
      in
      match (d.claim, d.holds) with
      | Atom a, h ->
          (* An atom whose functions are worked out in the parts: the last is
             the atom itself, with their values. *)
          let rec last = function
            | [ p ] -> p
            | _ :: r -> last r
            | [] -> refuse at "nothing is shown."
          in
          let p = last parts in
          List.iter (fun q -> if q != p then sub q) parts;
          expect p (Atom a) h
      | Not g, h -> (
          let p = one () in
          if same c p.claim g then expect p g (not h)
          else
            match push_not g with
            | Some g' when h -> expect p g' true
            | _ ->
                refuse at "the part shown, %s, is not what it denies."
                  (Show.formula p.claim))
      | And gs, true -> all gs true
      | And gs, false -> any gs false
      | Or gs, true -> any gs true
      | Or gs, false -> all gs false
      | Implies (a, b), true ->
          let p = one () in
          (* In "if p then p" the claim alone does not say which side it is. *)
          if same c p.claim a && not p.holds then expect p a false
          else if same c p.claim b then expect p b true
          else if same c p.claim (Not a) then expect p (Not a) true
          else expect p (And [ a; b ]) true
      | Implies (a, b), false -> (
          match parts with
          | [ pa; pb ] ->
              expect pa a true;
              expect pb b false
          | _ -> refuse at "two parts are wanted.")
      | Iff (a, b), h -> (
          match parts with
          | [ pa; pb ] ->
              expect ~path:[] pa a pa.holds;
              expect ~path:[] pb b pb.holds;
              if pa.holds = pb.holds <> h then
                refuse at "its two sides are %s."
                  (if h then "different" else "alike")
          | [ p ] when h ->
              if same c p.claim (And [ a; b ]) then
                expect ~path:[] p (And [ a; b ]) true
              else expect ~path:[] p (And [ Not a; Not b ]) true
          | _ -> refuse at "two parts are wanted.")
      | Forall (b, body), true -> expect (one ()) (Exists (b, Not body)) false
      | _ -> refuse at "nothing settles it so.")

(** That nothing matching the pattern is true but the instances given. [path]
    holds the patterns whose explanation this is part of. A fact is derived in
    some finite number of steps, so the first to be derived against such an
    explanation cannot lean on it: referring back is sound. *)
and absence path c trusted (a : O.absence) =
  let at = Atom (Holds a.pattern) in
  let key = (numbered a.pattern, a.but) in
  if List.mem a.pattern.pred c.known.open_preds then
    refuse at "%S is open: its absence cannot be read as false." a.pattern.pred;
  match a.ways with
  | None ->
      if not (List.mem key path) then
        refuse at "it is not part of its own explanation, and none is given.";
      c.leans <- key :: c.leans
  | Some ways when List.exists (fun (k, w) -> w == ways && k = key) c.confirmed
    ->
      ()
  | Some ways ->
      let sorted f = List.map (value c) f in
      List.iter
        (fun (st : Interpretation.stated) ->
          let f = st.fact.about in
          let args = sorted f.args in
          if
            st.fact.positive && f.pred = a.pattern.pred
            && matching [] a.pattern.args args <> None
            && not (List.mem { f with args } a.but)
          then refuse at "%s is stated, and is left out." (Show.fact f))
        c.known.facts;
      let outer = c.leans in
      c.leans <- [];
      List.iter
        (fun (r : rule) ->
          if r.conclude.positive && r.conclude.about.pred = a.pattern.pred then (
            let atoms =
              Atom (Holds r.conclude.about)
              :: List.filter_map
                   (fun (k : condition) ->
                     match k.test with
                     | Atom (Holds _) when k.wanted -> Some k.test
                     | _ -> None)
                   r.given
            in
            let rec has_function = function
              | Apply (f, ts) -> is_function c f || List.exists has_function ts
              | Days (_, t) -> has_function t
              | _ -> false
            in
            if
              List.exists (fun f -> List.exists has_function (terms_of f)) atoms
            then
              refuse at "rule %S has a function in it, whose value decides."
                r.rule_name;
            let ren =
              List.map
                (fun (v : var) -> (v, Var (fresh v.name v.sort)))
                (rule_vars r)
            in
            let head = List.map (substitute_term ren) r.conclude.about.args in
            match matching [] a.pattern.args head with
            | None -> ()
            | Some s -> (
                match List.assoc_opt r.rule_name ways with
                | None ->
                    refuse at "rule %S could conclude it, and is left out."
                      r.rule_name
                | Some f -> failure (key :: path) c trusted a r ren head s f)))
        c.theory.rules;
      let leans = List.filter (( <> ) key) c.leans in
      if leans = [] then c.confirmed <- (key, ways) :: c.confirmed;
      c.leans <- leans @ outer

and failure path c trusted (a : O.absence) r ren head s (f : O.failure) =
  let at = Atom (Holds a.pattern) in
  let condition i =
    match List.nth_opt r.given i with
    | None -> refuse at "rule %S has no condition %d." r.rule_name (i + 1)
    | Some k ->
        (k.wanted, map_terms (fun _ t -> apply s (substitute_term ren t)) k.test)
  in
  match f with
  | Already ->
      let gives = { a.pattern with args = List.map (apply s) head } in
      if not (List.mem gives a.but) then
        refuse at "rule %S could conclude %s, which is not among those given."
          r.rule_name (Show.fact gives)
  | Fails (i, d) ->
      let wanted, g = condition i in
      let g = if wanted then g else Not g in
      if free_vars g <> [] then
        refuse at "the condition %s of rule %S is not of one case."
          (Show.formula g) r.rule_name;
      if not (same c d.claim g) then
        refuse at "a part shows %s where %s is wanted." (Show.formula d.claim)
          (Show.formula g);
      if d.holds then
        refuse at "a part shows %s true, where it is wanted false."
          (Show.formula d.claim);
      check ~path c trusted d
  | Matching (i, b, cases) -> (
      match condition i with
      | true, Atom (Holds g) when numbered g = numbered b.pattern ->
          absence path c trusted b;
          if List.length cases <> List.length b.but then
            refuse at "%d cases are wanted, and %d are shown."
              (List.length b.but) (List.length cases);
          List.iter2
            (fun (known : fact) f ->
              match matching s g.args known.args with
              | Some s -> failure path c trusted a r ren head s f
              | None -> ())
            b.but cases
      | _, g ->
          refuse at "a part is about %s, where the condition of rule %S is %s."
            (Show.fact b.pattern) r.rule_name (Show.formula g))
  | Each_of (v, xs) -> (
      match
        ( Option.map (apply s)
            (List.find_map
               (fun ((w : var), t) -> if w.id = v.id then Some t else None)
               ren),
          v.sort )
      with
      | Some (Var w), Named n
        when List.mem_assoc n c.known.things
             && not (List.mem n c.known.open_sorts) ->
          List.iter
            (fun x ->
              match List.assoc_opt x xs with
              | Some f -> failure path c trusted a r ren head ((w.id, x) :: s) f
              | None ->
                  refuse at "%s is %s, and is not gone through." (Show.term x) n)
            (List.assoc n c.known.things)
      | _ ->
          refuse at "%s in rule %S cannot be gone through thing by thing."
            v.name r.rule_name)

(** Confirms a derivation; gives the steps taken on trust, or the first fault.
*)
let derivation theory known d =
  let trusted = ref [] in
  match check { theory; known; confirmed = []; leans = [] } trusted d with
  | () -> Ok (List.rev !trusted)
  | exception Refused f -> Error f

let answer theory known (a : O.answer) = derivation theory known a.derivation

let verdict theory known = function
  | O.True a | False a -> answer theory known a
  | Contradiction (yes, no) ->
      let at = yes.derivation.claim in
      if
        not
          (equal at no.derivation.claim
          && yes.derivation.holds && not no.derivation.holds)
      then Error { at; says = "it is not shown both true and false." }
      else
        Result.bind (answer theory known yes) (fun t ->
            Result.map (fun u -> t @ u) (answer theory known no))
  | Unknown _ -> Ok []
