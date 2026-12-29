(** The checker of derivations (R10). It confirms a derivation against a theory
    and what an application knows, step by step, and shares no code with search
    or evaluation: it reads only the logic model, the interpretation and the
    outcome types.

    One kind of step it cannot confirm alone: that something is not derivable,
    which rests on a search having covered everything. The same holds of a "for
    every" gone through on a list it cannot check is complete. Those are given
    back as taken on trust. *)

open Logic
module O = Outcome

type fault = { at : formula; says : string }

type trusted =
  | Not_derived of formula  (** "not derivable": a whole search found nothing *)
  | Range of formula  (** a quantifier over things it cannot list *)

type ctx = { theory : theory; known : Interpretation.t }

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
  | t -> t

let rec worked_out c = function
  | Apply (f, ts) -> (not (is_function c f)) && List.for_all (worked_out c) ts
  | Var _ -> true
  | Bound _ -> false
  | Literal _ -> true

let values c f = map_terms (fun _ -> value c) f
let same c a b = equal (values c a) (values c b)

(** {1 Steps} *)

let push_not = function
  | Not g -> Some g
  | And gs -> Some (Or (List.map (fun g -> Not g) gs))
  | Or gs -> Some (And (List.map (fun g -> Not g) gs))
  | Implies (a, b) -> Some (And [ a; Not b ])
  | Iff (a, b) -> Some (Or [ And [ a; Not b ]; And [ Not a; b ] ])
  | Forall (b, g) -> Some (Exists (b, Not g))
  | Atom _ | Exists _ -> None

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

let rec check c trusted (d : O.derivation) =
  let at = d.claim in
  let sub = check c trusted in
  let expect (d' : O.derivation) claim holds =
    if not (same c d'.claim claim) then
      refuse at "a part shows %s where %s is wanted." (Show.formula d'.claim)
        (Show.formula claim);
    if d'.holds <> holds then
      refuse at "a part shows %s %s, where it is wanted %s."
        (Show.formula d'.claim)
        (if d'.holds then "true" else "false")
        (if holds then "true" else "false");
    sub d'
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
                | Computed, Atom (Equal _) -> sub p
                | _ ->
                    refuse at "rule %S has %d conditions, and %d are shown."
                      rule n k)
            conditions;
          List.iteri
            (fun i (cond : condition) ->
              let p = List.nth conditions (k - n + i) in
              let want =
                inst
                  (if cond.wanted then Atom cond.atom else Not (Atom cond.atom))
              in
              expect p want true)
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
              expect pa a pa.holds;
              expect pb b pb.holds;
              if pa.holds = pb.holds <> h then
                refuse at "its two sides are %s."
                  (if h then "different" else "alike")
          | [ p ] when h ->
              if same c p.claim (And [ a; b ]) then expect p (And [ a; b ]) true
              else expect p (And [ Not a; Not b ]) true
          | _ -> refuse at "two parts are wanted.")
      | Forall (b, body), true -> expect (one ()) (Exists (b, Not body)) false
      | _ -> refuse at "nothing settles it so.")

(** Confirms a derivation; gives the steps taken on trust, or the first fault.
*)
let derivation theory known d =
  let trusted = ref [] in
  match check { theory; known } trusted d with
  | () -> Ok (List.rev !trusted)
  | exception Refused f -> Error f

let answer theory known (a : O.answer) = derivation theory known a.derivation

let verdict theory known = function
  | O.True a | False a -> answer theory known a
  | Contradiction (yes, no) ->
      Result.bind (answer theory known yes) (fun t ->
          Result.map (fun u -> t @ u) (answer theory known no))
  | Unknown _ -> Ok []
