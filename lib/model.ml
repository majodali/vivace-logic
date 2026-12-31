(** A theory worked out over what an application knows: the facts stated, the
    facts its rules derive from them, and the evaluation of any closed formula
    against the lot to true, false or unknown. Rules are worked out from the
    facts up; a rule that cannot be (it needs search) leaves what it concludes
    unknown. *)

open Logic
open Logic.Counted
module O = Outcome
module U = Unify

type tri =
  | T
  | F
  | U
  | B
      (** both: it can be shown only through a fact that is true and false (L15)
      *)

type key = string * term list
type entry = { d : O.derivation; rests : O.assumption list }

type dispute = entry * entry
(** What shows a fact true, and what shows it false. *)

type t = {
  theory : theory;
  known : Interpretation.t;
  pos : entry U.Keyed.t;  (** facts true *)
  neg : entry U.Keyed.t;  (** facts false, stated or by a rule *)
  unk : O.unknown list U.Keyed.t;
      (** facts some rule might conclude, but on conditions not known *)
  disputed : dispute U.Keyed.t;  (** facts shown both true and false *)
  unshown : O.unknown list U.Keyed.t;
      (** facts some rule might show false, but on conditions that cannot be
          worked out *)
  unshown_true : O.unknown list U.Keyed.t;
      (** facts known to be false that some rule might show true, but on such
          conditions *)
  unchecked : O.unknown list U.Keyed.t;
      (** facts shown, of which it cannot be worked out whether the opposite is
          shown too *)
  leaning : dispute U.Keyed.t;
      (** facts reached only through a disputed one, and which *)
  mutable telling : bool;
      (** in the first pass, which finds the disputed facts: one counts as true
          where it is wanted true, and as false where it is wanted false *)
  unreadable : (string, O.unknown) Hashtbl.t;
      (** predicates whose absence cannot be read as false, and why *)
  unevaluated : (string * bool, O.unknown) Hashtbl.t;
      (** predicates of which not every fact true, or with [false] not every
          fact false, can be worked out from facts alone, and why *)
  settled : (string, unit) Hashtbl.t;
      (** predicates with every fact that can be derived of them derived *)
  matches : fact list U.Keyed.t;  (** those that match a pattern *)
  listed : (string, fact list) Hashtbl.t;
      (** the facts of a settled predicate, true or not known *)
  ruling : Ruling_out.state;  (** what is ruled out so far, and why *)
  mutable truth_only : bool;
      (** while rules are tried: whether an absence need not be explained *)
  mutable stopped : bool;
  limit : int;
  mutable strata : (string * bool) list list;
  mutable worked_out : bool;
      (** whether every fact has been derived; only evaluation needs it (L13) *)
}

type r = {
  truth : tri;
  d : O.derivation option;  (** for true and false *)
  rests : O.assumption list;
  why : O.unknown list;  (** for unknown *)
  about : dispute option;  (** for both *)
}

exception Unresolved of term

let union a b = List.sort_uniq compare (a @ b)
let fact_formula (p, args) = Atom (Holds { pred = p; args })
let find_func m = Check.find_func m.theory.signature

(** {1 Terms} *)

(** A closed term as the thing it names: functions replaced by their values. *)
let rec norm m t =
  match t with
  | Literal _ -> t
  | Var _ | Bound _ -> invalid_arg "Model.norm: not closed"
  | Days (n, t) -> days n (norm m t)
  | Apply (f, ts) -> (
      let ts = List.map (norm m) ts in
      match find_func m f with
      | Some { role = Function; _ } -> (
          match
            List.find_opt
              (fun (v : Interpretation.function_value) ->
                v.func = f && List.map (norm m) v.args = ts)
              m.known.values
          with
          | Some v -> norm m v.is
          | None -> raise (Unresolved (Apply (f, ts))))
      | _ -> Apply (f, ts))

let compare_values a b =
  match (a, b) with
  | Literal (Int_value x), Literal (Int_value y) -> compare x y
  | Literal (Date_value x), Literal (Date_value y) ->
      compare (x.year, x.month, x.day) (y.year, y.month, y.day)
  | _ -> invalid_arg "Model.compare_values: not in order"

(** {1 Evaluation} *)

let known truth claim because rests =
  {
    truth;
    d = Some { O.claim; holds = truth = T; because };
    rests;
    why = [];
    about = None;
  }

let unknown why =
  {
    truth = U;
    d = None;
    rests = [];
    why = List.sort_uniq compare why;
    about = None;
  }

let both dispute =
  { truth = B; d = None; rests = []; why = []; about = Some dispute }

(** Of parts none of which settles the whole, the one it cannot do without: what
    is not known first, since it might yet settle it, then a dispute. *)
let hindrance rs =
  if List.exists (fun r -> r.truth = U) rs then
    Some (unknown (List.concat_map (fun r -> r.why) rs))
  else List.find_opt (fun r -> r.truth = B) rs

let deriv r = Option.get r.d

(** What reading [p]'s absence as false could rest on at most, used where why a
    fact is absent takes too long to work out: that it is complete, and so is
    everything the rules that conclude it read, and every sort they go through
    thing by thing. Open predicates are left out: their absence is never read as
    false. *)
let depends m p =
  let rec go seen = function
    | [] -> seen
    | q :: rest when List.mem (O.Complete_pred q) seen -> go seen rest
    | q :: rest when List.mem q m.known.open_preds ->
        (* An open predicate is never read as false: where its absence would
           matter, the result is unknown instead. So nothing rests on it. *)
        go seen rest
    | q :: rest ->
        let rules =
          List.filter
            (fun (r : rule) -> r.conclude.positive && r.conclude.about.pred = q)
            m.theory.rules
        in
        let reads =
          List.concat_map
            (fun (r : rule) ->
              List.concat_map
                (fun (c : condition) -> List.map fst (Logic.reads c.test))
                r.given)
            rules
        in
        let gone_through =
          List.concat_map
            (fun (r : rule) ->
              List.concat_map
                (fun (c : condition) ->
                  List.filter_map
                    (function
                      | Named s -> Some (O.Complete_sort s) | Value _ -> None)
                    (sorts_gone_through c.test))
                r.given)
            rules
        in
        let sorts =
          List.concat_map
            (fun (r : rule) ->
              let bound =
                List.fold_left term_vars []
                  (List.concat_map
                     (fun (f : fact) -> f.args)
                     (Ruling_out.positives r))
              in
              List.filter_map
                (fun (v : var) ->
                  match v.sort with
                  | Named s
                    when not (List.exists (fun (w : var) -> w.id = v.id) bound)
                    ->
                      Some (O.Complete_sort s)
                  | _ -> None)
                (rule_vars r))
            rules
        in
        go
          (union seen ((O.Complete_pred q :: sorts) @ gone_through))
          (rest @ reads)
  in
  go [] [ p ]

(** {2 Rules} *)

let positives = Ruling_out.positives

let rec has_function m = function
  | Apply (f, ts) -> (
      match find_func m f with
      | Some { role = Function; _ } -> true
      | _ -> List.exists (has_function m) ts)
  | Days (_, t) -> has_function m t
  | _ -> false

let listed_complete m = function
  | Named s ->
      List.mem_assoc s m.known.things && not (List.mem s m.known.open_sorts)
  | Value _ -> false

let rec has_bound = function
  | Bound _ -> true
  | Apply (_, ts) -> List.exists has_bound ts
  | Days (_, t) -> has_bound t
  | _ -> false

(** An atom with fresh variables where its bound ones stand. *)
let opened m (fa : fact) =
  let vars = Hashtbl.create 4 in
  let rec go sort t =
    match t with
    | Bound i -> (
        match Hashtbl.find_opt vars i with
        | Some v -> v
        | None ->
            let v = Var (fresh "x" sort) in
            Hashtbl.add vars i v;
            v)
    | t when not (has_bound t) -> norm m t
    | Days (n, t) -> days n (go sort t)
    | Apply (f, ts) -> (
        match find_func m f with
        | Some { role = Constructor; takes; _ } ->
            Apply (f, List.map2 go takes ts)
        | _ -> Var (fresh "x" sort))
    | t -> t
  in
  let p = Option.get (Check.find_pred m.theory.signature fa.pred) in
  { fa with args = List.map2 go p.over fa.args }

(** {2 Quantifiers over a sort that is not listed (L11)}

    A variable is bounded when only finitely many things could affect the
    answer. This is worked out from what the formula means, not how it is
    written: it is put in negation normal form, and simplified, first. *)

type extent = {
  within : (term list * O.assumption list) option;
      (** only among these, and what that rests on; [None]: not bounded *)
  gaps : O.unknown list;  (** why it is not bounded *)
  always : bool;  (** true whatever the variable is *)
}
(** Where a formula could be true, as one of its bound variables varies. *)

let within xs rests =
  {
    within = Some (List.sort_uniq compare xs, rests);
    gaps = [];
    always = false;
  }

let not_bounded gaps = { within = None; gaps; always = false }

(** The closed term that an equality gives bound variable [d], if it does. *)
let equated d x y =
  let gives x t =
    match counted x with
    | Bound i when i = d && not (has_bound t) -> Some t
    | Days (n, Bound i) when i = d && not (has_bound t) -> Some (days (-n) t)
    | _ -> None
  in
  match gives x y with Some t -> Some t | None -> gives y x

(** Whether two terms are different numbers of days from one date, whatever it
    is. *)
let a_count_apart x y =
  let from t = match counted t with Days (n, t) -> (n, t) | t -> (0, t) in
  let n, x = from x and m, y = from y in
  x = y && n <> m

(** What bound variable [d] is, where [pattern] agrees with the arguments of a
    known fact; [None] where they do not agree. *)
let standing m d pattern args =
  let rec go acc (g, a) =
    match acc with
    | None -> None
    | Some xs -> (
        match (g, a) with
        | Days (n, g), Literal _ when has_bound g -> go acc (g, days (-n) a)
        | Bound i, _ ->
            if i <> d then acc
            else if List.exists (( <> ) a) xs then None
            else Some [ a ]
        | g, _ when not (has_bound g) -> (
            match norm m g with
            | t -> if t = a then acc else None
            | exception Unresolved _ -> acc)
        | Apply (f, _), _ when (Option.get (find_func m f)).role = Function ->
            acc
        | Apply (f, gs), Apply (f', xs')
          when f = f' && List.length gs = List.length xs' ->
            List.fold_left go acc (List.combine gs xs')
        | _ -> None)
  in
  List.fold_left go (Some []) (List.combine pattern args)

(** What variable [d] is in the facts of [tables] that agree with the atom. *)
let stood_for m d ({ pred; args } : fact) keys =
  List.filter_map
    (fun (q, known) -> if q = pred then standing m d args known else None)
    keys

let keys table = U.Keyed.fold (fun k _ acc -> k :: acc) table []

(** The facts that may be true: all but those known to be false. *)
let possible m =
  keys m.pos @ keys m.unk @ keys m.leaning @ keys m.disputed @ keys m.unchecked

let may_be_true m k =
  U.Keyed.mem m.pos k || U.Keyed.mem m.unk k || U.Keyed.mem m.leaning k
  || U.Keyed.mem m.disputed k || U.Keyed.mem m.unchecked k

(** Every value [f] or a known fact, true or false, puts where its outermost
    bound variable stands. An example among them settles the answer even where
    the variable is not bounded. *)
let mentioned m f =
  let facts = possible m @ keys m.neg in
  let rec go d = function
    | Atom (Holds a) -> List.concat (stood_for m d a facts)
    | Atom (Equal (x, y)) -> (
        match equated d x y with
        | None -> []
        | Some t -> (
            match norm m t with x -> [ x ] | exception Unresolved _ -> []))
    | Atom _ -> []
    | Not g -> go d g
    | And gs | Or gs -> List.concat_map (go d) gs
    | Implies (a, b) | Iff (a, b) -> go d a @ go d b
    | Forall (_, g) | Exists (_, g) -> go (d + 1) g
  in
  List.sort_uniq compare (go 0 f)

(** Some thing of a sort, where one can be named. *)
let some_thing m = function
  | Value Int -> Some (Literal (Int_value 0))
  | Value Date ->
      Some (Literal (Date_value { year = 2000; month = 1; day = 1 }))
  | Value Text -> Some (Literal (Text_value ""))
  | Named s -> (
      match List.assoc_opt s m.known.things with
      | Some xs -> List.nth_opt xs 0
      | None ->
          List.find_map
            (fun f ->
              if f.gives = Named s && f.takes = [] && f.role = Constructor then
                Some (Apply (f.fname, []))
              else None)
            m.theory.signature.funcs)

(** Whether nothing in [f] is bound outside it. *)
let is_closed f =
  let ok = ref true in
  ignore
    (map_terms
       (fun d ->
         Logic.within (function
           | Bound i when i >= d ->
               ok := false;
               None
           | _ -> None))
       f);
  !ok

(** A predicate a condition on this sort could use, to suggest one. *)
let predicate_over m sort =
  List.find_opt (fun p -> List.mem sort p.over) m.theory.signature.preds

let opposite = function T -> F | F -> T | t -> t

(** [g] of each in turn, up to the first that [settles] it all. *)
let up_to settles g xs =
  let rec go done_ = function
    | [] -> Ok (List.rev done_)
    | x :: rest ->
        let y = g x in
        if settles y then Error y else go (y :: done_) rest
  in
  go [] xs

(** The truth of a closed formula, and why. [want], true or false, matters only
    in the first pass: a fact shown both true and false counts there as what
    would make the whole what is wanted, so that what can be shown is found. *)
let rec ev want m f : r =
  match f with
  | Atom (Holds { pred; args }) -> (
      match List.map (norm m) args with
      | exception Unresolved t -> unknown [ No_value t ]
      | args' ->
          let r = lookup want m (pred, args') in
          if args' = args || r.truth = U || r.truth = B then r
          else known r.truth f (From_parts [ deriv r ]) r.rests)
  | Atom (Equal (a, b)) -> (
      match (norm m a, norm m b) with
      | exception Unresolved t -> unknown [ No_value t ]
      | a', b' -> known (if a' = b' then T else F) f Computed [])
  | Atom (Less (a, b)) -> order m f a b (fun c -> c < 0)
  | Atom (At_most (a, b)) -> order m f a b (fun c -> c <= 0)
  | Not g -> (
      let r = ev (opposite want) m g in
      match r.truth with
      | U | B -> r
      | t -> known (if t = T then F else T) f (From_parts [ deriv r ]) r.rests)
  | And gs -> junction want m f gs F
  | Or gs -> junction want m f gs T
  | Implies (a, b) -> (
      let ra = ev (opposite want) m a in
      if ra.truth = F then known T f (From_parts [ deriv ra ]) ra.rests
      else
        let rb = ev want m b in
        if rb.truth = T then known T f (From_parts [ deriv rb ]) rb.rests
        else
          match hindrance [ ra; rb ] with
          | Some r -> r
          | None ->
              known F f
                (From_parts [ deriv ra; deriv rb ])
                (union ra.rests rb.rests))
  | Iff (a, b) -> (
      let ra, rb = sides want m a b in
      match hindrance [ ra; rb ] with
      | Some r -> r
      | None ->
          known
            (if ra.truth = rb.truth then T else F)
            f
            (From_parts [ deriv ra; deriv rb ])
            (union ra.rests rb.rests))
  | Forall (b, body) -> quantified want m f b body F
  | Exists (b, body) -> quantified want m f b body T

(** The two sides of "if and only if": each counts both ways, so where a fact
    may be taken either way every pair is tried. *)
and sides want m a b =
  let as_it_is = (ev T m a, ev T m b) in
  if not m.telling then as_it_is
  else
    let fits ((ra : r), (rb : r)) =
      hindrance [ ra; rb ] = None && ra.truth = rb.truth = (want = T)
    in
    let others () =
      let a' = ev F m a and b' = ev F m b in
      [ (a', b'); (fst as_it_is, b'); (a', snd as_it_is) ]
    in
    if fits as_it_is then as_it_is
    else Option.value ~default:as_it_is (List.find_opt fits (others ()))

and order m f a b holds =
  match (norm m a, norm m b) with
  | exception Unresolved t -> unknown [ No_value t ]
  | a', b' ->
      known (if holds (compare_values a' b') then T else F) f Computed []

(** [decisive] is the truth that settles the whole when one part has it: false
    for and, true for or. *)
and junction want m f gs decisive =
  match up_to (fun r -> r.truth = decisive) (ev want m) gs with
  | Error r -> known decisive f (From_parts [ deriv r ]) r.rests
  | Ok rs -> (
      match hindrance rs with
      | Some r -> r
      | None ->
          known
            (if decisive = F then T else F)
            f
            (From_parts (List.map deriv rs))
            (List.fold_left (fun a r -> union a r.rests) [] rs))

and quantified want m f b body decisive =
  let over things complete =
    match
      up_to
        (fun (_, r) -> r.truth = decisive)
        (fun x -> (x, ev want m (instantiate x body)))
        things
    with
    | Error (x, r) -> known decisive f (Instance (x, deriv r)) r.rests
    | Ok rs -> (
        let unknowns = List.concat_map (fun (_, r) -> r.why) rs in
        match (complete, hindrance (List.map snd rs)) with
        | Error why, _ -> unknown (why @ unknowns)
        | Ok _, Some r -> r
        | Ok rest, None ->
            known
              (if decisive = F then T else F)
              f
              (Every_instance (List.map (fun (x, r) -> (x, deriv r)) rs))
              (List.fold_left (fun a (_, r) -> union a r.rests) rest rs))
  in
  match b.ranges_over with
  | Named s when List.mem_assoc s m.known.things ->
      over
        (List.assoc s m.known.things)
        (if List.mem s m.known.open_sorts then Error [ O.Open_sort s ]
         else Ok [ O.Complete_sort s ])
  | sort when is_closed (Transform.simplify body) && some_thing m sort <> None
    ->
      (* The variable does not stand in it: any one thing will do. *)
      over (Option.to_list (some_thing m sort)) (Ok [])
  | sort -> (
      (* What would settle it at once: an example, or a counterexample. *)
      let bare f = Transform.simplify (Transform.nnf f) in
      let settling = bare (if decisive = F then Not body else body) in
      let nothing =
        O.Not_bounded
          { variable = b.hint; sort; such_as = predicate_over m sort }
      in
      let wanted = if want = decisive then T else F in
      let e = extent wanted m nothing 0 settling in
      match e.within with
      | Some (xs, rests) -> over xs (Ok rests)
      | None ->
          let any =
            if e.always then Option.to_list (some_thing m sort) else []
          in
          over
            (List.sort_uniq compare (any @ mentioned m (bare body)))
            (Error e.gaps))

(** Where [f], in negation normal form, could be true as bound variable [d]
    varies. [nothing] is the reason given where nothing bounds it. *)
and extent want m nothing d f =
  let none = not_bounded [ nothing ] in
  match f with
  | _ when is_closed f -> (
      let r = ev want m f in
      match r.truth with
      | F -> within [] r.rests
      | T | B -> { none with always = true }
      | U -> not_bounded r.why)
  | Atom (Holds a) -> (
      let found = stood_for m d a (possible m) in
      let bounded rests =
        (* Where [d] does not stand in the atom, it only rules everything out
           when no fact agrees with it. *)
        if List.mem [] found then none else within (List.concat found) rests
      in
      if m.stopped then not_bounded [ Search_stopped Facts ]
      else
        match absent m (opened m a) with
        | Some (_, rests) -> bounded rests
        | None -> (
            match
              (Hashtbl.find_opt m.unreadable a.pred, never m (opened m a))
            with
            | None, _ -> bounded (depends m a.pred)
            | Some _, Some rests -> bounded rests
            | Some why, None -> not_bounded [ why ])
        | exception Unresolved t -> not_bounded [ No_value t ])
  | Atom (Equal (x, y)) when counted x = counted y ->
      { none with always = true }
  | Atom (Equal (x, y)) when a_count_apart x y -> within [] []
  | Atom (Equal (x, y)) -> (
      match equated d x y with
      | None -> none
      | Some t -> (
          match norm m t with
          | x -> within [ x ] []
          | exception Unresolved t -> not_bounded [ No_value t ]))
  | And gs -> (
      let es = List.map (extent want m nothing d) gs in
      match List.find_opt (fun e -> e.within <> None) es with
      | Some e -> e
      | None ->
          (* One part that would bound it, were it known, says more than the
             parts that never could. *)
          let telling =
            List.filter (fun e -> not (List.mem nothing e.gaps)) es
          in
          {
            within = None;
            gaps =
              List.concat_map
                (fun e -> e.gaps)
                (if telling = [] then es else telling);
            always = List.for_all (fun e -> e.always) es;
          })
  | Or gs ->
      let es = List.map (extent want m nothing d) gs in
      if List.for_all (fun e -> e.within <> None) es then
        let parts = List.filter_map (fun e -> e.within) es in
        within
          (List.concat_map fst parts)
          (List.fold_left (fun a (_, r) -> union a r) [] parts)
      else
        {
          within = None;
          gaps = List.concat_map (fun e -> e.gaps) es;
          always = List.exists (fun e -> e.always) es;
        }
  | Exists (b, g) ->
      let e = extent want m nothing (d + 1) g in
      { e with always = e.always && some_thing m b.ranges_over <> None }
  | Forall (b, g) ->
      (* Over nothing, "for every" is true whatever [d] is. *)
      let e = extent want m nothing (d + 1) g in
      if some_thing m b.ranges_over <> None then e
      else { none with always = e.always }
  | _ -> none

(** Whether [p] belongs to the circle of rules being worked out. *)
and in_the_making m p =
  (not (Hashtbl.mem m.settled p)) && not (List.mem p m.known.open_preds)

(** A fact, from those worked out. *)
and lookup want m key =
  let shown truth (e : entry) =
    { truth; d = Some e.d; rests = e.rests; why = []; about = None }
  in
  let p = fst key in
  let ( let- ) found otherwise =
    match found with Some r -> r | None -> otherwise ()
  in
  let- () = Option.map both (U.Keyed.find_opt m.disputed key) in
  let- () =
    Option.map
      (fun why -> unknown (O.Not_checked (fact_formula key) :: why))
      (U.Keyed.find_opt m.unchecked key)
  in
  let false_ () = Option.map (shown F) (U.Keyed.find_opt m.neg key) in
  let- () = if m.telling && want = F then false_ () else None in
  let- () = Option.map (shown T) (U.Keyed.find_opt m.pos key) in
  let- () = false_ () in
  let- () = Option.map unknown (U.Keyed.find_opt m.unk key) in
  let- () = Option.map both (U.Keyed.find_opt m.leaning key) in
  match Hashtbl.find_opt m.unreadable p with
  | Some why when m.stopped -> unknown [ why ]
  | None when m.stopped -> unknown [ O.Search_stopped Facts ]
  | None when m.truth_only -> known F (fact_formula key) Not_derivable []
  | Some _ when m.truth_only && in_the_making m p ->
      (* Nothing shows it so far. If that stays so, whether it is false is asked
         once its circle of rules is worked out ([readability]). *)
      known F (fact_formula key) Not_derivable []
  | unreadable -> (
      let fa : fact = { pred = p; args = snd key } in
      match absent m fa with
      | Some (a, rests) -> known F (fact_formula key) (Ruled_out a) rests
      | None -> (
          match (unreadable, never m fa) with
          | None, _ -> known F (fact_formula key) Not_derivable (depends m p)
          | Some _, Some rests -> known F (fact_formula key) Not_derivable rests
          | Some why, None -> unknown [ why ]))

(** {2 Ruling out (L12)} *)

(** Why nothing more matching a pattern is true, from the facts worked out. *)
and absent m fa = ruling_out m Ruling_out.absent fa

(** Whether nothing more is, where why takes too long to say. *)
and never m fa = ruling_out m Ruling_out.never fa

and ruling_out : 'a. t -> (Ruling_out.source -> fact -> 'a) -> fact -> 'a =
 fun m ask fa ->
  let truth_only = m.truth_only in
  m.truth_only <- false;
  let found = ask (source m) fa in
  m.truth_only <- truth_only;
  found

and source m : Ruling_out.source =
  {
    theory = m.theory;
    has_function = has_function m;
    listed =
      (function
      | Named s as sort when listed_complete m sort ->
          Some (List.assoc s m.known.things)
      | _ -> None);
    readable =
      (fun p -> Hashtbl.mem m.settled p && not (List.mem p m.known.open_preds));
    instances = (fun fa -> Some (instances m fa));
    why_false =
      (fun f ->
        let r = ev T m f in
        if r.truth = F then Some (deriv r, r.rests) else None);
    state = m.ruling;
  }

(** The known facts that match a pattern, true or not known to be false. Of a
    settled predicate, so they are found once. *)
and instances m (fa : fact) =
  if List.for_all ground fa.args then
    let k = (fa.pred, fa.args) in
    if may_be_true m k then [ fa ] else []
  else if not (Hashtbl.mem m.settled fa.pred) then []
  else
    let key = U.variant fa in
    match U.Keyed.find_opt m.matches key with
    | Some found -> found
    | None ->
        let all =
          match Hashtbl.find_opt m.listed fa.pred with
          | Some all -> all
          | None ->
              let all =
                possible m
                |> List.filter (fun (p, _) -> p = fa.pred)
                |> List.sort_uniq compare
                |> List.map (fun (pred, args) : fact -> { pred; args })
              in
              Hashtbl.replace m.listed fa.pred all;
              all
        in
        let found =
          List.filter
            (fun (f : fact) ->
              Result.is_ok
                (U.unify_all m.theory.signature U.empty fa.args f.args))
            all
        in
        U.Keyed.replace m.matches key found;
        found

let eval m f = ev T m f

(** {1 Working out the rules} *)

(** Why a rule cannot find every instance that might fire, if it cannot.
    [unread] says why not every fact of a predicate is known, if so. *)
let obstacle m unread (r : rule) =
  let pos = positives r in
  match List.find_map (fun (f : fact) -> unread f.pred) pos with
  | Some w -> Some w
  | None ->
      if
        List.exists (has_function m)
          (r.conclude.about.args
          @ List.concat_map (fun (f : fact) -> f.args) pos)
      then Some (O.Rule_not_evaluated r.rule_name)
      else
        let bound =
          List.fold_left term_vars []
            (List.concat_map (fun (f : fact) -> f.args) pos)
        in
        List.find_map
          (fun (v : var) ->
            if
              List.exists (fun (w : var) -> w.id = v.id) bound
              || listed_complete m v.sort
            then None
            else
              match v.sort with
              | Named s when List.mem_assoc s m.known.things ->
                  Some (O.Open_sort s)
              | _ -> Some (O.Rule_not_evaluated r.rule_name))
          (rule_vars r)

(** What a rule reads, by way of "for every" or "for some", of the circle of
    rules that its conclusion belongs to. *)
let read_in_circle m (r : rule) =
  let head = (r.conclude.about.pred, r.conclude.positive) in
  let circle =
    Option.value ~default:[] (List.find_opt (List.mem head) m.strata)
  in
  List.concat_map
    (fun (c : condition) ->
      match c.test with
      | Atom _ -> []
      | _ ->
          List.filter
            (fun (p, helps) -> List.mem (p, helps) circle)
            (reads (wants c)))
    r.given

(** A predicate's absence reads as false unless it is open or a rule that
    concludes it cannot be worked out in full. Nor where a "for every" in a rule
    leads round to one of these: while they are worked out together, what is not
    known of the one does not reach the other. *)
let readability m =
  List.iter
    (fun p -> Hashtbl.replace m.unreadable p (O.Open_pred p))
    m.known.open_preds;
  let either found others table =
    match found with
    | Some _ -> found
    | None -> List.find_map (Hashtbl.find_opt table) others
  in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun (r : rule) ->
        let p = r.conclude.about.pred and around = read_in_circle m r in
        (if r.conclude.positive && not (Hashtbl.mem m.unreadable p) then
           match
             either
               (obstacle m (Hashtbl.find_opt m.unreadable) r)
               (List.filter_map
                  (fun (q, t) -> if t then Some q else None)
                  around)
               m.unreadable
           with
           | Some w ->
               Hashtbl.replace m.unreadable p w;
               changed := true
           | None -> ());
        let node = (p, r.conclude.positive) in
        if not (Hashtbl.mem m.unevaluated node) then
          match
            either
              (obstacle m (fun q -> Hashtbl.find_opt m.unevaluated (q, true)) r)
              around m.unevaluated
          with
          | Some w when O.of_method w ->
              Hashtbl.replace m.unevaluated node w;
              changed := true
          | _ -> ())
      m.theory.rules
  done

(** {2 Strata} *)

type node = string * bool

(** Edges from what a rule concludes to what it reads; [false] where it reads an
    absence as false. *)
let edges m =
  List.concat_map
    (fun (r : rule) ->
      let head = (r.conclude.about.pred, r.conclude.positive) in
      List.concat_map
        (fun (p, helps) ->
          if helps then [ (head, (p, true), true, r) ]
          else
            (* An open predicate's absence is never read as false, so reading it
               cannot go round a cycle unsoundly; it must still be worked out
               first. *)
            [
              (head, (p, false), true, r);
              (head, (p, true), List.mem p m.known.open_preds, r);
            ])
        (List.concat_map (fun c -> Logic.reads (wants c)) r.given))
    m.theory.rules

(** Strongly connected components, each after those it depends on. *)
let components (nodes : node list) succ =
  let index = Hashtbl.create 16 and low = Hashtbl.create 16 in
  let on = Hashtbl.create 16
  and stack = ref []
  and n = ref 0
  and out = ref [] in
  let rec visit v =
    Hashtbl.replace index v !n;
    Hashtbl.replace low v !n;
    incr n;
    stack := v :: !stack;
    Hashtbl.replace on v ();
    List.iter
      (fun w ->
        if not (Hashtbl.mem index w) then (
          visit w;
          Hashtbl.replace low v (min (Hashtbl.find low v) (Hashtbl.find low w)))
        else if Hashtbl.mem on w then
          Hashtbl.replace low v
            (min (Hashtbl.find low v) (Hashtbl.find index w)))
      (succ v);
    if Hashtbl.find low v = Hashtbl.find index v then
      let rec pop acc =
        match !stack with
        | w :: rest ->
            stack := rest;
            Hashtbl.remove on w;
            if w = v then w :: acc else pop (w :: acc)
        | [] -> acc
      in
      out := pop [] :: !out
  in
  List.iter (fun v -> if not (Hashtbl.mem index v) then visit v) nodes;
  List.rev !out

(** {2 Firing} *)

let rec match_term m s p g =
  match p with
  | Var v -> (
      match List.find_opt (fun ((w : var), _) -> w.id = v.id) s with
      | Some (_, t) -> if t = g then Some s else None
      | None -> Some (s @ [ (v, g) ]))
  | (Apply _ | Days _) when has_function m p -> (
      match norm m (substitute_term s p) with
      | t -> if t = g then Some s else None
      | exception _ -> None)
  | Apply (f, ps) -> (
      match g with
      | Apply (f', gs) when f = f' && List.length ps = List.length gs ->
          List.fold_left2
            (fun acc p g -> Option.bind acc (fun s -> match_term m s p g))
            (Some s) ps gs
      | _ -> None)
  | Literal _ -> if p = g then Some s else None
  | Days (n, p) -> match_term m s p (days (-n) g)
  | Bound _ -> None

let count m =
  U.Keyed.length m.pos + U.Keyed.length m.neg + U.Keyed.length m.unk
  + U.Keyed.length m.unshown + U.Keyed.length m.leaning

(** Fires every instance of [r] once against the facts in [seen]. Gives whether
    anything new was derived. *)
let fire m seen (r : rule) =
  let changed = ref false in
  let rec join s = function
    | [] -> [ s ]
    | (f : fact) :: rest ->
        List.concat_map
          (fun args ->
            match
              List.fold_left2
                (fun acc p g -> Option.bind acc (fun s -> match_term m s p g))
                (Some s) f.args args
            with
            | Some s' -> join s' rest
            | None -> [])
          (Option.value ~default:[] (Hashtbl.find_opt seen f.pred))
  in
  let rec spread s = function
    | [] -> [ s ]
    | (v : var) :: rest -> (
        if List.exists (fun ((w : var), _) -> w.id = v.id) s then spread s rest
        else
          match v.sort with
          | Named n when List.mem_assoc n m.known.things ->
              List.concat_map
                (fun x -> spread (s @ [ (v, x) ]) rest)
                (List.assoc n m.known.things)
          | _ -> [])
  in
  let instances =
    List.concat_map (fun s -> spread s (rule_vars r)) (join [] (positives r))
  in
  List.iter
    (fun s ->
      if count m > m.limit then m.stopped <- true
      else
        let tried truth_only =
          m.truth_only <- truth_only;
          let rs =
            List.map (fun c -> eval m (substitute s (wants c))) r.given
          in
          m.truth_only <- false;
          rs
        in
        let rs = tried true in
        match
          List.map (fun t -> norm m (substitute_term s t)) r.conclude.about.args
        with
        | exception Unresolved _ -> ()
        | args -> (
            let key = (r.conclude.about.pred, args) in
            let table = if r.conclude.positive then m.pos else m.neg in
            if List.for_all (fun x -> x.truth = T) rs then (
              if not (U.Keyed.mem table key) then (
                changed := true;
                (* Only what is derived needs its reasons. *)
                let rs = tried false in
                U.Keyed.replace table key
                  {
                    d =
                      {
                        claim = fact_formula key;
                        holds = r.conclude.positive;
                        because =
                          By_rule
                            {
                              rule = r.rule_name;
                              bindings = s;
                              conditions = List.map deriv rs;
                            };
                      };
                    rests = List.fold_left (fun a x -> union a x.rests) [] rs;
                  }))
            else if
              (not (List.exists (fun x -> x.truth = F) rs))
              && not (U.Keyed.mem table key)
            then
              let note table why =
                let old =
                  Option.value ~default:[] (U.Keyed.find_opt table key)
                in
                U.Keyed.replace table key (union old why)
              in
              if (not r.conclude.positive) || U.Keyed.mem m.neg key then
                match
                  List.filter O.of_method
                    (List.concat_map (fun (x : r) -> x.why) rs)
                with
                | [] -> ()
                | why ->
                    note
                      (if r.conclude.positive then m.unshown_true else m.unshown)
                      why
              else
                match hindrance rs with
                | Some { truth = B; about = Some dispute; _ } ->
                    if not (U.Keyed.mem m.leaning key) then
                      U.Keyed.replace m.leaning key dispute
                | Some r -> note m.unk r.why
                | None -> ()))
    instances;
  !changed

let saturate m (component : node list) =
  let rules =
    List.filter
      (fun (r : rule) ->
        List.mem (r.conclude.about.pred, r.conclude.positive) component)
      m.theory.rules
  in
  let of_mine ?(positive = true) table =
    let mine (p, _) = List.mem (p, positive) component in
    List.sort compare
      (U.Keyed.fold
         (fun k x acc -> if mine k then (k, x) :: acc else acc)
         table [])
  in
  (* What is not known, and what is reached only through a disputed fact. *)
  let unsure () =
    ( of_mine m.unk,
      List.map fst (of_mine m.leaning),
      of_mine ~positive:false m.unshown,
      of_mine m.unshown_true )
  in
  let round () =
    let seen = Hashtbl.create 16 in
    let add (p, args) _ =
      Hashtbl.replace seen p
        (args :: Option.value ~default:[] (Hashtbl.find_opt seen p))
    in
    List.iter (fun k -> add k ()) (possible m);
    List.fold_left (fun acc r -> fire m seen r || acc) false rules
  in
  let clear () =
    List.iter (fun (k, _) -> U.Keyed.remove m.unk k) (of_mine m.unk);
    List.iter
      (fun (k, _) -> U.Keyed.remove m.unshown k)
      (of_mine ~positive:false m.unshown);
    List.iter
      (fun (k, _) -> U.Keyed.remove m.unshown_true k)
      (of_mine m.unshown_true);
    List.iter (fun (k, _) -> U.Keyed.remove m.leaning k) (of_mine m.leaning)
  in
  (* First every fact, true or false. *)
  while (not m.stopped) && round () do
    clear ()
  done;
  (* Then what is not known, from nothing up: a fact not known makes what
     follows from it so in the next round, round a cycle of rules too. *)
  clear ();
  let continue = ref (rules <> []) in
  while !continue && not m.stopped do
    let before = unsure () in
    let changed = round () in
    continue := changed || unsure () <> before
  done;
  List.iter
    (fun (p, positive) -> if positive then Hashtbl.replace m.settled p ())
    component

(** {1 Building} *)

(** A model, checked and ready to be asked. Nothing is derived yet: search works
    back from its goal, and evaluation derives everything when first asked. *)
let build ?(limit = 100_000) (theory : theory) (known : Interpretation.t) =
  let sg = theory.signature in
  match Check.theory theory @ Check.interpretation sg known with
  | _ :: _ as faults -> Error faults
  | [] -> (
      let m =
        {
          theory;
          known;
          pos = U.Keyed.create 64;
          neg = U.Keyed.create 64;
          unk = U.Keyed.create 16;
          unshown = U.Keyed.create 16;
          unshown_true = U.Keyed.create 16;
          unchecked = U.Keyed.create 16;
          disputed = U.Keyed.create 16;
          leaning = U.Keyed.create 16;
          telling = false;
          unreadable = Hashtbl.create 16;
          unevaluated = Hashtbl.create 16;
          settled = Hashtbl.create 16;
          listed = Hashtbl.create 16;
          matches = U.Keyed.create 64;
          ruling = Ruling_out.fresh_state ();
          truth_only = false;
          stopped = false;
          limit;
          strata = [];
          worked_out = false;
        }
      in
      let faults = ref [] in
      List.iter
        (fun (st : Interpretation.stated) ->
          match List.map (norm m) st.fact.about.args with
          | exception Unresolved t ->
              faults :=
                !faults
                @ [
                    {
                      Check.at = "the stated fact " ^ Show.fact st.fact.about;
                      says =
                        Printf.sprintf
                          "the value of %s is not given, so what the fact is \
                           about cannot be told."
                          (Show.term t);
                    };
                  ]
          | args ->
              let key = (st.fact.about.pred, args) in
              let table = if st.fact.positive then m.pos else m.neg in
              if not (U.Keyed.mem table key) then
                U.Keyed.replace table key
                  {
                    d =
                      {
                        claim = fact_formula key;
                        holds = st.fact.positive;
                        because = Stated st;
                      };
                    rests = [];
                  })
        known.facts;
      let es = edges m in
      let nodes =
        List.concat_map
          (fun (p : pred) -> [ (p.pname, true); (p.pname, false) ])
          sg.preds
      in
      let succ v =
        List.filter_map (fun (a, b, _, _) -> if a = v then Some b else None) es
      in
      let comps = components nodes succ in
      List.iter
        (fun comp ->
          List.iter
            (fun (a, b, positive, (r : rule)) ->
              if (not positive) && List.mem a comp && List.mem b comp then
                faults :=
                  !faults
                  @ [
                      {
                        Check.at = Printf.sprintf "rule %S" r.rule_name;
                        says =
                          (if fst a = fst b then
                             Printf.sprintf
                               "%S is concluded where %S itself is not \
                                derivable."
                               (fst a) (fst a)
                           else
                             Printf.sprintf
                               "%S is concluded where %S is not derivable, and \
                                %S depends on %S in turn."
                               (fst a) (fst b) (fst b) (fst a))
                          ^ Printf.sprintf
                              " What is not derived cannot be read as false \
                               while it is still being worked out. %s"
                              (if
                                 List.exists
                                   (fun p -> p.pname = fst b && p.worked_out)
                                   sg.preds
                               then "Break the cycle."
                               else
                                 Printf.sprintf
                                   "Mark %S open, or break the cycle." (fst b));
                      };
                    ])
            es)
        comps;
      match !faults with
      | _ :: _ -> Error (List.sort_uniq compare !faults)
      | [] ->
          m.strata <- comps;
          Ok m)

(** Forgets all but the facts, true and false. *)
let forget_unsure m =
  U.Keyed.reset m.unk;
  U.Keyed.reset m.unshown;
  U.Keyed.reset m.unshown_true;
  U.Keyed.reset m.leaning;
  Ruling_out.forget m.ruling;
  U.Keyed.reset m.matches;
  Hashtbl.reset m.listed;
  Hashtbl.reset m.settled

(** Saturates every component. A fact may be shown false only after others were
    left not known, or leaning on a dispute, because of it: then once more,
    knowing it. Not all that was read as not known is noted as such, so where
    there may be any such thing, any fact newly shown false will do. *)
let rec saturate_all m =
  let before = U.Keyed.length m.neg in
  List.iter (saturate m) m.strata;
  let late table =
    U.Keyed.fold (fun k _ found -> found || U.Keyed.mem m.neg k) table false
  in
  let unnoted () =
    U.Keyed.length m.neg > before
    && (m.known.open_preds <> []
       || Hashtbl.length m.unreadable > 0
       || U.Keyed.length m.unk + U.Keyed.length m.leaning > 0)
  in
  if (not m.stopped) && (late m.unk || late m.leaning || unnoted ()) then (
    forget_unsure m;
    saturate_all m)

(** Facts shown one way, where whether they are shown the other way too cannot
    be worked out. *)
let find_unchecked m =
  let concluded = List.map (fun (r : rule) -> r.conclude) m.theory.rules in
  let look shown other ~positive =
    let why ((p, _) as k) =
      List.filter O.of_method
        (Option.value ~default:[] (U.Keyed.find_opt other k)
        @ Option.to_list (Hashtbl.find_opt m.unevaluated (p, positive))
        @
        if
          m.stopped
          && List.exists
               (fun (c : conclusion) ->
                 c.positive = positive && c.about.pred = p)
               concluded
        then [ O.Search_stopped Facts ]
        else [])
    in
    U.Keyed.iter
      (fun k _ ->
        if not (U.Keyed.mem m.disputed k) then
          match why k with
          | [] -> ()
          | why -> U.Keyed.replace m.unchecked k (List.sort_uniq compare why))
      shown
  in
  look m.pos m.unshown ~positive:false;
  look m.neg m.unshown_true ~positive:true

(** Derives every fact, from the stated ones up, the first time it is asked for.
*)
let work_out m =
  if not m.worked_out then (
    m.worked_out <- true;
    readability m;
    m.telling <- true;
    saturate_all m;
    m.telling <- false;
    U.Keyed.iter
      (fun k p ->
        match U.Keyed.find_opt m.neg k with
        | Some n -> U.Keyed.replace m.disputed k (p, n)
        | None -> ())
      m.pos;
    find_unchecked m;
    if U.Keyed.length m.disputed > 0 || U.Keyed.length m.unchecked > 0 then (
      (* Again, this time leaning on no disputed fact (L15). *)
      let stopped = m.stopped in
      m.stopped <- false;
      let only_stated _ (e : entry) =
        match e.d.because with Stated _ -> Some e | _ -> None
      in
      U.Keyed.filter_map_inplace only_stated m.pos;
      U.Keyed.filter_map_inplace only_stated m.neg;
      forget_unsure m;
      saturate_all m;
      m.stopped <- m.stopped || stopped);
    (* A negative derived late can rule out what could not be before. *)
    U.Keyed.reset m.ruling.absences)

(** {1 Asking} *)

(** What an answer takes to be known. Not that every true fact is, of what is
    only worked out: nobody could have stated one (L22). What its rules read is
    there as well. *)
let assumed m rests =
  let worked_out p =
    List.exists (fun q -> q.pname = p && q.worked_out) m.theory.signature.preds
  in
  List.filter
    (function
      | O.Complete_pred p -> not (worked_out p) | O.Complete_sort _ -> true)
    rests

let answer m (e : entry) =
  { O.bindings = []; derivation = e.d; rests_on = assumed m e.rests }

let verdict m f =
  work_out m;
  match eval m f with
  | { about = Some (p, n); _ } -> O.Contradiction (answer m p, answer m n)
  | { truth = U; why; _ } -> O.Unknown why
  | r ->
      let rests_on = assumed m r.rests in
      let a = { O.bindings = []; derivation = deriv r; rests_on } in
      if r.truth = T then O.True a else O.False a

(** The truth of a closed formula. *)
let evaluate m f =
  match Check.closed m.theory.signature ~at:"the formula" f with
  | [] -> Ok (verdict m f)
  | faults -> Error faults

let constraints m =
  List.map
    (fun k -> (k.constraint_name, verdict m k.must_hold))
    m.theory.constraints

(** Every fact both derived or stated true and false. *)
let contradictions m =
  work_out m;
  U.Keyed.fold
    (fun _ (p, n) acc -> (answer m p, answer m n) :: acc)
    m.disputed []
  |> List.sort compare
