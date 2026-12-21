(** Transformations (R12 to R14). Each is a value: a function from model to
    model, with what it preserves stated beside it, so that rewrite rules can
    later be models themselves (L5). What is preserved differs (R13):

    - the result of every evaluation: true, false or unknown, against any
      interpretation, as {!Model} gives it;
    - logical equivalence: the same truth wherever everything is known;
      [p or not p] is equivalent to [true], and evaluates to unknown where [p]
      is unknown;
    - satisfiability only: Skolemization, and so clause form. *)

open Logic

type preserves = Evaluation | Equivalence | Satisfiability

type ('a, 'b) t = {
  name : string;
  preserves : preserves;
  provided : string list;  (** conditions under which it preserves that *)
  apply : 'a -> 'b;
}

(** One transformation after another: what both preserve, on both their
    conditions. *)
let ( >> ) a b =
  let weaker =
    match (a.preserves, b.preserves) with
    | Satisfiability, _ | _, Satisfiability -> Satisfiability
    | Equivalence, _ | _, Equivalence -> Equivalence
    | Evaluation, Evaluation -> Evaluation
  in
  {
    name = a.name ^ ", then " ^ b.name;
    preserves = weaker;
    provided = List.sort_uniq compare (a.provided @ b.provided);
    apply = (fun x -> b.apply (a.apply x));
  }

(** {1 Simplification} *)

let truth = And []
let falsity = Or []

let rec simplify f =
  match f with
  | Atom _ -> f
  | Not g -> (
      match simplify g with
      | And [] -> falsity
      | Or [] -> truth
      | Not h -> h
      | g -> Not g)
  | And fs ->
      junction
        (fun g -> match g with And gs -> Some gs | _ -> None)
        (fun fs -> And fs)
        truth falsity fs
  | Or fs ->
      junction
        (fun g -> match g with Or gs -> Some gs | _ -> None)
        (fun fs -> Or fs)
        falsity truth fs
  | Implies (a, b) -> (
      match (simplify a, simplify b) with
      | Or [], _ -> truth
      | And [], b -> b
      | a, b -> Implies (a, b))
  | Iff (a, b) -> (
      match (simplify a, simplify b) with
      | And [], g | g, And [] -> g
      | Or [], g | g, Or [] -> simplify (Not g)
      | a, b -> Iff (a, b))
  | Forall (b, g) -> Forall (b, simplify g)
  | Exists (b, g) -> Exists (b, simplify g)

(** Flattened, without the unit, and without repeats; the zero settles it. *)
and junction parts make unit zero fs =
  let fs =
    List.concat_map
      (fun f ->
        let g = simplify f in
        match parts g with Some gs -> gs | None -> [ g ])
      fs
  in
  if List.exists (( = ) zero) fs then zero
  else
    let fs = List.filter (( <> ) unit) fs in
    let fs =
      List.fold_left
        (fun acc g -> if List.exists (equal g) acc then acc else acc @ [ g ])
        [] fs
    in
    match fs with [ g ] -> g | fs -> make fs

(** Takes apart nothing a quantifier's guard is read from: an implication with a
    guard that is not constant is kept. *)
let simplification =
  {
    name = "simplification";
    preserves = Evaluation;
    provided = [];
    apply = simplify;
  }

(** {1 Negation normal form} *)

let rec nnf f =
  match f with
  | Atom _ -> f
  | Not g -> neg g
  | And fs -> And (List.map nnf fs)
  | Or fs -> Or (List.map nnf fs)
  | Implies (a, b) -> Or [ neg a; nnf b ]
  | Iff (a, b) -> And [ Or [ neg a; nnf b ]; Or [ nnf a; neg b ] ]
  | Forall (b, g) -> Forall (b, nnf g)
  | Exists (b, g) -> Exists (b, nnf g)

and neg = function
  | Atom _ as a -> Not a
  | Not g -> nnf g
  | And fs -> Or (List.map neg fs)
  | Or fs -> And (List.map neg fs)
  | Implies (a, b) -> And [ nnf a; neg b ]
  | Iff (a, b) -> Or [ And [ nnf a; neg b ]; And [ neg a; nnf b ] ]
  | Forall (b, g) -> Exists (b, neg g)
  | Exists (b, g) -> Forall (b, neg g)

(** "Not" only on atoms; no "implies" or "if and only if". Each step holds in
    three-valued logic as in two-valued. *)
let negation_normal_form =
  {
    name = "negation normal form";
    preserves = Evaluation;
    provided = [];
    apply = nnf;
  }

(** {1 Prenex form} *)

(** [f] under one more quantifier: its own bound variables that point outside it
    point one further. *)
let lift f =
  map_terms
    (fun d ->
      within (function
        | Bound i when i >= d -> Some (Bound (i + 1))
        | _ -> None))
    f

let rec prenex f =
  match f with
  | Forall (b, g) -> Forall (b, prenex g)
  | Exists (b, g) -> Exists (b, prenex g)
  | And fs -> pull (fun fs -> And fs) (List.map prenex fs)
  | Or fs -> pull (fun fs -> Or fs) (List.map prenex fs)
  | f -> f

(** The first quantifier among [fs] taken outside the junction. *)
and pull make fs =
  let rec split before = function
    | [] -> None
    | (Forall (b, g) as q) :: after | (Exists (b, g) as q) :: after ->
        let others = List.map lift in
        let inner = make (others (List.rev before) @ (g :: others after)) in
        Some
          (match q with
          | Forall _ -> Forall (b, prenex inner)
          | _ -> Exists (b, prenex inner))
    | f :: after -> split (f :: before) after
  in
  match split [] fs with Some f -> f | None -> make fs

(** Every quantifier at the front, of a formula in negation normal form. A
    quantifier taken out of "and" (for every) or "or" (for some) changes the
    truth where there is nothing to go through, so the sorts must not be empty.
    Evaluation may differ where a sort is not listed and a guard is moved
    (status §4.1). *)
let prenex_form =
  {
    name = "prenex form";
    preserves = Equivalence;
    provided =
      [
        "the formula is in negation normal form";
        "every sort it goes through has at least one thing";
      ];
    apply = prenex;
  }

(** {1 Skolemization} *)

let counter = ref 0

(** Each "for some" under "for every"s replaced by a new function of the things
    those go through. *)
let skolemize ((sg : signature), f) =
  let rec go sg univ f =
    match f with
    | Forall (b, g) ->
        let v = fresh b.hint b.ranges_over in
        let sg, g = go sg (univ @ [ (b, v) ]) (instantiate (Var v) g) in
        (sg, Forall (b, bind v g))
    | Exists (b, g) ->
        incr counter;
        let name = Printf.sprintf "some %s %d" b.hint !counter in
        let fn =
          {
            fname = name;
            takes = List.map (fun ((_, v) : binder * var) -> v.sort) univ;
            gives = b.ranges_over;
            role = Function;
          }
        in
        let t = Apply (name, List.map (fun (_, v) -> Var v) univ) in
        go { sg with funcs = sg.funcs @ [ fn ] } univ (instantiate t g)
    | f -> (sg, f)
  in
  go sg [] f

let skolemization =
  {
    name = "Skolemization";
    preserves = Satisfiability;
    provided = [ "the formula is in prenex form" ];
    apply = skolemize;
  }

(** {1 Clause form} *)

type literal = { positive : bool; atom : atom }

type clause = literal list
(** an "or" of literals; variables for every thing *)

let rec open_up f =
  match f with
  | Forall (b, g) -> open_up (instantiate (Var (fresh b.hint b.ranges_over)) g)
  | f -> f

let rec cnf f : clause list =
  match f with
  | Atom a -> [ [ { positive = true; atom = a } ] ]
  | Not (Atom a) -> [ [ { positive = false; atom = a } ] ]
  | And fs -> List.concat_map cnf fs
  | Or fs ->
      List.fold_left
        (fun acc g ->
          List.concat_map (fun c -> List.map (fun d -> c @ d) (cnf g)) acc)
        [ [] ] fs
  | _ -> invalid_arg "Transform.cnf: not in negation normal form"

let tidy (c : clause) =
  List.fold_left (fun acc l -> if List.mem l acc then acc else acc @ [ l ]) [] c

let clauses (sg, f) =
  let sg, f = skolemize (sg, prenex (nnf f)) in
  (sg, List.map tidy (cnf (open_up f)))

(** Negation normal form, prenex form and Skolemization, then an "and" of "or"s,
    the "for every"s left implicit in the variables. *)
let clause_form =
  {
    name = "clause form";
    preserves = Satisfiability;
    provided = [ "every sort it goes through has at least one thing" ];
    apply = clauses;
  }

(** A clause as a closed formula again. *)
let clause_formula (c : clause) =
  let body =
    Or
      (List.map
         (fun l -> if l.positive then Atom l.atom else Not (Atom l.atom))
         c)
  in
  List.fold_right
    (fun (v : var) f ->
      Forall ({ hint = v.name; ranges_over = v.sort }, bind v f))
    (free_vars body) body

(** {1 Rules} *)

(** Every rule is also a formula (L2): for every one of its variables, if its
    conditions then its conclusion. *)
let rule_formula (r : rule) =
  let conclusion =
    let a = Atom (Holds r.conclude.about) in
    if r.conclude.positive then a else Not a
  in
  let conditions =
    List.map
      (fun (c : condition) ->
        if c.wanted then Atom c.atom else Not (Atom c.atom))
      r.given
  in
  let body =
    match conditions with
    | [] -> conclusion
    | [ c ] -> Implies (c, conclusion)
    | cs -> Implies (And cs, conclusion)
  in
  List.fold_right
    (fun (v : var) f ->
      Forall ({ hint = v.name; ranges_over = v.sort }, bind v f))
    (free_vars body) body

(** The rule a clause states, if it states one, or why not. *)
let rule_of_clause name (c : clause) =
  let pos = List.filter (fun l -> l.positive) c
  and negs = List.filter (fun l -> not l.positive) c in
  let given = List.map (fun l -> { wanted = true; atom = l.atom }) in
  match (pos, negs) with
  | [ { atom = Holds f; _ } ], _ ->
      Ok
        {
          rule_name = name;
          conclude = { positive = true; about = f };
          given = given negs;
        }
  | [ _ ], _ ->
      Error
        "it concludes an equality or a comparison, and a rule concludes only a \
         fact (H7)."
  | [], [ { atom = Holds f; _ } ] ->
      Ok
        {
          rule_name = name;
          conclude = { positive = false; about = f };
          given = [];
        }
  | [], _ ->
      Error
        "no part of it is positive: it is a constraint. Read as a rule \
         concluding \"not\", any one of its parts could be the conclusion, and \
         none is chosen in silence."
  | _ ->
      Error
        "more than one part of it is positive, so it is not a rule. A rule \
         whose conditions read an absence (\"not ...\") becomes such a clause, \
         and cannot be read back without choosing which part is its \
         conclusion."

(** Recognizing a rule. A rule read as a formula is equivalent to its clause;
    what evaluation derives from it also reads absence as false (L7). *)
let rule_recognition =
  {
    name = "recognizing a rule";
    preserves = Equivalence;
    provided = [];
    apply = (fun (name, c) -> rule_of_clause name c);
  }

(** {1 For people} *)

let show_preserves = function
  | Evaluation -> "the result of every evaluation"
  | Equivalence -> "logical equivalence"
  | Satisfiability -> "satisfiability only"

let show_literal l =
  if l.positive then Show.atom l.atom else Show.formula (Not (Atom l.atom))

let show_clause = function
  | [] -> "false"
  | c -> String.concat " or " (List.map show_literal c)
