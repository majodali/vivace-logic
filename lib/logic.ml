(** The logic model: what can be said. Nothing here knows how a question is
    solved, or what an application knows. *)

(** {1 Sorts and values} *)

type value_sort = Int | Date | Text

type sort =
  | Named of string  (** things an interpretation lists, or terms build *)
  | Value of value_sort  (** built in; never listed *)

type value =
  | Int_value of int
  | Date_value of { year : int; month : int; day : int }
  | Text_value of string

(** {1 Declared symbols} *)

type role =
  | Constructor
      (** builds a distinct thing: equal only to itself, applied to equal
          arguments. The default for a constant (L8) *)
  | Function
      (** names a thing that may turn out equal to another: [owner_of b1] *)

type func = { fname : string; takes : sort list; gives : sort; role : role }
(** A constant takes nothing. *)

type pred = { pname : string; over : sort list; worked_out : bool }
(** With [worked_out], only the rules of the theory show it: it is never stated,
    nor open (L22). *)

type signature = { sorts : string list; funcs : func list; preds : pred list }

(** {1 Terms and formulas}

    A variable bound by a quantifier is a number: how many quantifiers stand
    between it and its own. So substitution cannot capture a variable, and two
    formulas that differ in bound names differ only in hints. *)

type var = { name : string; id : int; sort : sort }
(** A free variable. The [id] tells apart two of one name; the name is for
    people. *)

type term =
  | Var of var
  | Bound of int
  | Apply of string * term list  (** a declared function symbol *)
  | Literal of value

type fact = { pred : string; args : term list }

type atom =
  | Holds of fact
  | Equal of term * term
  | Less of term * term  (** of two values of one sort *)
  | At_most of term * term

type binder = { hint : string; ranges_over : sort }

type formula =
  | Atom of atom
  | Not of formula
  | And of formula list  (** of none: true *)
  | Or of formula list  (** of none: false *)
  | Implies of formula * formula
  | Iff of formula * formula
  | Forall of binder * formula
  | Exists of binder * formula

(** {1 Rules, theories and queries} *)

type conclusion = { positive : bool; about : fact }
(** [about] is true, or with [positive] false it is false (L9). Equality cannot
    be concluded by a rule. *)

type condition = { wanted : bool; test : formula }
(** The test is to be true, or with [wanted] false it is to be false. It is an
    atom, or a "for every" or "for some" (L21), whose free variables are the
    rule's. *)

type rule = {
  rule_name : string;
  conclude : conclusion;
  given : condition list;
}
(** The free variables stand for anything of their sort. With nothing [given],
    it states a fact. *)

type constraint_ = { constraint_name : string; must_hold : formula }
(** Any closed formula. It is checked, and nothing is derived from it. *)

type theory = {
  signature : signature;
  rules : rule list;
  constraints : constraint_ list;
}

type query = { find : var list; such_that : formula }
(** With nothing to [find], a yes-or-no question. *)

(** {1 Building} *)

let next_id = ref 0

let fresh name sort =
  incr next_id;
  { name; id = !next_id; sort }

(** {1 Walking terms} *)

(** Applies [fn] to every term of every atom, top-level terms only, with the
    number of quantifiers it stands under. *)
let map_terms (fn : int -> term -> term) f =
  let atom d = function
    | Holds { pred; args } -> Holds { pred; args = List.map (fn d) args }
    | Equal (a, b) -> Equal (fn d a, fn d b)
    | Less (a, b) -> Less (fn d a, fn d b)
    | At_most (a, b) -> At_most (fn d a, fn d b)
  in
  let rec go d = function
    | Atom a -> Atom (atom d a)
    | Not f -> Not (go d f)
    | And fs -> And (List.map (go d) fs)
    | Or fs -> Or (List.map (go d) fs)
    | Implies (a, b) -> Implies (go d a, go d b)
    | Iff (a, b) -> Iff (go d a, go d b)
    | Forall (b, f) -> Forall (b, go (d + 1) f)
    | Exists (b, f) -> Exists (b, go (d + 1) f)
  in
  go 0 f

(** Rewrites a term inside out where [fn] gives a replacement. *)
let rec within (fn : term -> term option) t =
  match fn t with
  | Some t' -> t'
  | None -> (
      match t with
      | Apply (g, ts) -> Apply (g, List.map (within fn) ts)
      | t -> t)

(** The terms of every atom, top-level only. *)
let terms_of f =
  let acc = ref [] in
  ignore
    (map_terms
       (fun _ t ->
         acc := t :: !acc;
         t)
       f);
  List.rev !acc

let rec term_vars acc = function
  | Var v -> if List.exists (fun w -> w.id = v.id) acc then acc else acc @ [ v ]
  | Apply (_, ts) -> List.fold_left term_vars acc ts
  | Bound _ | Literal _ -> acc

let free_vars f = List.fold_left term_vars [] (terms_of f)

(** What a condition wants to be true. *)
let wants (c : condition) = if c.wanted then c.test else Not c.test

(** The variables of a rule, those of its conclusion first. *)
let rule_vars (r : rule) =
  List.fold_left
    (fun acc f -> List.fold_left term_vars acc (terms_of f))
    []
    (Atom (Holds r.conclude.about)
    :: List.map (fun (c : condition) -> c.test) r.given)

(** The predicates a formula reads, each with whether it helps: whether more
    facts of it can only make the formula true, and never false. One read both
    ways is given both ways. *)
let reads f =
  let rec go helps acc = function
    | Atom (Holds a) ->
        if List.mem (a.pred, helps) acc then acc else (a.pred, helps) :: acc
    | Atom _ -> acc
    | Not g -> go (not helps) acc g
    | And gs | Or gs -> List.fold_left (go helps) acc gs
    | Implies (a, b) -> go helps (go (not helps) acc a) b
    | Iff (a, b) ->
        List.fold_left
          (fun acc g -> go helps (go (not helps) acc g) g)
          acc [ a; b ]
    | Forall (_, g) | Exists (_, g) -> go helps acc g
  in
  List.rev (go true [] f)

(** The sorts its quantifiers go through. *)
let rec sorts_gone_through = function
  | Atom _ -> []
  | Not g -> sorts_gone_through g
  | And gs | Or gs -> List.concat_map sorts_gone_through gs
  | Implies (a, b) | Iff (a, b) -> sorts_gone_through a @ sorts_gone_through b
  | Forall (b, g) | Exists (b, g) -> b.ranges_over :: sorts_gone_through g

let rec ground = function
  | Var _ | Bound _ -> false
  | Apply (_, ts) -> List.for_all ground ts
  | Literal _ -> true

(** Free variables replaced by what [s] gives them, by id. *)
let substitute_term (s : (var * term) list) =
  within (function
    | Var v -> Option.map snd (List.find_opt (fun (w, _) -> w.id = v.id) s)
    | _ -> None)

let substitute s f = map_terms (fun _ -> substitute_term s) f

(** Turns the free variable [v] into the one bound just outside [f]. *)
let bind v f =
  map_terms
    (fun d ->
      within (function Var w when w.id = v.id -> Some (Bound d) | _ -> None))
    f

(** The body of a quantifier with [x], a closed term, for its variable. *)
let instantiate x f =
  map_terms
    (fun d ->
      within (function
        | Bound i when i = d -> Some x
        | Bound i when i > d -> Some (Bound (i - 1))
        | _ -> None))
    f

(** [forall "b" bed (fun b -> ...)]: no one counts quantifiers by hand. *)
let forall hint ranges_over body =
  let v = fresh hint ranges_over in
  Forall ({ hint; ranges_over }, bind v (body (Var v)))

let exists hint ranges_over body =
  let v = fresh hint ranges_over in
  Exists ({ hint; ranges_over }, bind v (body (Var v)))

(** A formula with the names of its bound variables left out. *)
let rec nameless = function
  | Atom a -> Atom a
  | Not f -> Not (nameless f)
  | And fs -> And (List.map nameless fs)
  | Or fs -> Or (List.map nameless fs)
  | Implies (a, b) -> Implies (nameless a, nameless b)
  | Iff (a, b) -> Iff (nameless a, nameless b)
  | Forall (b, f) -> Forall ({ b with hint = "" }, nameless f)
  | Exists (b, f) -> Exists ({ b with hint = "" }, nameless f)

(** The same formula, whatever its bound variables are called (R2). *)
let equal a b = nameless a = nameless b

(** The same rule under the same name, whatever its variables are called. *)
let equal_rule a b =
  let bare r =
    let s =
      List.mapi
        (fun i (v : var) -> (v, Var { name = ""; id = -i; sort = v.sort }))
        (rule_vars r)
    in
    ( r.rule_name,
      r.conclude.positive,
      r.conclude.about.pred,
      List.map (substitute_term s) r.conclude.about.args,
      List.map
        (fun (c : condition) -> (c.wanted, nameless (substitute s c.test)))
        r.given )
  in
  bare a = bare b
