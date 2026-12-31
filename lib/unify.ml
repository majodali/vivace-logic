(** Unification of terms (R6): a most general unifier, or why there is none.
    With the occurs check, and respecting sorts. A [Function] symbol names a
    thing that may equal another, so it is not unified by its structure: it is
    evaluated first, or the two terms are not unified. A count of days can be
    taken from either side to the other, so there is still one most general
    unifier: [14 days before d] is 10 April where [d] is 24 April. *)

open Logic
module Ids = Map.Make (Int)

type subst = term Ids.t
(** Bindings of free variables, by id. Triangular: a bound term may itself hold
    bound variables; [apply] resolves them. *)

let empty : subst = Ids.empty

type failure =
  | Clash of term * term  (** different constructors, or different values *)
  | Occurs of var * term  (** the variable stands inside the term *)
  | Sorts of var * term  (** the term is not of the variable's sort *)
  | Not_structural of term
      (** a [Function] symbol: its value decides, not its structure *)

let rec walk s t =
  match t with
  | Var v -> (
      match Ids.find_opt v.id s with Some t' -> walk s t' | None -> t)
  | Days (n, t) -> days n (walk s t)
  | _ -> t

(** [t] with every bound variable replaced, all the way down. *)
let rec apply s t =
  match walk s t with
  | Apply (f, ts) -> Apply (f, List.map (apply s) ts)
  | Days (n, t) -> days n (apply s t)
  | t -> t

(** Each comparison keeps its counts of days as they were written. *)
let apply_formula s f =
  let given = function Var _ as v -> Some (apply s v) | _ -> None in
  facts_counted (map_terms (fun _ -> Logic.within given) f)

let apply_fact s ({ pred; args } : fact) =
  { pred; args = List.map (apply s) args }

(** The sort of a term, where it can be told. *)
let sort_of (sg : signature) = function
  | Var v -> Some v.sort
  | Literal (Int_value _) -> Some (Value Int)
  | Literal (Date_value _) | Days _ -> Some (Value Date)
  | Literal (Text_value _) -> Some (Value Text)
  | Apply (f, _) ->
      Option.map
        (fun fn -> fn.gives)
        (List.find_opt (fun fn -> fn.fname = f) sg.funcs)
  | Bound _ -> None

let is_function (sg : signature) f =
  List.exists (fun fn -> fn.fname = f && fn.role = Function) sg.funcs

let rec occurs s v t =
  match walk s t with
  | Var w -> w.id = v.id
  | Apply (_, ts) -> List.exists (occurs s v) ts
  | Days (_, t) -> occurs s v t
  | _ -> false

let rec unify sg s a b =
  let a = walk s a and b = walk s b in
  match (a, b) with
  | Var v, Var w when v.id = w.id -> Ok s
  | Var v, t | t, Var v -> (
      match sort_of sg t with
      | Some st when st <> v.sort -> Error (Sorts (v, apply s t))
      | _ ->
          if occurs s v t then Error (Occurs (v, apply s t))
          else Ok (Ids.add v.id t s))
  | Apply (f, _), _ when is_function sg f -> Error (Not_structural a)
  | _, Apply (g, _) when is_function sg g -> Error (Not_structural b)
  | Apply (f, ts), Apply (g, us) ->
      if f <> g || List.length ts <> List.length us then
        Error (Clash (apply s a, apply s b))
      else
        List.fold_left2
          (fun acc t u -> Result.bind acc (fun s -> unify sg s t u))
          (Ok s) ts us
  | Literal x, Literal y -> if x = y then Ok s else Error (Clash (a, b))
  | Days (n, t), (Days _ | Literal (Date_value _)) -> unify sg s t (days (-n) b)
  | Literal (Date_value _), Days (n, u) -> unify sg s (days (-n) a) u
  | _ -> Error (Clash (apply s a, apply s b))

let unify_all sg s ts us =
  if List.length ts <> List.length us then
    Error (Clash (Apply ("", ts), Apply ("", us)))
  else
    List.fold_left2
      (fun acc t u -> Result.bind acc (fun s -> unify sg s t u))
      (Ok s) ts us

(** The bindings of [vs], as they stand in [s]. *)
let bindings s (vs : var list) = List.map (fun v -> (v, apply s (Var v))) vs

(** A fact with its variables named by their order, so that two that differ only
    in their variables are the same. *)
let variant (fa : fact) =
  let seen = ref [] in
  let rec go = function
    | Var v -> (
        match List.assoc_opt v.id !seen with
        | Some i -> Var { v with name = ""; id = i }
        | None ->
            let i = -(List.length !seen + 1) in
            seen := (v.id, i) :: !seen;
            Var { v with name = ""; id = i })
    | Apply (f, ts) -> Apply (f, List.map go ts)
    | Days (n, t) -> days n (go t)
    | t -> t
  in
  (fa.pred, List.map go fa.args)

(** Fresh variables to stand for these. *)
let rename_apart vs =
  List.map (fun (v : var) -> (v, Var (fresh v.name v.sort))) vs

(** Tables keyed by a fact. The whole of a deep term counts in the hash: the
    standard one stops early, and would hold [next(next(...))] at every depth as
    one. *)
module Keyed = Hashtbl.Make (struct
  type t = string * term list

  let equal = ( = )
  let hash = Hashtbl.hash_param 256 512
end)
