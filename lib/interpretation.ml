(** What an application knows, stated over a theory's signature. *)

type stated = {
  fact : Logic.conclusion;  (** with no variables *)
  source : string option;  (** where it comes from, in the application's words *)
}

type function_value = { func : string; args : Logic.term list; is : Logic.term }

type t = {
  things : (string * Logic.term list) list;
      (** the things of each named sort *)
  facts : stated list;
  values : function_value list;
      (** of each [Function] symbol; one not given is unknown *)
  open_sorts : string list;  (** there may be things not listed *)
  open_preds : string list;  (** what is not derived is unknown, not false *)
}
(** Knowledge is complete except where it is marked open (L7, L10). *)

let nothing =
  { things = []; facts = []; values = []; open_sorts = []; open_preds = [] }

(** What is known by [base] and by [more] together (L23). Nothing is withdrawn
    or replaced: a fact that [more] denies is then both true and false, and a
    value that it gives again is given twice, which the checker refuses. *)
let add base more =
  let union xs ys = xs @ List.filter (fun y -> not (List.mem y xs)) ys in
  let of_sort s k = Option.value ~default:[] (List.assoc_opt s k.things) in
  let sorts = union (List.map fst base.things) (List.map fst more.things) in
  {
    things =
      List.map (fun s -> (s, union (of_sort s base) (of_sort s more))) sorts;
    facts = union base.facts more.facts;
    values = base.values @ more.values;
    open_sorts = union base.open_sorts more.open_sorts;
    open_preds = union base.open_preds more.open_preds;
  }
