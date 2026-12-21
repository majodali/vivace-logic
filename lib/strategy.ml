(** How to look for answers. A strategy decides which answers are found and in
    what order, never whether one is correct (L4). *)

type order =
  | Depth_first
  | Breadth_first
  | Iterative_deepening of { first : int; step : int }

type limits = {
  depth : int option;  (** rules applied one inside another *)
  steps : int option;  (** rules tried in all *)
  answers : int option;
}

type t = {
  order : order;
  remember : bool;
      (** keep the answers to each goal and reuse them, so that a goal met again
          inside itself does not run for ever *)
  limits : limits;
}

let no_limits = { depth = None; steps = None; answers = None }

(** What a yes-or-no question is settled with, unless another is given: depth
    first, remembering goals, so that it ends on any finite set of answers. *)
let default =
  {
    order = Depth_first;
    remember = true;
    limits = { no_limits with steps = Some 1_000_000 };
  }
