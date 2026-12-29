(** How to look for answers. A strategy decides which answers are found and in
    what order, never whether one is correct (L4). *)

type order =
  | Depth_first
  | Breadth_first
      (** no rule is applied again before every other that applies: whatever has
          a proof is found in the end, given the time and memory *)
  | Iterative_deepening of { first : int; step : int }

type limits = {
  depth : int option;  (** rules applied one inside another *)
  steps : int option;
      (** goals taken up, and remembered answers read, in all *)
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

(** What a question is settled with, unless another is given (L13): breadth
    first, so that a proof is found if there is one, and remembering goals, so
    that a "no" is found where the possible answers are finite. *)
let default =
  {
    order = Breadth_first;
    remember = true;
    limits = { no_limits with steps = Some 50_000 };
  }
