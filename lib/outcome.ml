(** What comes back, and what it rests on. *)

type limit =
  | Depth
  | Steps
  | Answers
  | Facts  (** derived facts, in working out bottom-up *)

type assumption = Complete_pred of string | Complete_sort of string

type derivation = { claim : Logic.formula; holds : bool; because : reason }
(** Why a claim is true or false. *)

and reason =
  | Stated of Interpretation.stated
  | By_rule of {
      rule : string;
      bindings : binding list;
      conditions : derivation list;
    }
  | Computed  (** a comparison or equality, worked out *)
  | Not_derivable
      (** false because knowledge is complete and a whole search found nothing;
          no more is said of why *)
  | Ruled_out of absence
      (** false because it is not stated, and each rule that could conclude it
          fails (L12) *)
  | From_parts of derivation list  (** the parts that settle and, or, not... *)
  | Instance of Logic.term * derivation
      (** an example of "there exists", or a counterexample to "for all" *)
  | Every_instance of (Logic.term * derivation) list

and binding = Logic.var * Logic.term

and absence = {
  pattern : Logic.fact;  (** its variables stand for anything *)
  but : Logic.fact list;
      (** the instances known to be true, or not known to be false *)
  ways : (string * failure) list option;
      (** how each rule that could conclude another fails, by name; [None]
          inside the explanation of this same pattern: going round a cycle of
          rules derives nothing *)
}
(** Why nothing matching a pattern is true, but for the instances given. *)

(** Why a rule concludes nothing more. A condition is given by its place in the
    rule, from 0. *)
and failure =
  | Fails of int * derivation  (** this condition is false *)
  | Matching of int * absence * failure list
      (** only the instances the absence gives can satisfy this condition, and
          each fails in turn; with no instance, nothing satisfies it *)
  | Each_of of Logic.var * (Logic.term * failure) list
      (** a variable of the rule, for every thing of its listed sort *)
  | Already  (** it concludes one of the instances given *)

type answer = {
  bindings : binding list;
  derivation : derivation;
  rests_on : assumption list;
}

type unknown =
  | Open_pred of string
  | Open_sort of string
  | Not_bounded of {
      variable : string;
      sort : Logic.sort;
      such_as : Logic.pred option;  (** a predicate that could bound it *)
    }
      (** a quantifier over numbers, dates or lists, with nothing in the formula
          to limit which could affect the answer (L11) *)
  | No_value of Logic.term  (** a function whose value is not given *)
  | Search_stopped of limit
  | Rule_not_evaluated of string
      (** a rule that cannot be worked out from facts alone: it needs search *)
  | Not_bound of Logic.formula
      (** a condition that needs its variables bound, and they never are *)
  | Circular of Logic.formula
      (** settling it needs it settled first: a cycle through an open
          predicate's absence *)
  | Not_checked of Logic.formula
      (** it is shown, but whether its opposite can be shown too is not settled
      *)

(** Whether it is not known for want of a way to work it out, and not because
    the application does not know it. A fact shown true may then be false as
    well: that it is not is no more known than that it is. *)
let of_method = function
  | Open_pred _ | Open_sort _ | No_value _ | Circular _ -> false
  | Not_bounded _ | Search_stopped _ | Rule_not_evaluated _ | Not_bound _
  | Not_checked _ ->
      true

(** How a search ended. Only one that searched everything, with nothing
    unsettled, may give "false" (R9). *)
type ending =
  | Searched_everything
  | Stopped of limit
  | Unsettled of unknown list
      (** it ran to the end, but some branches could be neither followed nor
          closed *)
  | Contradicted of answer * answer
      (** it searched everything, and more answers can be reached only through a
          fact shown both true and false: this one, for example (L15) *)

type answers = unit -> step
(** Answers one at a time, as asked for; the last step says how it ended. *)

and step = Answer of answer * answers | End of ending

(** The result of a yes-or-no question. *)
type verdict =
  | True of answer
  | False of answer
  | Contradiction of answer * answer
      (** what shows a fact true, and what shows it false: the fact asked about,
          or one that the answer cannot be reached without (L15) *)
  | Unknown of unknown list  (** what would have to be settled *)
