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
      (** false because knowledge is complete and a whole search found nothing
      *)
  | From_parts of derivation list  (** the parts that settle and, or, not... *)
  | Instance of Logic.term * derivation
      (** an example of "there exists", or a counterexample to "for all" *)
  | Every_instance of (Logic.term * derivation) list

and binding = Logic.var * Logic.term

type answer = {
  bindings : binding list;
  derivation : derivation;
  rests_on : assumption list;
}

type ending = Searched_everything | Stopped of limit

type answers = unit -> step
(** Answers one at a time, as asked for; the last step says how it ended. *)

and step = Answer of answer * answers | End of ending

type unknown =
  | Open_pred of string
  | Open_sort of string
  | Unlisted_sort of Logic.sort  (** "for all" over numbers, dates, lists *)
  | No_value of Logic.term  (** a function whose value is not given *)
  | Search_stopped of limit
  | Rule_not_evaluated of string
      (** a rule that cannot be worked out from facts alone: it needs search *)

(** The result of a yes-or-no question. *)
type verdict =
  | True of answer
  | False of answer
  | Contradiction of answer * answer  (** for, and against *)
  | Unknown of unknown list  (** what would have to be settled *)
