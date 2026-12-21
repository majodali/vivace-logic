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
