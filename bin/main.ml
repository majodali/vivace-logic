(** Runs texts in the notation: what must hold is checked, and what is asked is
    answered. *)

open Vivace_logic
module O = Outcome

let usage =
  "vivace-logic [--why] [--most N] [--steps N] FILE...\n\n\
   Reads theories, what is known, and questions; checks what must hold, and\n\
   answers what is asked. A file may speak of theories in the files before it,\n\
   and add to what is known in them.\n"

let endings =
  "\n\
   Ends with 0; with 1 where something that must hold does not, or a fact is\n\
   both true and false; with 2 where a file cannot be read or used."

let why = ref false
let most = ref 20
let steps = ref 50_000

let strategy () =
  {
    Strategy.default with
    limits = { Strategy.no_limits with steps = Some !steps };
  }

(** How many facts evaluation works out before it stops. It derives all there
    are, and they can only go on for ever where a rule leads round to itself and
    concludes something of a thing it builds, as in [num(next(n)) if num(n)], or
    counts from one date to another. More are worked out where only dates are
    counted: a rule that goes from day to day may well end, a year or two on. *)
let facts_at_most (t : Logic.theory) =
  let rec builds = function
    | Logic.Apply (_, ts) as term -> ts <> [] && not (Logic.ground term)
    | Days (_, t) -> builds t
    | _ -> false
  in
  let rec counts = function
    | Logic.Days _ as term -> not (Logic.ground term)
    | Apply (_, ts) -> List.exists counts ts
    | _ -> false
  in
  let read (r : Logic.rule) =
    List.concat_map
      (fun (c : Logic.condition) -> List.map fst (Logic.reads c.test))
      r.given
  in
  let rec reached seen = function
    | [] -> seen
    | p :: rest when List.mem p seen -> reached seen rest
    | p :: rest ->
        let of_p (r : Logic.rule) = r.conclude.about.pred = p in
        reached (p :: seen)
          (List.concat_map read (List.filter of_p t.rules) @ rest)
  in
  let round =
    List.filter
      (fun (r : Logic.rule) ->
        List.mem r.conclude.about.pred (reached [] (read r)))
      t.rules
  in
  (* Counting in a condition does as well: [open(d) if open(1 day before d)]. *)
  let counting (r : Logic.rule) =
    List.exists counts
      (r.conclude.about.args
      @ List.concat_map
          (fun (c : Logic.condition) -> Logic.terms_of c.test)
          r.given)
  in
  if
    List.exists
      (fun (r : Logic.rule) -> List.exists builds r.conclude.about.args)
      round
  then 200
  else if List.exists counting round then 1_000
  else 100_000

(** Something that must hold does not. *)
let broken = ref false

let confirmed = ref 0
let trusted = ref 0

(** Every answer goes through the checker, which shares no code with what found
    it (R10). *)
let confirm = function
  | Ok steps ->
      incr confirmed;
      if steps <> [] then incr trusted
  | Error (f : Confirm.fault) ->
      broken := true;
      Printf.printf
        "  NOT CONFIRMED by the checker, at %s: %s\n\
        \  This is a fault in vivace-logic: do not rely on the answer.\n"
        (Show.formula f.at) f.says

let indented s =
  String.split_on_char '\n' s
  |> List.map (fun l -> if l = "" then l else "  " ^ l)
  |> String.concat "\n"

let sound = function
  | Ok x -> x
  | Error faults ->
      (* The reader has checked the text already. *)
      failwith (String.concat "\n" (List.map Check.show faults))

(** Search is within limits, and settles most; evaluation settles some of the
    rest, and says best why the others are not. *)
let settle m f =
  match sound (Search.verdict ~strategy:(strategy ()) m f) with
  | O.Unknown _ -> sound (Model.evaluate m f)
  | v -> v

let confirm_verdict m = function
  | O.Unknown _ -> ()
  | v -> confirm (Confirm.verdict m.Model.theory m.known v)

let constraints m =
  if m.Model.theory.constraints <> [] then print_endline "\nmust hold:";
  List.iter
    (fun (k : Logic.constraint_) ->
      let v = settle m k.must_hold in
      let said, explained =
        match v with
        | O.True _ -> ("holds", !why)
        | False _ ->
            broken := true;
            ("DOES NOT HOLD", true)
        | Contradiction _ ->
            broken := true;
            ("CONTRADICTION", true)
        | Unknown _ -> ("not known", true)
      in
      Printf.printf "  %s: %s\n" (Words.label k.constraint_name) said;
      if explained then print_endline (indented (indented (Show.verdict v)));
      confirm_verdict m v)
    m.theory.constraints

(** Whether anything could be shown false by more than its absence. *)
let denies m =
  List.exists
    (fun (r : Logic.rule) -> not r.conclude.positive)
    m.Model.theory.rules
  || List.exists
       (fun (s : Interpretation.stated) -> not s.fact.positive)
       m.known.facts

let contradictions m =
  let both = if denies m then Model.contradictions m else [] in
  if m.stopped then
    Printf.printf
      "\n\
       not every fact could be worked out (the limit is %d): some may be both \
       true and\n\
       false that are not told of here\n"
      m.limit;
  match both with
  | [] -> ()
  | both ->
      broken := true;
      print_endline "\nboth true and false:";
      List.iter
        (fun ((yes : O.answer), (no : O.answer)) ->
          Printf.printf "  %s\n" (Show.formula yes.derivation.claim);
          if !why then (
            print_endline (Show.answer ~indent:"  " yes);
            print_endline (Show.answer ~indent:"  " no)))
        both

let ask m (q : Logic.query) =
  let names =
    List.map (fun (f : Logic.func) -> f.fname) m.Model.theory.signature.funcs
  in
  Printf.printf "\n%s\n" (Notation.write_ask names q);
  match q.find with
  | [] ->
      let v = settle m q.such_that in
      print_endline (indented (Show.verdict v));
      confirm_verdict m v
  | _ ->
      let rec go n next =
        if n = !most then
          Printf.printf "  (stopped after %d; --most N asks for more)\n" n
        else
          match next () with
          | O.Answer (a, next) ->
              Printf.printf "  %s\n" (Show.bindings a.bindings);
              if !why then print_endline (Show.answer ~indent:"  " a);
              confirm (Confirm.answer m.theory m.known a);
              go (n + 1) next
          | End O.Searched_everything ->
              print_endline (if n = 0 then "  none" else "  no others")
          | End (O.Stopped _) ->
              Printf.printf
                "  there may be %s: stopped after %d steps; --steps N allows \
                 more\n"
                (if n = 0 then "some" else "others")
                !steps
          | End e -> print_endline (indented (Show.ending e))
      in
      go 0 (sound (Search.solve ~strategy:(strategy ()) m q))

(** The parts of one file, in order. A question is asked of what is above it. *)
let run file theories parts =
  let start name theory known =
    let m =
      match Model.build ~limit:(facts_at_most theory) theory known with
      | Ok m -> m
      | Error faults ->
          (* What only shows when the rules are taken together. *)
          flush stdout;
          List.iter
            (fun f -> Printf.eprintf "%s: %s\n" file (Check.show f))
            faults;
          exit 2
    in
    Printf.printf "\n== %s ==\n" name;
    constraints m;
    contradictions m;
    m
  in
  let theory_of name theories = List.assoc name theories in
  let rec go theories (above : (string * Logic.theory) option) model = function
    | [] -> theories
    | Notation.Theory { name; theory } :: rest ->
        go ((name, theory) :: theories) (Some (name, theory)) None rest
    | Known { of_theory; called; adds_to; known; _ } :: rest ->
        let theory = theory_of of_theory theories in
        let name =
          let label = Option.fold ~none:"" in
          of_theory
          ^ label ~some:(fun n -> ": " ^ Words.label n) called
          ^ label ~some:(fun n -> ", added to " ^ Words.label n) adds_to
        in
        go theories
          (Some (of_theory, theory))
          (Some (start name theory known))
          rest
    | Ask q :: rest ->
        let m =
          match (model, above) with
          | Some m, _ -> m
          | None, Some (name, theory) ->
              start
                (name ^ ", with nothing known")
                theory Interpretation.nothing
          | None, None -> failwith "a question of nothing"
        in
        ask m q;
        go theories above (Some m) rest
  in
  go theories None None parts

let () =
  let files = ref [] in
  let at_least_1 option r n =
    if n < 1 then raise (Arg.Bad (option ^ " takes a number from 1"))
    else r := n
  in
  let options =
    Arg.align
      [
        ("--why", Arg.Set why, " Show why for every answer");
        ( "--most",
          Arg.Int (at_least_1 "--most" most),
          "N Show at most N answers to a question (20)" );
        ( "--steps",
          Arg.Int (at_least_1 "--steps" steps),
          "N Search at most N steps for a question (50000)" );
      ]
  in
  let usage = usage ^ endings ^ "\n" in
  Arg.parse options (fun f -> files := f :: !files) usage;
  if !files = [] then (
    Arg.usage options usage;
    exit 2);
  (* All are read before any is run, so that a fault is told at once. *)
  let read (theories, known) file =
    match In_channel.with_open_bin file In_channel.input_all with
    | exception Sys_error says ->
        prerr_endline says;
        Error ()
    | text -> (
        match Notation.read ~theories ~known text with
        | Ok parts -> Ok parts
        | Error faults ->
            List.iter
              (fun (f : Notation.fault) ->
                Printf.eprintf "%s:%d: %s\n" file f.line f.says)
              faults;
            Error ())
  in
  let theories_in parts =
    List.filter_map
      (function
        | Notation.Theory { name; theory } -> Some (name, theory) | _ -> None)
      parts
  in
  let known_in parts =
    List.filter_map
      (function
        | Notation.Known { of_theory; called = Some name; known; _ } ->
            Some ((of_theory, name), known)
        | _ -> None)
      parts
  in
  let rec read_all ((theories, known) as before) = function
    | [] -> []
    | file :: rest -> (
        match read before file with
        | Error () -> exit 2
        | Ok parts ->
            (file, parts)
            :: read_all
                 (theories_in parts @ theories, known_in parts @ known)
                 rest)
  in
  let texts = read_all ([], []) (List.rev !files) in
  let several = List.length texts > 1 in
  ignore
    (List.fold_left
       (fun theories (file, parts) ->
         if several then Printf.printf "\n%s:\n" file;
         if
           not
             (List.exists
                (function Notation.Theory _ -> false | _ -> true)
                parts)
         then
           Printf.printf "\nread: %s. Nothing is known or asked in it.\n"
             (String.concat ", "
                (List.map
                   (fun (name, _) -> "theory " ^ Words.label name)
                   (theories_in parts)));
         run file theories parts)
       [] texts);
  if !confirmed > 0 then
    Printf.printf "\nconfirmed by the checker: %d%s\n" !confirmed
      (if !trusted = 0 then ""
       else
         Printf.sprintf
           " (resting in part on a search having covered everything: %d)"
           !trusted);
  if !broken then exit 1
