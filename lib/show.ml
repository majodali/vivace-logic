(** Logic and results written for people. *)

open Logic

let value = function
  | Int_value n -> string_of_int n
  | Date_value { year; month; day } ->
      Printf.sprintf "%04d-%02d-%02d" year month day
  | Text_value s -> Words.text s

let sort = function
  | Named s -> Words.sort s
  | Value Int -> "whole number"
  | Value Date -> "date"
  | Value Text -> "text"

(** [names] holds the names of the bound variables, innermost first. *)
let rec term ?(names = []) = function
  | Var v -> Words.variable v.name
  | Bound i -> (
      match List.nth_opt names i with
      | Some n -> Words.variable n
      | None -> "?" ^ string_of_int i)
  | Apply (f, []) -> Words.name f
  | Apply (f, ts) ->
      Words.name f ^ "(" ^ String.concat ", " (List.map (term ~names) ts) ^ ")"
  | Literal v -> value v
  | Days (n, t) ->
      Printf.sprintf "%d %s %s %s" (abs n)
        (if abs n = 1 then "day" else "days")
        (if n < 0 then "before" else "after")
        (term ~names t)

(** {2 Names apart}

    No two variables of one text have one name, nor a variable that of a
    constant: the text would have two readings. One that would gets a prime. *)

(** The names of the functions and constants in a formula. *)
let symbols f =
  let rec go acc = function
    | Apply (f, ts) -> List.fold_left go (f :: acc) ts
    | Days (_, t) -> go acc t
    | _ -> acc
  in
  List.fold_left go [] (terms_of f)

let rec unlike taken n =
  let n = if n = "" then "x" else n in
  if List.mem n taken then unlike taken (n ^ "'") else n

(** Each variable with itself under a name of its own. *)
let apart taken vars =
  List.fold_left
    (fun (taken, acc) (v : var) ->
      let name = unlike taken v.name in
      (name :: taken, (v, Var { v with name }) :: acc))
    (taken, []) vars
  |> fun (_, renamed) -> List.rev renamed

(** {2 Formulas and rules} *)

let written_atom ~names = function
  | Holds { pred; args } ->
      Words.name pred ^ "("
      ^ String.concat ", " (List.map (term ~names) args)
      ^ ")"
  | Equal (a, b) -> term ~names a ^ " = " ^ term ~names b
  | Less (a, b) -> term ~names a ^ " < " ^ term ~names b
  | At_most (a, b) -> term ~names a ^ " <= " ^ term ~names b

(** A formula whose free variables have names of their own already, its bound
    ones named unlike all that is [taken]. *)
let written_formula ~taken f =
  let rec go names f =
    let inner g =
      match g with Atom _ | Not _ -> go names g | _ -> "(" ^ go names g ^ ")"
    in
    let quantified word (b : binder) g =
      let n = unlike (names @ taken) b.hint in
      Printf.sprintf "for %s %s %s: %s" word (sort b.ranges_over)
        (Words.variable n)
        (go (n :: names) g)
    in
    match f with
    | Atom a -> written_atom ~names a
    | Not (Atom (Equal (a, b))) -> term ~names a ^ " != " ^ term ~names b
    | Not g -> "not " ^ inner g
    | And [] -> "true"
    | Or [] -> "false"
    | And gs -> String.concat " and " (List.map inner gs)
    | Or gs -> String.concat " or " (List.map inner gs)
    | Implies (a, b) -> "if " ^ inner a ^ " then " ^ inner b
    | Iff (a, b) -> inner a ^ " if and only if " ^ inner b
    | Forall (b, g) -> quantified "every" b g
    | Exists (b, g) -> quantified "some" b g
  in
  go [] f

let names_of vars = List.map (fun (v : var) -> v.name) vars

(** [avoid]: the names of constants that the formula may not mention. *)
let formula ?(avoid = []) f =
  let constants = avoid @ symbols f in
  let f = substitute (apart constants (free_vars f)) f in
  written_formula ~taken:(constants @ names_of (free_vars f)) f

let atom a = formula (Atom a)
let fact f = atom (Holds f)

(** A rule with its variables named apart, and under those names. *)
let rule_symbols r =
  List.concat_map symbols
    (Atom (Holds r.conclude.about)
    :: List.map (fun (c : condition) -> c.test) r.given)

let rule_apart ?(avoid = []) r =
  let renamed = apart (avoid @ rule_symbols r) (rule_vars r) in
  let about =
    {
      r.conclude.about with
      args = List.map (substitute_term renamed) r.conclude.about.args;
    }
  in
  {
    r with
    conclude = { r.conclude with about };
    given =
      List.map
        (fun (c : condition) -> { c with test = substitute renamed c.test })
        r.given;
  }

let conclusion c =
  (if c.positive then "" else "not ") ^ written_atom ~names:[] (Holds c.about)

(** [beside]: the names of variables declared for it and not used in it, which
    its bound variables may not have either. *)
let rule ?(avoid = []) ?(beside = []) r =
  let r = rule_apart ~avoid r in
  let taken = avoid @ rule_symbols r @ names_of (rule_vars r) @ beside in
  let condition (c : condition) =
    match c with
    | { test = Atom _; _ } -> written_formula ~taken (wants c)
    | { wanted; test } ->
        (if wanted then "" else "not ")
        ^ "("
        ^ written_formula ~taken test
        ^ ")"
  in
  match r.given with
  | [] -> conclusion r.conclude
  | cs ->
      conclusion r.conclude ^ " if "
      ^ String.concat " and " (List.map condition cs)

(** {1 Results} *)

let limit = function
  | Outcome.Depth -> "depth"
  | Steps -> "steps"
  | Answers -> "answers"
  | Facts -> "derived facts"

let assumption = function
  | Outcome.Complete_pred p -> Printf.sprintf "every true %S is known" p
  | Complete_sort s -> Printf.sprintf "every %s is listed" s

let unknown = function
  | Outcome.Open_pred p ->
      Printf.sprintf
        "%S is open: what is not stated or derived of it is not known" p
  | Open_sort s -> Printf.sprintf "the %s listed may not be all of them" s
  | Not_bounded { variable; sort = s; such_as } ->
      let example =
        match such_as with
        | None -> ""
        | Some p ->
            let place = ref false in
            let args =
              List.map
                (fun s' ->
                  if s' = s && not !place then (
                    place := true;
                    variable)
                  else sort s')
                p.over
            in
            Printf.sprintf ", such as %s(%s)" p.pname (String.concat ", " args)
      in
      Printf.sprintf
        "nothing limits which %s to try for %s; add a condition that does%s"
        (sort s) variable example
  | No_value t -> Printf.sprintf "the value of %s is not given" (term t)
  | Search_stopped l ->
      Printf.sprintf "the search reached its limit of %s" (limit l)
  | Rule_not_evaluated r ->
      Printf.sprintf "rule %S cannot be worked out from facts alone" r
  | Not_bound f ->
      Printf.sprintf "%s needs its variables bound, and nothing binds them"
        (formula f)
  | Not_checked f ->
      Printf.sprintf
        "%s is shown, but whether it can be shown to be otherwise too is not \
         settled"
        (formula f)
  | Circular f ->
      Printf.sprintf "%s cannot be settled without settling itself first"
        (formula f)

let rec derivation ?(indent = "") (d : Outcome.derivation) =
  let said = if d.holds then "true" else "false" in
  let how, below =
    match d.because with
    | Outcome.Stated { source = Some s; _ } -> (" (stated: " ^ s ^ ")", [])
    | Stated { source = None; _ } -> (" (stated)", [])
    | By_rule { rule; bindings; conditions } ->
        let b =
          match bindings with
          | [] -> ""
          | bs ->
              ", with "
              ^ String.concat ", "
                  (List.map (fun ((v : var), t) -> v.name ^ " = " ^ term t) bs)
        in
        (Printf.sprintf " (by rule %S%s)" rule b, conditions)
    | Computed -> (" (worked out)", [])
    | Not_derivable | Ruled_out _ -> (" (not derivable)", [])
    | From_parts ds -> ("", ds)
    | Instance (x, d') ->
        ( Printf.sprintf " (%s %s)"
            (if d.holds then "for example" else "not so for")
            (term x),
          [ d' ] )
    | Every_instance [] -> (
        match d.claim with
        | Forall ({ ranges_over = Value _ as s; _ }, _)
        | Exists ({ ranges_over = Value _ as s; _ }, _) ->
            (Printf.sprintf " (so whatever %s it is)" (sort s), [])
        | _ -> (" (there is nothing to go through)", []))
    | Every_instance xs ->
        ( Printf.sprintf " (so for each of %s)"
            (String.concat ", " (List.map (fun (x, _) -> term x) xs)),
          List.map snd xs )
  in
  String.concat "\n"
    ((indent ^ said ^ ": " ^ formula d.claim ^ how)
    ::
    (match d.because with
    | Ruled_out a -> absence ~indent:(indent ^ "  ") a
    | _ -> List.map (derivation ~indent:(indent ^ "  ")) below))

(** Why each rule that could conclude it does not, one line for each case. *)
and absence ~indent (a : Outcome.absence) =
  let rec cases rule_name given (f : Outcome.failure) =
    let line says =
      Printf.sprintf "%snot by rule %S%s: %s" indent rule_name
        (match given with
        | [] -> ""
        | gs -> ", given " ^ String.concat " and " (List.rev gs))
        says
    in
    match f with
    | Already -> []
    | Fails (_, d) ->
        [ line "a condition fails"; derivation ~indent:(indent ^ "  ") d ]
    | Matching (_, a, []) ->
        let again = if a.ways = None then ", as above" else "" in
        line (Printf.sprintf "there is no %s%s" (fact a.pattern) again)
        :: absence ~indent:(indent ^ "  ") a
    | Matching (_, a, fs) ->
        List.concat
          (List.map2
             (fun known f -> cases rule_name (fact known :: given) f)
             a.but fs)
    | Each_of (v, xs) ->
        List.concat_map
          (fun (x, f) -> cases rule_name ((v.name ^ " = " ^ term x) :: given) f)
          xs
  in
  List.concat_map
    (fun (name, f) -> cases name [] f)
    (Option.value ~default:[] a.ways)

let answer ?(indent = "") (a : Outcome.answer) =
  let rests =
    match a.rests_on with
    | [] -> []
    | rs ->
        [
          indent ^ "  resting on: "
          ^ String.concat "; " (List.map assumption rs);
        ]
  in
  String.concat "\n" (derivation ~indent:(indent ^ "  ") a.derivation :: rests)

let verdict = function
  | Outcome.True a -> "TRUE\n" ^ answer a
  | False a -> "FALSE\n" ^ answer a
  | Contradiction (yes, no) ->
      "CONTRADICTION over "
      ^ formula yes.derivation.claim
      ^ "\n  for:\n" ^ answer ~indent:"  " yes ^ "\n  against:\n"
      ^ answer ~indent:"  " no
  | Unknown why ->
      "UNKNOWN\n"
      ^ String.concat "\n" (List.map (fun w -> "  " ^ unknown w) why)

let ending = function
  | Outcome.Searched_everything -> "searched everything"
  | Stopped l -> Printf.sprintf "stopped at the limit of %s" (limit l)
  | Unsettled why ->
      "ran to the end, with branches unsettled:\n"
      ^ String.concat "\n" (List.map (fun w -> "  " ^ unknown w) why)
  | Contradicted (yes, _) ->
      Printf.sprintf
        "searched everything; more could be reached only through %s, which is \
         both true and false"
        (formula yes.derivation.claim)

let bindings = function
  | [] -> "yes"
  | bs ->
      String.concat ", "
        (List.map (fun ((v : var), t) -> v.name ^ " = " ^ term t) bs)

(** Up to [most] answers of a stream, one line each unless [derivations], then
    how it ended. *)
let answers ?(most = 20) ?(derivations = false) (next : Outcome.answers) =
  let rec go n next acc =
    if n >= most then List.rev ("(no more asked for)" :: acc)
    else
      match next () with
      | Outcome.Answer (a, next) ->
          let line = "answer: " ^ bindings a.bindings in
          let line = if derivations then line ^ "\n" ^ answer a else line in
          go (n + 1) next (line :: acc)
      | End e -> List.rev (("end: " ^ ending e) :: acc)
  in
  String.concat "\n" (go 0 next [])

(** {1 Summaries}

    A derivation folded down to what it rests on: the claim, how many cases were
    gone through, and its leaves grouped by kind. Nothing is dropped from what
    it rests on; only the steps between are left out. *)

let rec cases (d : Outcome.derivation) =
  match d.because with
  | Every_instance xs -> List.fold_left (fun n (_, d) -> n + cases d) 0 xs
  | _ -> 1

let summary ?(indent = "") (d : Outcome.derivation) =
  let stated = ref [] and derived = ref [] and absent = ref [] in
  let computed = ref 0 in
  let add r x = if not (List.mem x !r) then r := !r @ [ x ] in
  let rec walk (d : Outcome.derivation) =
    let said = (if d.holds then "" else "not ") ^ formula d.claim in
    match d.because with
    | Outcome.Stated _ -> add stated said
    | By_rule { rule; conditions; _ } ->
        add derived (Printf.sprintf "%s (rule %S)" said rule);
        List.iter walk conditions
    | Computed -> incr computed
    | Not_derivable -> add absent (formula d.claim)
    | Ruled_out a ->
        add absent (formula d.claim);
        rules a
    | From_parts ds -> List.iter walk ds
    | Instance (_, d) -> walk d
    | Every_instance xs -> List.iter (fun (_, d) -> walk d) xs
  and rules (a : Outcome.absence) =
    List.iter (fun (_, f) -> failure f) (Option.value ~default:[] a.ways)
  and failure = function
    (* Another absence that explains this one is a step between. *)
    | Fails (_, { because = Ruled_out _; _ }) -> ()
    | Fails (_, d) -> walk d
    | Matching (_, _, fs) -> List.iter failure fs
    | Each_of (_, xs) -> List.iter (fun (_, f) -> failure f) xs
    | Already -> ()
  in
  walk d;
  let n = cases d in
  (* The example, or counterexample, through nested quantifiers. *)
  let rec chain (d : Outcome.derivation) =
    match d.because with
    | Instance (x, d') -> term x :: chain d'
    | From_parts [ d' ] -> chain d'
    | _ -> []
  in
  let example =
    match chain d with
    | [] -> ""
    | xs ->
        Printf.sprintf " (%s %s)"
          (if d.holds then "for example" else "not so for")
          (String.concat ", " xs)
  in
  let line label = function
    | [] -> []
    | xs -> [ indent ^ "  " ^ label ^ ": " ^ String.concat "; " xs ]
  in
  String.concat "\n"
    (((indent ^ if d.holds then "true: " else "false: ")
     ^ formula d.claim
     ^ (if n > 1 then Printf.sprintf " (so for each of %d cases)" n else "")
     ^ example)
     :: line "stated" !stated
    @ line "derived" !derived
    @ line "not derivable" !absent
    @
    if !computed = 0 then []
    else [ Printf.sprintf "%s  worked out: %d" indent !computed ])

let verdict_summary = function
  | Outcome.True a | False a ->
      let rests =
        match a.rests_on with
        | [] -> []
        | rs ->
            [ "  resting on: " ^ String.concat "; " (List.map assumption rs) ]
      in
      String.concat "\n"
        ((if a.derivation.holds then "TRUE" else "FALSE")
        :: summary ~indent:"  " a.derivation
        :: rests)
  | v -> verdict v
