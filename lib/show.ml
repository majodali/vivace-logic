(** Logic and results written for people. *)

open Logic

let value = function
  | Int_value n -> string_of_int n
  | Date_value { year; month; day } ->
      Printf.sprintf "%04d-%02d-%02d" year month day
  | Text_value s -> Printf.sprintf "%S" s

let sort = function
  | Named s -> s
  | Value Int -> "whole number"
  | Value Date -> "date"
  | Value Text -> "text"

(** [names] holds the names of the bound variables, innermost first. *)
let rec term ?(names = []) = function
  | Var v -> v.name
  | Bound i -> (
      match List.nth_opt names i with
      | Some n -> n
      | None -> "?" ^ string_of_int i)
  | Apply (f, []) -> f
  | Apply (f, ts) ->
      f ^ "(" ^ String.concat ", " (List.map (term ~names) ts) ^ ")"
  | Literal v -> value v

let fact ?(names = []) { pred; args } =
  pred ^ "(" ^ String.concat ", " (List.map (term ~names) args) ^ ")"

let atom ?(names = []) = function
  | Holds f -> fact ~names f
  | Equal (a, b) -> term ~names a ^ " = " ^ term ~names b
  | Less (a, b) -> term ~names a ^ " < " ^ term ~names b
  | At_most (a, b) -> term ~names a ^ " <= " ^ term ~names b

let formula ?(names = []) f =
  let fresh names hint =
    let rec go h = if List.mem h names then go (h ^ "'") else h in
    go hint
  in
  let rec go names f =
    let inner g =
      match g with Atom _ | Not _ -> go names g | _ -> "(" ^ go names g ^ ")"
    in
    match f with
    | Atom a -> atom ~names a
    | Not (Atom (Equal (a, b))) -> term ~names a ^ " != " ^ term ~names b
    | Not g -> "not " ^ inner g
    | And [] -> "true"
    | Or [] -> "false"
    | And gs -> String.concat " and " (List.map inner gs)
    | Or gs -> String.concat " or " (List.map inner gs)
    | Implies (a, b) -> "if " ^ inner a ^ " then " ^ inner b
    | Iff (a, b) -> inner a ^ " if and only if " ^ inner b
    | Forall (b, g) ->
        let n = fresh names b.hint in
        Printf.sprintf "for every %s %s: %s" (sort b.ranges_over) n
          (go (n :: names) g)
    | Exists (b, g) ->
        let n = fresh names b.hint in
        Printf.sprintf "for some %s %s: %s" (sort b.ranges_over) n
          (go (n :: names) g)
  in
  go names f

let condition (c : condition) =
  if c.wanted then atom c.atom else formula (Not (Atom c.atom))

let rule r =
  let head =
    (if r.conclude.positive then "" else "not ") ^ fact r.conclude.about
  in
  match r.given with
  | [] -> head
  | cs -> head ^ " if " ^ String.concat " and " (List.map condition cs)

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
  | Unlisted_sort s ->
      Printf.sprintf
        "no %s is listed, so they cannot be gone through one by one" (sort s)
  | No_value t -> Printf.sprintf "the value of %s is not given" (term t)
  | Search_stopped l ->
      Printf.sprintf "the search reached its limit of %s" (limit l)
  | Rule_not_evaluated r ->
      Printf.sprintf "rule %S cannot be worked out from facts alone" r
  | Not_bound f ->
      Printf.sprintf "%s needs its variables bound, and nothing binds them"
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
    | Not_derivable -> (" (not derivable)", [])
    | From_parts ds -> ("", ds)
    | Instance (x, d') ->
        ( Printf.sprintf " (%s %s)"
            (if d.holds then "for example" else "not so for")
            (term x),
          [ d' ] )
    | Every_instance [] -> (" (there is nothing to go through)", [])
    | Every_instance xs ->
        ( Printf.sprintf " (so for each of %s)"
            (String.concat ", " (List.map (fun (x, _) -> term x) xs)),
          List.map snd xs )
  in
  String.concat "\n"
    ((indent ^ said ^ ": " ^ formula d.claim ^ how)
    :: List.map (derivation ~indent:(indent ^ "  ")) below)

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
      "CONTRADICTION\n  for:\n" ^ answer ~indent:"  " yes ^ "\n  against:\n"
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
