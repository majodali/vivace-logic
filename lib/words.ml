(** How a name is written, so that it is read back as that name (L17).

    A name is one or more words: [may confirm]. One that would be taken for
    something else, such as [search and rescue], stands in backquotes. *)

(** The words that join formulas. *)
let joining = [ "if"; "then"; "and"; "or"; "not" ]

(** After "for". *)
let quantifying = [ "every"; "some"; "any" ]

let built_in_sorts = [ "whole number"; "date"; "text" ]

(** Letters of any alphabet, digits, and what may stand in a word. *)
let in_word = function
  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' | '-' -> true
  | ch -> Char.code ch >= 128

let is_word w = w <> "" && String.for_all in_word w

(** Whether a word can begin a number or a date, and so not a name. *)
let like_a_number w = match w.[0] with '0' .. '9' | '-' -> true | _ -> false

(** Text between two [mark]s, on one line. *)
let quoted mark s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b mark;
  String.iter
    (fun ch ->
      match ch with
      | '\n' -> Buffer.add_string b "\\n"
      | '\t' -> Buffer.add_string b "\\t"
      | '\\' -> Buffer.add_string b "\\\\"
      | ch when ch = mark ->
          Buffer.add_char b '\\';
          Buffer.add_char b ch
      | ch when Char.code ch < 32 || Char.code ch = 127 ->
          Buffer.add_string b (Printf.sprintf "\\%03d" (Char.code ch))
      | ch -> Buffer.add_char b ch)
    s;
  Buffer.add_char b mark;
  Buffer.contents b

let text = quoted '"'

let name s =
  let words = String.split_on_char ' ' s in
  let rec for_every = function
    | "for" :: w :: _ when List.mem w quantifying -> true
    | _ :: rest -> for_every rest
    | [] -> false
  in
  if
    List.for_all is_word words
    && (not (like_a_number s))
    && (not (List.exists (fun w -> List.mem w joining) words))
    && (not (for_every words))
    && not (List.mem s [ "true"; "false" ])
  then s
  else quoted '`' s

(** A variable's name is one word, so that in "for every whole number n" the
    last word is the variable and the rest is the sort. *)
let variable s =
  if String.contains s ' ' || List.mem s quantifying then quoted '`' s
  else name s

(** The name of a declared sort. *)
let sort s = if List.mem s built_in_sorts then quoted '`' s else name s

(** Whether a line begins as a heading for variables does. *)
let declares line =
  match List.filter (( <> ) "") (String.split_on_char ' ' line) with
  | "for" :: "any" :: _ -> true
  | _ -> false

(** The name of a rule, a constraint or a theory, which stands before a colon or
    at the end of a line and may have any words in it. *)
let label s =
  if
    s = ""
    || String.exists
         (fun ch ->
           Char.code ch < 32
           || Char.code ch = 127
           || List.mem ch [ ':'; '`'; '"'; '#' ])
         s
    || String.trim s <> s
    || declares s
  then quoted '`' s
  else s
