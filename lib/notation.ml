(** The written notation (L17 to L19): theories, what is known, and questions,
    as text and back.

    What is written and read back is the same (R3), but for an "and" or an "or"
    of one part, which is that part: see [plain]. A text with two readings is
    refused, and so is a name that nothing declares. *)

open Logic

type part =
  | Theory of { name : string; theory : theory }
  | Known of {
      of_theory : string;  (** a theory above it, or one given *)
      called : string option;
      adds_to : string option;
          (** what is called so, known for the same theory, above it or given
              (L23) *)
      says : Interpretation.t;  (** what is written here *)
      known : Interpretation.t;  (** that and all it adds to *)
    }
  | Ask of query  (** of what is above it *)

(** What is known for a theory, by itself or added to what is called so. *)
let known_for ?called ?adds_to of_theory says =
  let base = Option.fold ~none:Interpretation.nothing ~some:snd adds_to in
  Known
    {
      of_theory;
      called;
      adds_to = Option.map fst adds_to;
      says;
      known = Interpretation.add base says;
    }

type fault = { line : int; says : string }

let show_fault f = Printf.sprintf "line %d: %s" f.line f.says

(** A formula with every "and" and "or" of one part replaced by that part. *)
let rec plain = function
  | Atom a -> Atom a
  | Not f -> Not (plain f)
  | And [ f ] | Or [ f ] -> plain f
  | And fs -> And (List.map plain fs)
  | Or fs -> Or (List.map plain fs)
  | Implies (a, b) -> Implies (plain a, plain b)
  | Iff (a, b) -> Iff (plain a, plain b)
  | Forall (b, f) -> Forall (b, plain f)
  | Exists (b, f) -> Exists (b, plain f)

(** Whether two parts say the same: whatever variables are called, and in
    whatever order functions, constants and facts are declared. *)
let same a b =
  match (a, b) with
  | Theory a, Theory b ->
      let t = a.theory and u = b.theory in
      let funcs (t : theory) = List.sort compare t.signature.funcs in
      let preds (t : theory) = List.sort compare t.signature.preds in
      a.name = b.name
      && t.signature.sorts = u.signature.sorts
      && funcs t = funcs u
      && preds t = preds u
      && List.equal equal_rule t.rules u.rules
      && List.equal
           (fun k l ->
             k.constraint_name = l.constraint_name
             && equal (plain k.must_hold) l.must_hold)
           t.constraints u.constraints
  | Known a, Known b ->
      a.of_theory = b.of_theory && a.called = b.called && a.adds_to = b.adds_to
      && a.says = b.says && a.known = b.known
  | Ask a, Ask b ->
      let bare (q : query) =
        let s =
          List.mapi
            (fun i (v : var) -> (v, Var { name = ""; id = -i; sort = v.sort }))
            q.find
        in
        (List.map snd s, substitute s (plain q.such_that))
      in
      let f, a = bare a and g, b = bare b in
      f = g && equal a b
  | _ -> false

(** {1 Writing} *)

let commas = String.concat ", "
let indented n = List.map (fun l -> String.make n ' ' ^ l)

(** [person x, y and date d]: in the order given. *)
let declared vars =
  let rec group = function
    | [] -> []
    | (v : var) :: rest -> (
        match group rest with
        | (s, vs) :: groups when s = v.sort -> (s, v :: vs) :: groups
        | groups -> (v.sort, [ v ]) :: groups)
  in
  String.concat " and "
    (List.map
       (fun (s, vs) ->
         Show.sort s ^ " "
         ^ commas (List.map (fun (v : var) -> Words.variable v.name) vs))
       (group vars))

(** Rules one after another share a heading for their variables where a name is
    of one sort in all of them. *)
let write_rules avoid rules =
  let beside =
    List.concat_map
      (fun r -> Show.names_of (rule_vars (Show.rule_apart ~avoid r)))
      rules
  in
  let vars_of = rule_vars in
  let line avoid r =
    Words.label r.rule_name ^ ": " ^ Show.rule ~avoid ~beside r
  in
  let fits (vars : var list) (more : var list) =
    List.for_all
      (fun (v : var) ->
        List.for_all (fun (w : var) -> w.name <> v.name || w.sort = v.sort) vars)
      more
  in
  let add (vars : var list) (more : var list) =
    vars
    @ List.filter
        (fun (v : var) ->
          not (List.exists (fun (w : var) -> w.name = v.name) vars))
        more
  in
  let rec go = function
    | [] -> []
    | r :: rest -> (
        let r = Show.rule_apart ~avoid r in
        match vars_of r with
        | [] -> line avoid r :: go rest
        | vars ->
            let rec gather vars lines = function
              | r :: rest
                when let vs = vars_of (Show.rule_apart ~avoid r) in
                     vs <> [] && fits vars vs ->
                  let vs = vars_of (Show.rule_apart ~avoid r) in
                  gather (add vars vs) (line avoid r :: lines) rest
              | rest -> (vars, List.rev lines, rest)
            in
            let vars, lines, rest = gather vars [ line avoid r ] rest in
            let by_sort =
              List.stable_sort
                (fun (v : var) (w : var) -> compare v.sort w.sort)
                vars
            in
            (("for any " ^ declared by_sort ^ ":") :: indented 2 lines)
            @ go rest)
  in
  go rules

let symbols sg = List.map (fun f -> f.fname) sg.funcs

let section title = function
  | [] -> []
  | lines -> (title ^ ":") :: indented 2 lines

let on_one_line title = function
  | [] -> []
  | names -> [ title ^ ": " ^ commas names ]

let write_theory name (t : theory) =
  let sg = t.signature in
  let over sorts = "(" ^ commas (List.map Show.sort sorts) ^ ")" in
  let func f = Words.name f.fname ^ over f.takes ^ ": " ^ Show.sort f.gives in
  let is_constant f = f.takes = [] && f.role = Constructor in
  let constants = List.filter is_constant sg.funcs in
  let of_role role =
    List.filter (fun f -> f.role = role && not (is_constant f)) sg.funcs
  in
  let constant_sorts =
    List.fold_left
      (fun acc f -> if List.mem f.gives acc then acc else acc @ [ f.gives ])
      [] constants
  in
  let avoid = symbols sg in
  let facts ~worked_out =
    List.filter_map
      (fun p ->
        if p.worked_out = worked_out then Some (Words.name p.pname ^ over p.over)
        else None)
      sg.preds
  in
  ("theory " ^ Words.label name)
  :: ""
  :: (on_one_line "sorts" (List.map Words.sort sg.sorts)
     @ section "constants"
         (List.map
            (fun s ->
              Show.sort s ^ ": "
              ^ commas
                  (List.filter_map
                     (fun f ->
                       if f.gives = s then Some (Words.name f.fname) else None)
                     constants))
            constant_sorts)
     @ section "constructors" (List.map func (of_role Constructor))
     @ section "functions" (List.map func (of_role Function))
     @ section "facts" (facts ~worked_out:false)
     @ section "worked out" (facts ~worked_out:true))
  @ (match section "rules" (write_rules avoid t.rules) with
    | [] -> []
    | lines -> "" :: lines)
  @
  match
    section "must hold"
      (List.map
         (fun k ->
           Words.label k.constraint_name
           ^ ": "
           ^ Show.formula ~avoid k.must_hold)
         t.constraints)
  with
  | [] -> []
  | lines -> "" :: lines

let write_known ?called ?adds_to name (k : Interpretation.t) =
  let named title = function
    | None -> []
    | Some n -> [ title ^ ": " ^ Words.label n ]
  in
  let stated (s : Interpretation.stated) =
    Show.conclusion s.fact
    ^ match s.source with None -> "" | Some from -> " from " ^ Words.text from
  in
  ("known for " ^ Words.label name)
  :: ""
  :: (named "called" called @ named "adds to" adds_to
     @ section "things"
         (List.map
            (fun (s, xs) ->
              String.trim
                (Words.sort s ^ ": "
                ^ commas (List.map (fun x -> Show.term x) xs)))
            k.things)
     @ section "stated" (List.map stated k.facts)
     @ section "values"
         (List.map
            (fun (v : Interpretation.function_value) ->
              Show.term (Apply (v.func, v.args)) ^ " = " ^ Show.term v.is)
            k.values)
     @ on_one_line "open" (List.map Words.name k.open_preds)
     @ on_one_line "open sorts" (List.map Words.sort k.open_sorts))

let write_ask avoid (q : query) =
  let avoid = avoid @ Show.symbols q.such_that in
  let more = List.filter (fun v -> not (List.mem v q.find)) in
  let renamed = Show.apart avoid (q.find @ more (free_vars q.such_that)) in
  let f = Show.formula ~avoid (substitute renamed q.such_that) in
  match q.find with
  | [] -> "ask: " ^ f
  | find ->
      let now v =
        match List.assoc v renamed with Var v -> v | _ -> assert false
      in
      "ask for any " ^ declared (List.map now find) ^ ": " ^ f

(** [theories]: those that the parts speak of and do not hold. *)
let write ?(theories = []) parts =
  let rec go avoid theories asked = function
    | [] -> []
    | part :: rest ->
        let gap = if asked = None then [] else [ "" ] in
        let lines, avoid, theories, asks =
          match part with
          | Theory { name; theory } ->
              ( gap @ write_theory name theory,
                symbols theory.signature,
                (name, theory) :: theories,
                false )
          | Known { of_theory; called; adds_to; says; _ } ->
              let avoid =
                match List.assoc_opt of_theory theories with
                | Some t -> symbols t.signature
                | None -> []
              in
              ( gap @ write_known ?called ?adds_to of_theory says,
                avoid,
                theories,
                false )
          | Ask q ->
              ( (if asked = Some true then [] else gap) @ [ write_ask avoid q ],
                avoid,
                theories,
                true )
        in
        lines @ go avoid theories (Some asks) rest
  in
  String.concat "\n" (go [] theories None parts) ^ "\n"

(** {1 Reading}

    A text is lines, each beneath the one it is set in from. What each heading
    holds is read on its own, so that one fault does not hide the next. *)

exception Bad of fault

let bad line fmt = Printf.ksprintf (fun says -> raise (Bad { line; says })) fmt

(** {2 Lines} *)

type node = { at : int; said : string; below : node list }

(** The place of the first of [marks] outside quotes, if any. *)
let find_outside at marks s =
  let n = String.length s in
  let rec go i within =
    if i >= n then
      match within with
      | Some q -> bad at "what %c opens is not closed on its line." q
      | None -> None
    else
      match (within, s.[i]) with
      | Some _, '\\' -> go (i + 2) within
      | Some q, ch when ch = q -> go (i + 1) None
      | Some _, _ -> go (i + 1) within
      | None, ch when List.mem ch marks -> Some i
      | None, (('"' | '`') as q) -> go (i + 1) (Some q)
      | None, _ -> go (i + 1) None
  in
  go 0 None

let lines_of keep text =
  let line i s =
    keep (fun () ->
        let at = i + 1 in
        let s =
          match find_outside at [ '#' ] s with
          | Some i -> String.sub s 0 i
          | None -> s
        in
        let said = String.trim s in
        if said = "" then None
        else
          let rec indent i =
            match s.[i] with
            | ' ' -> indent (i + 1)
            | '\t' -> bad at "a tab sets this line in: use spaces."
            | _ -> i
          in
          Some (indent 0, at, said))
  in
  List.filter_map Fun.id (List.mapi line (String.split_on_char '\n' text))

let rec nest = function
  | [] -> []
  | (indent, at, said) :: rest ->
      let rec split deeper = function
        | ((i, _, _) as l) :: rest when i > indent -> split (l :: deeper) rest
        | rest -> (List.rev deeper, rest)
      in
      let below, rest = split [] rest in
      (match rest with
      | (i, at, _) :: _ when i < indent ->
          bad at
            "this line is set in less than the one it follows, and more than \
             what they are beneath."
      | _ -> ());
      { at; said; below = nest below } :: nest rest

(** {2 Words} *)

type token =
  | Word of string
  | Quoted of string  (** a name in backquotes *)
  | Text of string
  | Sign of string
  | Key of string  (** what the notation keeps for itself *)

let unquote at s =
  let b = Buffer.create (String.length s) in
  let rec go i =
    if i < String.length s then
      match s.[i] with
      | '\\' when i + 1 < String.length s -> (
          match s.[i + 1] with
          | 'n' ->
              Buffer.add_char b '\n';
              go (i + 2)
          | 't' ->
              Buffer.add_char b '\t';
              go (i + 2)
          | ('\\' | '"' | '`') as ch ->
              Buffer.add_char b ch;
              go (i + 2)
          | '0' .. '9' when i + 3 < String.length s -> (
              match int_of_string_opt ("0u" ^ String.sub s (i + 1) 3) with
              | Some n when n < 256 ->
                  Buffer.add_char b (Char.chr n);
                  go (i + 4)
              | _ -> bad at "\\%s is not a character." (String.sub s (i + 1) 3))
          | ch -> bad at "\\%c means nothing in quotes; write \\\\ for a \\." ch
          )
      | ch ->
          Buffer.add_char b ch;
          go (i + 1)
  in
  go 0;
  Buffer.contents b

let words at s =
  let n = String.length s in
  let rec go i acc =
    if i >= n then List.rev acc
    else
      let sign k = go (i + k) ((at, Sign (String.sub s i k)) :: acc) in
      match s.[i] with
      | ' ' | '\t' | '\r' -> go (i + 1) acc
      | ('"' | '`') as q ->
          let rec close j =
            if j >= n then bad at "what %c opens is not closed on its line." q
            else if s.[j] = '\\' then close (j + 2)
            else if s.[j] = q then j
            else close (j + 1)
          in
          let j = close (i + 1) in
          let inside = unquote at (String.sub s (i + 1) (j - i - 1)) in
          go (j + 1)
            ((at, if q = '"' then Text inside else Quoted inside) :: acc)
      | '(' | ')' | ',' | ':' | '=' -> sign 1
      | '!' when i + 1 < n && s.[i + 1] = '=' -> sign 2
      | '<' when i + 1 < n && s.[i + 1] = '=' -> sign 2
      | '<' -> sign 1
      | '>' -> bad at "write what is less on the left: a < b, or a <= b."
      | '.'
        when i > 0
             && i + 1 < n
             && String.for_all
                  (fun ch -> ch >= '0' && ch <= '9')
                  (Printf.sprintf "%c%c" s.[i - 1] s.[i + 1]) ->
          bad at "a number is a whole number here: it has no point in it."
      | ch when Words.in_word ch ->
          let j = ref i in
          while !j < n && Words.in_word s.[!j] do
            incr j
          done;
          go !j ((at, Word (String.sub s i (!j - i))) :: acc)
      | ch ->
          bad at
            "%c is not part of the notation. A name with it in stands in \
             backquotes: `like this`."
            ch
  in
  go 0 []

(** The words kept for joining, which a name has only in backquotes. *)
let rec keys = function
  | (at, Word "if")
    :: (_, Word "and")
    :: (_, Word "only")
    :: (_, Word "if")
    :: rest ->
      (at, Key "if and only if") :: keys rest
  | (at, Word "for") :: (_, Word w) :: rest when List.mem w Words.quantifying ->
      (at, Key ("for " ^ w)) :: keys rest
  | (at, Word w) :: rest when List.mem w Words.joining ->
      (at, Key w) :: keys rest
  | t :: rest -> t :: keys rest
  | [] -> []

(** A line and all that is beneath it, as one. *)
let rec tokens_of n = words n.at n.said @ List.concat_map tokens_of n.below

let tokens n = keys (tokens_of n)

(** {2 What is read from words} *)

type reader = {
  mutable left : (int * token) list;
  mutable line : int;  (** of what was read last *)
  sg : signature;
  mutable vars : var list;  (** declared above *)
}

let reader sg vars line left = { left; line; sg; vars }
let peek r = match r.left with (_, t) :: _ -> Some t | [] -> None

let skip r =
  match r.left with
  | (at, _) :: rest ->
      r.line <- at;
      r.left <- rest
  | [] -> ()

let written = function
  | Word w | Key w | Sign w -> w
  | Quoted s -> Words.quoted '`' s
  | Text s -> Words.text s

let wrong r wanted =
  match r.left with
  | (at, Key k) :: _ ->
      bad at
        "%s is wanted where %S stands. If that is part of a name, the name \
         stands in backquotes: `like this`."
        wanted k
  | (at, t) :: _ -> bad at "%s is wanted where %s stands." wanted (written t)
  | [] -> bad r.line "%s is wanted at the end." wanted

let sign r s =
  if peek r = Some (Sign s) then skip r else wrong r (Printf.sprintf "%S" s)

let at_end r = if r.left <> [] then wrong r "the end of this"
let looks_at_sign r s = peek r = Some (Sign s)

(** The words that stand together here: a name, a number or a date. *)
let run r =
  let rec go acc =
    match peek r with
    | Some (Word w) ->
        skip r;
        go (w :: acc)
    | _ -> List.rev acc
  in
  go []

let name_of r = function
  | [] -> wrong r "a name"
  | first :: _ as ws ->
      let s = String.concat " " ws in
      if Words.like_a_number first then
        bad r.line "%s begins as a number does: as a name, write %s." s
          (Words.quoted '`' s)
      else s

let name r =
  match peek r with
  | Some (Quoted s) ->
      skip r;
      s
  | _ -> name_of r (run r)

let sort r =
  match peek r with
  | Some (Quoted s) ->
      skip r;
      Named s
  | _ -> (
      match name r with
      | "whole number" -> Value Int
      | "date" -> Value Date
      | "text" -> Value Text
      | s -> Named s)

let separated r one =
  let rec go acc =
    let x = one r in
    if looks_at_sign r "," then (
      skip r;
      go (x :: acc))
    else List.rev (x :: acc)
  in
  go []

let between_brackets r one =
  sign r "(";
  if looks_at_sign r ")" then (
    skip r;
    [])
  else
    let xs = separated r one in
    sign r ")";
    xs

(** A new variable: not under the name of a constant, or of another variable
    that could be meant where it is. *)
let new_variable r taken n sort =
  if List.exists (fun f -> f.fname = n) r.sg.funcs then
    bad r.line
      "%s is declared in the theory: a variable of that name could not be told \
       from it."
      n;
  if List.mem n taken then
    bad r.line
      "%s is already a variable here: which of the two is meant could not be \
       told."
      n;
  fresh n sort

let var_names r = List.map (fun (v : var) -> v.name) r.vars

(** [person x], as after "for every": the last word is the variable. *)
let sort_and_variable r =
  let before = run r in
  match (before, peek r) with
  | [], Some (Quoted s) -> (
      skip r;
      match (run r, peek r) with
      | [ v ], _ -> (Named s, v)
      | [], Some (Quoted v) ->
          skip r;
          (Named s, v)
      | _ -> bad r.line "a sort and the name of a variable are wanted here.")
  | _, _ ->
      let sort_words, v =
        match (List.rev before, peek r) with
        | _ :: _, Some (Quoted v) ->
            skip r;
            (before, v)
        | v :: _ :: _, _ when Words.like_a_number v ->
            bad r.line
              "%s cannot be the name of a variable: it begins as a number does."
              v
        | v :: (_ :: _ as sort), _ -> (List.rev sort, v)
        | [ only ], _ ->
            bad r.line
              "%s alone: write its sort and its name, as in \"person p\"." only
        | [], _ -> wrong r "a sort and the name of a variable"
      in
      let r' =
        { r with left = List.map (fun w -> (r.line, Word w)) sort_words }
      in
      (sort r', v)

(** [person x, y and date d], as after "for any". *)
let declaration r =
  let rec go vars =
    let s, first = sort_and_variable r in
    let add vars n =
      let taken = var_names r @ List.map (fun (v : var) -> v.name) vars in
      vars @ [ new_variable r taken n s ]
    in
    let vars = add vars first in
    let rec more vars =
      if looks_at_sign r "," then (
        skip r;
        match peek r with
        | Some (Quoted n) ->
            skip r;
            more (add vars n)
        | _ -> (
            match run r with
            | [ n ] when not (Words.like_a_number n) -> more (add vars n)
            | [] -> wrong r "the name of a variable"
            | ws ->
                bad r.line
                  "%s is not the name of a variable, which is one word. \
                   Between variables of two sorts stands \"and\"."
                  (String.concat " " ws)))
      else vars
    in
    let vars = more vars in
    if peek r = Some (Key "and") then (
      skip r;
      go vars)
    else vars
  in
  go []

(** Whether one is the other but for a letter put in, left out or changed, or
    two that changed places. *)
let nearly a b =
  let a = String.lowercase_ascii a and b = String.lowercase_ascii b in
  let la = String.length a and lb = String.length b in
  let same = ref 0 in
  while !same < min la lb && a.[!same] = b.[!same] do
    incr same
  done;
  let rest s i =
    if i >= String.length s then "" else String.sub s i (String.length s - i)
  in
  let i = !same in
  a = b
  || rest a (i + 1) = rest b i
  || rest a i = rest b (i + 1)
  || rest a (i + 1) = rest b (i + 1)
  || i + 1 < la
     && i + 1 < lb
     && a.[i] = b.[i + 1]
     && a.[i + 1] = b.[i]
     && rest a (i + 2) = rest b (i + 2)

let did_you_mean n known =
  match List.filter (nearly n) known with
  | [ one ] -> Printf.sprintf " Is %s meant?" one
  | _ -> ""

(** How days are counted, for one whose words seem to try. *)
let counting_days words =
  if
    List.exists
      (fun w ->
        List.mem w [ "day"; "days"; "before"; "after"; "earlier"; "later"; "-" ])
      words
  then
    " Days are counted from a date with a number written out, as in \"14 days \
     before d\"."
  else ""

let number_or_date r = function
  | [ w ] -> (
      let digits s =
        s <> "" && String.for_all (fun ch -> ch >= '0' && ch <= '9') s
      in
      let negative = w.[0] = '-' in
      let bare = if negative then String.sub w 1 (String.length w - 1) else w in
      let signed s = int_of_string_opt (if negative then "-" ^ s else s) in
      match String.split_on_char '-' bare with
      | [ n ] when digits n -> (
          match signed n with
          | Some n -> Literal (Int_value n)
          | None -> bad r.line "%s is too large a number." w)
      | [ y; m; d ]
        when digits y && digits m && digits d
             && String.length m = 2
             && String.length d = 2 -> (
          match signed y with
          | Some year ->
              Literal
                (Date_value
                   { year; month = int_of_string m; day = int_of_string d })
          | None -> bad r.line "%s is not a date." w)
      | _ ->
          bad r.line
            "%s is neither a whole number nor a date, which is written \
             2027-04-20."
            w)
  | ws ->
      bad r.line
        "%s: a number stands alone, and as a name this is written %s.%s"
        (String.concat " " ws)
        (Words.quoted '`' (String.concat " " ws))
        (counting_days ws)

(** [14 days before], if that comes next: how many days after. *)
let count_of_days r =
  match r.left with
  | (_, Word n)
    :: (_, Word unit)
    :: (_, Word (("before" | "after") as way))
    :: _
    when Words.like_a_number n
         && List.mem unit
              [
                "day";
                "days";
                "week";
                "weeks";
                "month";
                "months";
                "year";
                "years";
              ] -> (
      let said = Printf.sprintf "%s %s %s" n unit way in
      let whole =
        if String.for_all (fun ch -> ch >= '0' && ch <= '9') n then
          int_of_string_opt n
        else None
      in
      match (whole, unit) with
      | Some n, ("day" | "days") ->
          skip r;
          skip r;
          skip r;
          Some (if way = "before" then -n else n)
      | Some n, ("week" | "weeks") when n <= max_int / 7 ->
          bad r.line "%s: only days are counted, so write %d days %s." said
            (7 * n) way
      | Some _, _ ->
          bad r.line
            "%s: only days are counted, and a %s does not always have as many. \
             Write how many days are meant."
            said
            (if String.starts_with ~prefix:"month" unit then "month" else "year")
      | None, _ ->
          bad r.line
            "%s: how many days is a whole number, with \"before\" or \"after\" \
             to say which way."
            said)
  | _ -> None

(** A term, with [bound] the names of the bound variables, innermost first. *)
let rec term bound r =
  match count_of_days r with
  | Some n -> Days (n, term bound r)
  | None -> plain_term bound r

and plain_term bound r =
  match peek r with
  | Some (Text s) ->
      skip r;
      Literal (Text_value s)
  | Some (Quoted s) ->
      skip r;
      named bound r s
  | Some (Word w) when Words.like_a_number w -> number_or_date r (run r)
  | Some (Word _) -> named bound r (name r)
  | _ -> wrong r "a term"

and named bound r n =
  if looks_at_sign r "(" then Apply (n, between_brackets r (term bound))
  else
    match List.find_index (( = ) n) bound with
    | Some i -> Bound i
    | None -> (
        match List.find_opt (fun (v : var) -> v.name = n) r.vars with
        | Some v -> Var v
        | None ->
            if List.exists (fun f -> f.fname = n) r.sg.funcs then Apply (n, [])
            else
              bad r.line
                "%s is not a constant of the theory, nor a variable here.%s%s \
                 Variables are declared: \"for any person x:\" above rules, or \
                 \"for every person x:\" in a formula."
                n
                (did_you_mean n (bound @ var_names r @ symbols r.sg))
                (counting_days (String.split_on_char ' ' n)))

(** What a comparison sign makes of the two sides: whether it is denied, and the
    atom. *)
let comparison = function
  | Some (Sign "=") -> Some (true, fun a b -> Equal (a, b))
  | Some (Sign "!=") -> Some (false, fun a b -> Equal (a, b))
  | Some (Sign "<") -> Some (true, fun a b -> Less (a, b))
  | Some (Sign "<=") -> Some (true, fun a b -> At_most (a, b))
  | _ -> None

let atom bound r =
  let compared left =
    match comparison (peek r) with
    | None -> wrong r "a comparison (=, !=, < or <=)"
    | Some (so, make) ->
        skip r;
        let right = term bound r in
        if comparison (peek r) <> None then
          bad r.line "two comparisons in one: join them with \"and\".";
        (so, make left right)
  in
  let fact_or_term n =
    if looks_at_sign r "(" then
      let args = between_brackets r (term bound) in
      if comparison (peek r) = None then (true, Holds { pred = n; args })
      else compared (Apply (n, args))
    else if comparison (peek r) = None then
      bad r.line
        "%s alone says nothing. A fact has brackets, with or without anything \
         in them: %s()."
        n (Words.name n)
    else compared (named bound r n)
  in
  match peek r with
  | Some (Quoted n) ->
      skip r;
      fact_or_term n
  | Some (Word w) when not (Words.like_a_number w) -> fact_or_term (name r)
  | Some (Word _ | Text _) -> compared (term bound r)
  | _ -> wrong r "a fact or a comparison"

let joins = function
  | Some (Key (("and" | "or" | "if and only if" | "if" | "then") as k)) ->
      Some k
  | _ -> None

let rec formula bound r =
  match peek r with
  | Some (Key "if") ->
      skip r;
      let a = part bound r in
      if peek r <> Some (Key "then") then mixed r "if ... then";
      skip r;
      let b = part bound r in
      if joins (peek r) <> None then mixed r "if ... then";
      Implies (a, b)
  | Some (Key (("for every" | "for some") as k)) ->
      skip r;
      let s, n = sort_and_variable r in
      ignore (new_variable r (bound @ var_names r) n s);
      sign r ":";
      let body = formula (n :: bound) r in
      let binder = { hint = n; ranges_over = s } in
      if k = "for every" then Forall (binder, body) else Exists (binder, body)
  | _ -> (
      let first = part bound r in
      match joins (peek r) with
      | Some (("and" | "or") as k) ->
          let rec more acc =
            if peek r = Some (Key k) then (
              skip r;
              more (part bound r :: acc))
            else if joins (peek r) <> None then mixed r k
            else List.rev acc
          in
          let parts = more [ first ] in
          if k = "and" then And parts else Or parts
      | Some "if and only if" ->
          skip r;
          let second = part bound r in
          if joins (peek r) <> None then mixed r "if and only if";
          Iff (first, second)
      | _ -> first)

and mixed : 'a. reader -> string -> 'a =
 fun r k ->
  match r.left with
  | (at, Key other) :: _ when joins (Some (Key other)) <> None ->
      bad at
        "%S and %S side by side can be read two ways: put brackets round the \
         part that belongs together."
        k other
  | _ -> wrong r "\"then\""

(** What stands on one side of a joining word: anything itself joined, or that
    begins "if" or "for", is in brackets. *)
and part bound r =
  match r.left with
  | (_, Key "not") :: _ -> (
      skip r;
      match part bound r with f -> Not f)
  | (_, Sign "(") :: _ ->
      skip r;
      let f = formula bound r in
      sign r ")";
      f
  | (_, Word (("true" | "false") as w)) :: next
    when match next with
         | (_, (Word _ | Sign ("(" | "=" | "!=" | "<" | "<="))) :: _ -> false
         | _ -> true ->
      skip r;
      if w = "true" then And [] else Or []
  | (at, Key (("if" | "for every" | "for some") as k)) :: _ ->
      bad at "a part that begins %S is put in brackets, to show where it ends."
        k
  | _ ->
      let so, a = atom bound r in
      if so then Atom a else Not (Atom a)

let whole_formula r =
  let f = formula [] r in
  at_end r;
  f

let condition r =
  let denied = peek r = Some (Key "not") in
  if denied then skip r;
  let kinds =
    "a condition of a rule is one fact or comparison, or a \"for every\" or \
     \"for some\" in brackets"
  in
  match peek r with
  | Some (Key (("for every" | "for some") as k)) ->
      bad r.line
        "a condition that begins %S is put in brackets, to show where it ends."
        k
  | Some (Key (("not" | "if") as k)) ->
      bad r.line "%s; %S does not begin one." kinds k
  | Some (Sign "(") -> (
      let line = r.line in
      skip r;
      let test = formula [] r in
      sign r ")";
      match test with
      | Forall _ | Exists _ -> { wanted = not denied; test }
      | Or _ ->
          bad (max line r.line) "%s. For \"or\", write a rule for each." kinds
      | And _ when not denied ->
          bad (max line r.line)
            "%s. Conditions joined by \"and\" need no brackets." kinds
      | Atom _ | Not (Atom _) ->
          bad (max line r.line)
            "%s: this is one fact or comparison, and needs none." kinds
      | _ -> bad (max line r.line) "%s." kinds)
  | _ ->
      let so, a = atom [] r in
      { wanted = so <> denied; test = Atom a }

let conclusion r =
  let denied = peek r = Some (Key "not") in
  if denied then skip r;
  let line = r.line in
  match atom [] r with
  | true, Holds about -> { positive = not denied; about }
  | _ -> bad (max line r.line) "a comparison cannot be concluded or stated."

let rule_body rule_name r =
  let conclude = conclusion r in
  let given =
    match peek r with
    | Some (Key "if") ->
        skip r;
        let rec more acc =
          let acc = condition r :: acc in
          match peek r with
          | Some (Key "and") ->
              skip r;
              more acc
          | Some (Key "or") ->
              bad r.line
                "the conditions of a rule are joined by \"and\". For \"or\", \
                 write a rule for each."
          | _ -> List.rev acc
        in
        more []
    | None -> []
    | Some _ -> wrong r "\"if\""
  in
  at_end r;
  { rule_name; conclude; given }

(** {2 What is under each heading} *)

type reading = { mutable faults : fault list }

(** [read], with a fault kept and [otherwise] given in its place. *)
let attempt state otherwise read =
  try read ()
  with Bad f ->
    state.faults <- f :: state.faults;
    otherwise

(** [NAME: rest], where the name may have any words in it. *)
let labelled n =
  match find_outside n.at [ ':' ] n.said with
  | None ->
      bad n.at "this line begins with a name and a colon, as in \"NAME: ...\"."
  | Some i ->
      let label = String.trim (String.sub n.said 0 i) in
      let rest = String.sub n.said (i + 1) (String.length n.said - i - 1) in
      (label, { n with said = rest })

let label_name at label =
  let n = String.length label in
  if label = "" then bad at "a name is wanted before the colon."
  else if label.[0] = '`' then
    if n >= 2 && find_outside at [ ' ' ] label = None && label.[n - 1] = '`'
    then unquote at (String.sub label 1 (n - 2))
    else bad at "a name in backquotes stands alone."
  else if String.contains label '"' then
    bad at "a name stands in backquotes, not in quotes."
  else label

type section = { from : int; title : string; inline : node; lines : node list }

let headings_of_theory =
  [
    "sorts";
    "constants";
    "constructors";
    "functions";
    "facts";
    "worked out";
    "rules";
    "must hold";
  ]

let headings_of_known =
  [ "called"; "adds to"; "things"; "stated"; "values"; "open"; "open sorts" ]

let section_of what headings n =
  let title, rest = labelled n in
  if not (List.mem title headings) then
    bad n.at "%S is not a heading of %s, which are: %s." title what
      (commas headings);
  { from = n.at; title; inline = { rest with below = [] }; lines = n.below }

let find title sections = List.find_opt (fun s -> s.title = title) sections

(** Each line beneath a heading. *)
let each state sections title read =
  match find title sections with
  | None -> []
  | Some s ->
      if String.trim s.inline.said <> "" then
        attempt state [] (fun () ->
            bad s.from "under %S each has a line of its own, set in." title)
      else
        List.concat_map (fun n -> attempt state [] (fun () -> read n)) s.lines

(** A list beside or beneath its heading. *)
let listed state sections title read =
  match find title sections with
  | None -> []
  | Some s ->
      attempt state [] (fun () ->
          let left = tokens { s.inline with below = s.lines } in
          if left = [] then []
          else
            let r =
              reader { sorts = []; funcs = []; preds = [] } [] s.from left
            in
            let xs = separated r read in
            at_end r;
            xs)

(** A name beside its heading, with its line. *)
let named state sections title =
  match find title sections with
  | None -> None
  | Some s ->
      attempt state None (fun () ->
          let label = String.trim s.inline.said in
          if label = "" || s.lines <> [] then
            bad s.from "%S takes one name, on the same line." title;
          Some (label_name s.from label, s.from))

let a_sort_name r =
  match sort r with
  | Named s -> s
  | Value _ as s ->
      bad r.line
        "%s is built in, and is not declared or listed. For a sort of your own \
         of that name, write `%s`."
        (Show.sort s) (Show.sort s)

let no_signature = { sorts = []; funcs = []; preds = [] }

(** With whether its declarations could all be read: where they could not, what
    speaks of them is not read, since each name left out would be a fault. *)
let theory state sections =
  let before = List.length state.faults in
  let sorts = listed state sections "sorts" a_sort_name in
  let on n = reader no_signature [] n.at (tokens n) in
  let constants =
    each state sections "constants" (fun n ->
        let r = on n in
        let gives = sort r in
        sign r ":";
        let names = separated r name in
        at_end r;
        List.map
          (fun fname -> { fname; takes = []; gives; role = Constructor })
          names)
  in
  let functions title role =
    each state sections title (fun n ->
        let r = on n in
        let fname = name r in
        let takes = between_brackets r sort in
        sign r ":";
        let gives = sort r in
        at_end r;
        [ { fname; takes; gives; role } ])
  in
  let constructors = functions "constructors" Constructor in
  let functions = functions "functions" Function in
  let places = ref [] in
  let place what name at =
    places := (Printf.sprintf "%s %S" what name, at) :: !places
  in
  let preds title worked_out =
    each state sections title (fun n ->
        let r = on n in
        let pname = name r in
        let over = between_brackets r sort in
        at_end r;
        if worked_out then place title pname n.at;
        [ { pname; over; worked_out } ])
  in
  let facts = preds "facts" false in
  let preds = facts @ preds "worked out" true in
  let signature =
    { sorts; funcs = constants @ constructors @ functions; preds }
  in
  let declared = List.length state.faults = before in
  let sections = if declared then sections else [] in
  let rule vars n =
    if vars <> [] && Words.declares n.said then
      bad n.at
        "one \"for any ...:\" stands above a rule, with all its variables in \
         it: \"for any person p and date d:\".";
    let label, rest = labelled n in
    let name = label_name n.at label in
    place "rule" name n.at;
    [ rule_body name (reader signature vars n.at (tokens rest)) ]
  in
  let rules =
    each state sections "rules" (fun n ->
        if not (Words.declares n.said) then rule [] n
        else
          match tokens { n with below = [] } with
          | (_, Key "for any") :: left
            when find_outside n.at [ ':' ] n.said
                 = Some (String.length n.said - 1) ->
              let r = reader signature [] n.at left in
              let vars = declaration r in
              sign r ":";
              at_end r;
              if n.below = [] then bad n.at "no rule stands beneath this.";
              List.concat_map
                (fun n -> attempt state [] (fun () -> rule vars n))
                n.below
          | _ ->
              bad n.at
                "\"for any ...:\" stands on a line of its own, and the rules \
                 beneath it.")
  in
  let constraints =
    each state sections "must hold" (fun n ->
        let label, rest = labelled n in
        let name = label_name n.at label in
        place "constraint" name n.at;
        [
          {
            constraint_name = name;
            must_hold = whole_formula (reader signature [] n.at (tokens rest));
          };
        ])
  in
  ({ signature; rules; constraints }, !places, declared)

(** What one text says is known, by itself. *)
let known_here state (t : theory) sections : Interpretation.t * _ =
  let on n = reader t.signature [] n.at (tokens n) in
  let places = ref [] in
  let place at what = places := (what, at) :: !places in
  let things =
    each state sections "things" (fun n ->
        let r = on n in
        let s = a_sort_name r in
        sign r ":";
        place n.at ("the list of " ^ s);
        let xs = if r.left = [] then [] else separated r (term []) in
        at_end r;
        [ (s, xs) ])
  in
  let facts =
    each state sections "stated" (fun n ->
        let r = on n in
        let fact = conclusion r in
        place n.at ("the stated fact " ^ Show.fact fact.about);
        let source =
          match r.left with
          | (_, Word "from") :: (_, Text s) :: rest ->
              r.left <- rest;
              Some s
          | (at, Word "from") :: _ ->
              bad at "after \"from\" comes where it is from, in quotes."
          | (at, Key "if") :: _ ->
              bad at "what is known has no conditions; a rule is in the theory."
          | _ -> None
        in
        at_end r;
        [ Interpretation.{ fact; source } ])
  in
  let values =
    each state sections "values" (fun n ->
        let r = on n in
        match (atom [] r, n.at) with
        | (true, Equal (Apply (func, args), is)), at ->
            at_end r;
            place at ("the value of " ^ Show.term (Apply (func, args)));
            [ Interpretation.{ func; args; is } ]
        | _, at -> bad at "a value is given as in \"owner(b1) = ana\".")
  in
  let open_preds = listed state sections "open" name in
  let open_sorts = listed state sections "open sorts" a_sort_name in
  ({ things; facts; values; open_sorts; open_preds }, !places)

(** {2 A whole text} *)

(** The faults that the sort checker finds, each at the line it speaks of where
    that can be told. *)
let checked state line places faults =
  List.iter
    (fun (f : Check.fault) ->
      let at =
        List.find_opt
          (fun (what, _) -> String.starts_with ~prefix:what f.at)
          places
      in
      let line = match at with Some (_, at) -> at | None -> line in
      state.faults <- { line; says = Check.show f } :: state.faults)
    faults

(** What a text adds to; [None] where it adds to nothing, or to what is not
    there or has faults of its own. *)
let base_of state earlier of_theory = function
  | None -> None
  | Some (name, at) -> (
      match List.assoc_opt (of_theory, name) earlier with
      | Some k -> k
      | None ->
          let here, elsewhere =
            List.partition (fun ((t, _), _) -> t = of_theory) earlier
          in
          let names =
            List.sort_uniq compare (List.map (fun ((_, n), _) -> n) here)
          in
          let hint =
            match List.find_opt (fun ((_, n), _) -> n = name) elsewhere with
            | Some ((t, _), _) ->
                Printf.sprintf " What is called so is known for %s."
                  (Words.label t)
            | None -> did_you_mean name names
          in
          attempt state None (fun () ->
              bad at "nothing known for %s is called %s, above or given.%s"
                (Words.label of_theory) (Words.label name) hint))

(** The values that a text gives, of what has one already in what it adds to. *)
let given_again state places (base : Interpretation.t) (says : Interpretation.t)
    =
  List.iter
    (fun (v : Interpretation.function_value) ->
      let same (w : Interpretation.function_value) =
        w.func = v.func && w.args = v.args
      in
      match List.find_opt same base.values with
      | None -> ()
      | Some w ->
          let what = "the value of " ^ Show.term (Apply (v.func, v.args)) in
          attempt state () (fun () ->
              bad (List.assoc what places)
                "%s is %s already, in what this adds to, which can be added to \
                 and not changed."
                what (Show.term w.is)))
    says.values

let after prefix s =
  if String.starts_with ~prefix s then
    let n = String.length prefix in
    Some (String.trim (String.sub s n (String.length s - n)))
  else None

let is_part n =
  n.said = "theory" || n.said = "known for"
  || List.exists
       (fun prefix -> String.starts_with ~prefix n.said)
       [ "theory "; "known for "; "ask:"; "ask " ]

(** The parts of a text, in order, or everything found wrong with it.
    [theories]: those it may speak of and does not hold; [known]: what it may
    add to, each by its theory and what it is called. *)
let read ?(theories = []) ?(known = []) text =
  let state = { faults = [] } in
  let sections what headings nodes =
    let read n = attempt state [] (fun () -> [ section_of what headings n ]) in
    List.fold_left
      (fun got n ->
        match read n with
        | [ s ] when find s.title got <> None ->
            attempt state got (fun () ->
                bad n.at "%S stands twice: which of them is meant?" s.title)
        | s -> got @ s)
      [] nodes
  in
  let rec body acc = function
    | n :: rest when not (is_part n) -> body (n :: acc) rest
    | rest -> (List.rev acc, rest)
  in
  let nothing_beneath n =
    if n.below <> [] then
      attempt state () (fun () ->
          bad (List.hd n.below).at
            "nothing is set in beneath this: the headings begin at the margin.")
  in
  (* What was found faulty has [None]: what speaks of it says nothing more. *)
  let earlier = ref (List.map (fun (which, k) -> (which, Some k)) known) in
  let rec go theories (sg : theory option) acc = function
    | [] -> List.rev acc
    | n :: rest -> (
        match
          (after "theory" n.said, after "known for" n.said, after "ask" n.said)
        with
        | Some label, _, _ when is_part n ->
            let nodes, rest = body [] rest in
            nothing_beneath n;
            let before = List.length state.faults in
            let name = attempt state "" (fun () -> label_name n.at label) in
            if List.mem_assoc name theories then
              attempt state () (fun () ->
                  bad n.at "there is a theory %s already." (Words.label name));
            let theory, places, declared =
              theory state (sections "a theory" headings_of_theory nodes)
            in
            if List.length state.faults = before then
              checked state n.at places (Check.theory theory);
            go
              ((name, if declared then Some theory else None) :: theories)
              (if declared then Some theory else None)
              (Theory { name; theory } :: acc)
              rest
        | _, Some label, _ when is_part n -> (
            let nodes, rest = body [] rest in
            nothing_beneath n;
            let of_theory =
              attempt state "" (fun () -> label_name n.at label)
            in
            match List.assoc_opt of_theory theories with
            | None ->
                attempt state () (fun () ->
                    bad n.at "there is no theory %s above, or given.%s"
                      (Words.label of_theory)
                      (did_you_mean of_theory (List.map fst theories)));
                go theories None acc rest
            | Some None -> go theories None acc rest
            | Some (Some theory) ->
                let before = List.length state.faults in
                let sections =
                  sections "what is known" headings_of_known nodes
                in
                let called = named state sections "called" in
                let adds_to = named state sections "adds to" in
                let says, places = known_here state theory sections in
                let base = base_of state !earlier of_theory adds_to in
                Option.iter (fun b -> given_again state places b says) base;
                let known =
                  Interpretation.(add (Option.value ~default:nothing base) says)
                in
                if List.length state.faults = before then
                  if adds_to = None || base <> None then
                    checked state n.at places
                      (Check.interpretation theory.signature known);
                Option.iter
                  (fun (name, at) ->
                    if List.mem_assoc (of_theory, name) !earlier then
                      attempt state () (fun () ->
                          bad at "something known for %s is called %s already."
                            (Words.label of_theory) (Words.label name));
                    let sound =
                      List.length state.faults = before
                      && (adds_to = None || base <> None)
                    in
                    earlier :=
                      ((of_theory, name), if sound then Some known else None)
                      :: !earlier)
                  called;
                let called = Option.map fst called
                and adds_to = Option.map fst adds_to in
                go theories (Some theory)
                  (Known { of_theory; called; adds_to; says; known } :: acc)
                  rest)
        | _, _, Some _ when is_part n -> (
            match sg with
            | None ->
                (* Said already, where a theory above has a fault. *)
                if state.faults = [] then
                  attempt state () (fun () ->
                      bad n.at "there is nothing above to ask this of.");
                go theories sg acc rest
            | Some theory ->
                let asked =
                  attempt state None (fun () ->
                      match tokens n with
                      | (_, Word "ask") :: left ->
                          let r = reader theory.signature [] n.at left in
                          let find =
                            if peek r = Some (Key "for any") then (
                              skip r;
                              declaration r)
                            else []
                          in
                          sign r ":";
                          r.vars <- find;
                          Some { find; such_that = whole_formula r }
                      | _ -> bad n.at "\"ask\" is wanted here.")
                in
                (match asked with
                | Some q when state.faults = [] ->
                    checked state n.at [] (Check.query theory.signature q)
                | _ -> ());
                go theories sg
                  (match asked with Some q -> Ask q :: acc | None -> acc)
                  rest)
        | _ ->
            attempt state () (fun () ->
                bad n.at
                  "a text begins with \"theory NAME\", \"known for THEORY\" or \
                   \"ask: ...\".");
            let _, rest = body [] rest in
            go theories sg acc rest)
  in
  let parts =
    attempt state [] (fun () ->
        go
          (List.map (fun (name, t) -> (name, Some t)) theories)
          None []
          (nest (lines_of (attempt state None) text)))
  in
  match state.faults with
  | [] -> Ok parts
  | faults ->
      Error
        (List.sort_uniq
           (fun (a : fault) (b : fault) ->
             compare (a.line, a.says) (b.line, b.says))
           faults)
