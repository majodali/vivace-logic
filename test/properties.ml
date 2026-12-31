(** Properties that hold of every theory, tried on random ones (L16).

    [dune test] tries a few hundred cases, always the same ones. After a change
    to evaluation or search, try many more, from other seeds:

    {v dune exec test/properties.exe -- --seed 7 --count 5000 v}

    A case that fails is made smaller before it is shown, with its seed and
    number: [--seed 7 --only 123] tries it again. *)

open Vivace_logic
open Logic
open Generate
module O = Outcome

exception Fails of string

let fails fmt = Printf.ksprintf (fun s -> raise (Fails s)) fmt

(** {1 What a verdict says} *)

type said = True | False | Contradiction | Unknown

let said = function
  | O.True _ -> True
  | False _ -> False
  | Contradiction _ -> Contradiction
  | Unknown _ -> Unknown

let settled v = match said v with True | False -> true | _ -> false

(** Whether two verdicts can both be right. *)
let agree a b = said a = said b || said a = Unknown || said b = Unknown

(** Whether two of true and false are opposite. *)
let opposite a b = settled a && settled b && said a <> said b

let rests_on = function O.True a | False a -> a.rests_on | _ -> []

(** Whether something in a verdict says "not derivable" and no more. *)
let unexplained v =
  let rec derivation (d : O.derivation) =
    match d.because with
    | Not_derivable -> true
    | Stated _ | Computed -> false
    | By_rule { conditions = ds; _ } | From_parts ds ->
        List.exists derivation ds
    | Instance (_, d) -> derivation d
    | Every_instance xs -> List.exists (fun (_, d) -> derivation d) xs
    | Ruled_out a -> absence a
  and absence (a : O.absence) =
    List.exists (fun (_, f) -> failure f) (Option.value ~default:[] a.ways)
  and failure = function
    | O.Already -> false
    | Fails (_, d) -> derivation d
    | Matching (_, a, fs) -> absence a || List.exists failure fs
    | Each_of (_, xs) -> List.exists (fun (_, f) -> failure f) xs
  in
  match v with
  | O.True a | False a -> derivation a.derivation
  | Contradiction (a, b) -> derivation a.derivation || derivation b.derivation
  | Unknown _ -> false

(** {1 Asking} *)

let ok = function
  | Ok x -> x
  | Error faults -> fails "%s" (String.concat "; " (List.map Check.show faults))

let evaluate m f = ok (Model.evaluate m f)
let within steps = { Strategy.no_limits with steps = Some steps }
let in_rounds = { Strategy.default with limits = within 5_000 }
let tables_first = { in_rounds with order = Depth_first }
let search ?(strategy = in_rounds) m f = ok (Search.verdict ~strategy m f)

let differ f (one, a) (other, b) =
  fails "%s\n%s: %s\n%s: %s" (Show.formula f) one (Show.verdict a) other
    (Show.verdict b)

(** {1 The properties}

    Each is given a case and its model, and gives how many times it was put to
    the test: one that hardly ever is says little. *)

type property = { name : string; holds_of : case -> Model.t -> int }

let count test case = List.length (List.filter test case.asks)

let search_agrees case m =
  count
    (fun f ->
      let e = evaluate m f and s = search m f in
      if not (agree e s) then differ f ("evaluation", e) ("search", s);
      said e <> Unknown && said s <> Unknown)
    case

let strategies_agree case m =
  count
    (fun f ->
      let a = search m f and b = search ~strategy:tables_first m f in
      if not (agree a b) then differ f ("in rounds", a) ("tables first", b);
      said a <> Unknown && said b <> Unknown)
    case

(** The checker takes a step on trust only where nothing explains it, or where a
    "for every" goes through things that are not listed. *)
let confirmed case m =
  let listed =
    List.for_all
      (fun p ->
        List.for_all (function Named _ -> true | Value _ -> false) p.over)
      case.signature.preds
  in
  let check f who v =
    match Confirm.verdict m.Model.theory m.Model.known v with
    | Error e ->
        fails "%s\n%s: %s\nthe checker refuses it, at %s: %s" (Show.formula f)
          who (Show.verdict v) (Show.formula e.at) e.says
    | Ok (_ :: _) when listed && not (unexplained v) ->
        fails "%s\n%s: %s\nit is explained, and yet taken on trust"
          (Show.formula f) who (Show.verdict v)
    | Ok _ -> ()
  in
  count
    (fun f ->
      let e = evaluate m f in
      check f "evaluation" e;
      check f "search" (search m f);
      said e <> Unknown)
    case

(** How many quantifiers stand one in another, at most. *)
let rec nested = function
  | Atom _ -> 0
  | Not g -> nested g
  | And gs | Or gs -> List.fold_left (fun n g -> max n (nested g)) 0 gs
  | Implies (a, b) | Iff (a, b) -> max (nested a) (nested b)
  | Forall (_, g) | Exists (_, g) -> 1 + nested g

(** What a transformation may do to a verdict. *)
type keeping =
  | Every_verdict
  | True_and_false
      (** a contradiction may become unknown, or the other way round: with parts
          moved, another one stands in the way *)
  | Never_opposite
      (** anything may become unknown, as when a quantifier over dates is taken
          away from what limits it *)

let keeps_meaning keeping (t : (formula, formula) Transform.t) case m =
  count
    (fun f ->
      let f' = t.apply f in
      (* Each quantifier in another multiplies the work, and prenex form puts
         them all in one another: more than four can take minutes. *)
      nested f' <= 4
      &&
      let v = evaluate m f and v' = evaluate m f' in
      let kept =
        match keeping with
        | Every_verdict -> said v = said v'
        | True_and_false -> said v = said v' || not (settled v || settled v')
        | Never_opposite -> not (opposite v v')
      in
      if not kept then differ f ("as it is", v) (Show.formula f', v');
      f <> f' && said v <> Unknown)
    case

(** What is settled while a predicate is open stays so, however it turns out. *)
let open_is_not_guessed case m =
  if case.opens = [] then 0
  else
    (* What is already shown false cannot turn out true, and what contradicts
       itself is no way for it to turn out. *)
    let possible fact = said (evaluate m (Atom (Holds fact))) <> False in
    let more = List.filter possible case.filling in
    match Model.build (theory case) (known ~opens:false ~more case) with
    | Error _ -> 0
    | Ok m' when Model.contradictions m' <> [] && Model.contradictions m = [] ->
        0
    | Ok m' ->
        count
          (fun f ->
            let v = evaluate m f in
            let v' = evaluate m' f in
            if opposite v v' then differ f ("open", v) ("filled in", v');
            settled v)
          case

(** Facts of a predicate that an answer does not rest on do not change it. *)
let rests_on_all_it_needs case m =
  match case.more with
  | [] -> 0
  | { pred; _ } :: _ -> (
      match Model.build (theory case) (known ~more:case.more case) with
      | Error _ -> 0
      | Ok m' ->
          let same f who ask =
            let v = ask m f in
            if (not (settled v)) || List.mem (O.Complete_pred pred) (rests_on v)
            then false
            else
              let v' = ask m' f in
              if opposite v v' then
                differ f (who, v) ("with the facts added", v');
              true
          in
          count
            (fun f ->
              let e = same f "evaluation" evaluate in
              let s = same f "search" (fun m f -> search m f) in
              e || s)
            case)

(** The case with every predicate marked as only worked out that could be: some
    rule shows it, and it is neither stated nor open (L22). *)
let marked case =
  let could_be p =
    List.exists
      (fun (r : rule) -> r.conclude.positive && r.conclude.about.pred = p)
      case.rules
    && (not (List.exists (fun (f : fact) -> f.pred = p) case.facts))
    && not (List.mem p case.opens)
  in
  let preds =
    List.map
      (fun p -> { p with worked_out = could_be p.pname })
      case.signature.preds
  in
  { case with signature = { case.signature with preds } }

(** Marking what is only worked out changes no answer, and takes from what it
    rests on that every true fact of the kind is known, and nothing else. *)
let marking_changes_nothing case m =
  let case' = marked case in
  let is_marked p =
    List.exists (fun q -> q.pname = p && q.worked_out) case'.signature.preds
  in
  if case' = case then 0
  else
    let m' = ok (Model.build (theory case') (known case')) in
    let without (a : O.answer) =
      let assumed = function
        | O.Complete_pred p -> not (is_marked p)
        | Complete_sort _ -> true
      in
      { a with rests_on = List.filter assumed a.rests_on }
    in
    let same f who ask =
      let v = ask m f and v' = ask m' f in
      let v =
        match v with
        | O.True a -> O.True (without a)
        | False a -> False (without a)
        | Contradiction (a, b) -> Contradiction (without a, without b)
        | Unknown _ -> v
      in
      if said v <> said v' || rests_on v <> rests_on v' then
        differ f (who, v) ("with what is worked out marked", v');
      settled v
    in
    count
      (fun f ->
        let e = same f "evaluation" evaluate in
        let s = same f "search" (fun m f -> search m f) in
        e || s)
      case

(** What is known part by part comes to the same as all at once (L23), though
    things and facts are then in another order. *)
let parts_come_to_the_same case m =
  let whole = known case in
  let base, more = in_two (fun i -> i mod 2 = 1) whole in
  let all = Interpretation.add base more in
  let sorted (k : Interpretation.t) =
    ( List.map (fun (s, xs) -> (s, List.sort compare xs)) k.things,
      List.sort compare k.facts,
      List.sort compare k.open_preds )
  in
  if sorted all <> sorted whole then fails "what is known is not the same";
  if all = whole then 0
  else
    let m' = ok (Model.build (theory case) all) in
    count
      (fun f ->
        let compare who ask same =
          let v = ask m f and v' = ask m' f in
          if not (same v v') then differ f (who, v) ("part by part", v')
        in
        compare "evaluation" evaluate (fun v v' -> said v = said v');
        (* In another order, search may come to its limit in one and not in the
           other. *)
        compare "search" (fun m f -> search m f) agree;
        said (evaluate m f) <> Unknown)
      case

(** Every instance of the rules over what is listed. *)
let instances case =
  List.concat_map
    (fun (r : rule) ->
      let rec go s = function
        | [] -> [ s ]
        | (v : var) :: rest ->
            let things =
              match v.sort with
              | Named n -> List.assoc n case.things
              | Value _ -> []
            in
            List.concat_map (fun x -> go ((v, x) :: s) rest) things
      in
      List.mapi
        (fun i s ->
          let fact (f : fact) =
            { f with args = List.map (substitute_term s) f.args }
          in
          {
            rule_name = Printf.sprintf "%s, %d" r.rule_name i;
            conclude = { r.conclude with about = fact r.conclude.about };
            given =
              List.map
                (fun (k : condition) -> { k with test = substitute s k.test })
                r.given;
          })
        (go [] (rule_vars r)))
    case.rules

(** The ways a formula over listed things can be true, each as conditions that
    are all atoms; [None] if there are very many. *)
let ways things f =
  let most = 300 in
  let rec go wanted f =
    match f with
    | Atom _ -> Some [ [ { wanted; test = f } ] ]
    | Not g -> go (not wanted) g
    | And gs -> if wanted then all wanted gs else any wanted gs
    | Or gs -> if wanted then any wanted gs else all wanted gs
    | Implies (a, b) -> go wanted (Or [ Not a; b ])
    | Iff (a, b) ->
        (* Not by way of "or" when it is denied: that would add a way in which
           one side is both true and false, whatever the other is. *)
        let b, not_b = if wanted then (b, Not b) else (Not b, b) in
        go true (Or [ And [ a; b ]; And [ Not a; not_b ] ])
    | Forall (b, g) -> go wanted (And (each b g))
    | Exists (b, g) -> go wanted (Or (each b g))
  and each b g =
    match b.ranges_over with
    | Named s -> List.map (fun x -> instantiate x g) (List.assoc s things)
    | Value _ -> invalid_arg "ways: not listed"
  and any wanted gs =
    let parts = List.map (go wanted) gs in
    if List.mem None parts then None
    else
      let all = List.concat (List.filter_map Fun.id parts) in
      if List.length all > most then None else Some all
  and all wanted gs =
    List.fold_left
      (fun acc g ->
        match (acc, go wanted g) with
        | Some xs, Some ys when List.length xs * List.length ys <= most ->
            Some (List.concat_map (fun x -> List.map (fun y -> x @ y) ys) xs)
        | _ -> None)
      (Some [ [] ]) gs
  in
  go true f

(** Rules with "for every" and "for some" unfolded into rules without: one for
    each way the conditions can be true (L21). *)
let unfolded case =
  let rules =
    List.map
      (fun (r : rule) ->
        Option.map
          (List.mapi (fun i given ->
               {
                 r with
                 rule_name = Printf.sprintf "%s, way %d" r.rule_name i;
                 given = List.sort_uniq compare given;
               }))
          (ways case.things (And (List.map wants r.given))))
      case.rules
  in
  if List.mem None rules then None
  else Some (List.concat (List.filter_map Fun.id rules))

let as_if_unfolded case m =
  match unfolded case with
  | None -> 0
  | Some rules -> (
      match Model.build (theory { case with rules }) (known case) with
      | Error _ -> 0
      | Ok m' ->
          count
            (fun f ->
              let v = evaluate m f and v' = evaluate m' f in
              if not (said v = said v' || not (settled v || settled v')) then
                differ f ("as it is", v) ("unfolded", v');
              said v <> Unknown)
            case)

(** What is true or false in spite of a contradiction stays so whichever way the
    contradiction is settled (L15). *)
let contradictions_contained case m =
  let disputed =
    List.filter_map
      (fun ((yes : O.answer), _) ->
        match yes.derivation.claim with Atom (Holds f) -> Some f | _ -> None)
      (Model.contradictions m)
  in
  if disputed = [] then 0
  else
    let settle_as =
      List.mapi
        (fun i f -> (f, List.nth case.choices (i mod List.length case.choices)))
        disputed
    in
    let chosen f = List.assoc_opt f settle_as in
    let rules =
      List.filter
        (fun (r : rule) ->
          match chosen r.conclude.about with
          | Some way -> r.conclude.positive = way
          | None -> true)
        (instances case)
    in
    let facts = List.filter (fun f -> chosen f <> Some false) case.facts in
    let case' = { case with rules; facts } in
    let known = known case' in
    let settled_facts =
      List.map
        (fun ((f : fact), positive) -> Cases.stated ~positive f.pred f.args)
        settle_as
    in
    match
      Model.build (theory case')
        { known with facts = known.facts @ settled_facts }
    with
    | Error _ -> 0
    | Ok m' when Model.contradictions m' <> [] -> 0
    | Ok m' ->
        count
          (fun f ->
            let v = evaluate m f in
            if settled v then (
              let v' = evaluate m' f in
              if said v <> said v' then
                differ f ("with the contradiction", v) ("with it settled", v');
              true)
            else false)
          case

(** "For every" over dates gives what going through enough of them does: those
    mentioned, and some before, between and after. *)
let dates_as_gone_through case m =
  let sample =
    List.concat_map
      (fun year ->
        List.map
          (fun (month, day) -> Cases.date year month day)
          [ (3, 1); (1, 1); (6, 1); (9, 1) ])
      [ 2020; 2024; 2026; 2027; 2028; 2029; 2031 ]
  in
  (* Where dates are counted from others, those at so many days from one that
     could matter could too, and so could their neighbours. *)
  let counted =
    let rec counts acc = function
      | Days (n, t) -> counts (abs n :: acc) t
      | _ -> acc
    in
    let in_formula acc f = List.fold_left counts acc (terms_of f) in
    let in_rule acc (r : rule) =
      List.fold_left in_formula acc
        (Atom (Holds r.conclude.about) :: List.map wants r.given)
    in
    List.sort_uniq compare
      (List.fold_left in_rule
         (List.fold_left in_formula [] case.asks)
         case.rules)
  in
  let sample =
    match counted with
    | [] -> sample
    | n :: _ ->
        assert (List.for_all (fun m -> m = n || m = 0 || n = 0) counted);
        let n = List.fold_left max 0 counted in
        List.concat_map
          (fun d ->
            List.concat_map
              (fun k ->
                List.map
                  (fun near -> Logic.days ((k * n) + near) d)
                  [ -1; 0; 1 ])
              [ -4; -3; -2; -1; 0; 1; 2; 3; 4 ])
          Generate.days
        @ [ Cases.date 1900 1 1; Cases.date 2100 1 1 ]
        |> List.sort_uniq compare
  in
  let told = Hashtbl.create 64 in
  let rec holds = function
    | Atom (Holds { pred = "clear"; args = [ who ] }) ->
        List.exists
          (fun (r : rule) ->
            match r.conclude.about with
            | { pred = "clear"; args = [ Var t ] } ->
                List.for_all
                  (fun k -> holds (substitute [ (t, who) ] (wants k)))
                  r.given
            | _ -> false)
          case.rules
    | Atom _ as f -> (
        match Hashtbl.find_opt told f with
        | Some so -> so
        | None ->
            let so = said (evaluate m f) = True in
            Hashtbl.replace told f so;
            so)
    | Not g -> not (holds g)
    | And gs -> List.for_all holds gs
    | Or gs -> List.exists holds gs
    | Implies (a, b) -> (not (holds a)) || holds b
    | Iff (a, b) -> holds a = holds b
    | Forall (_, g) -> List.for_all (fun x -> holds (instantiate x g)) sample
    | Exists (_, g) -> List.exists (fun x -> holds (instantiate x g)) sample
  in
  let nested_in_rules =
    List.fold_left
      (fun n (r : rule) ->
        List.fold_left
          (fun n (k : condition) -> max n (nested k.test))
          n r.given)
      0 case.rules
  in
  if
    case.opens <> [] || nested_in_rules > 2
    || List.exists (fun (r : rule) -> not r.conclude.positive) case.rules
  then 0
  else
    count
      (fun f ->
        let v = evaluate m f in
        if settled v && nested f <= 2 then (
          if holds f <> (said v = True) then
            fails "%s\nevaluation: %s\ngone through: %b" (Show.formula f)
              (Show.verdict v) (holds f);
          true)
        else false)
      case

let keeps keeping (t : (formula, formula) Transform.t) =
  { name = t.name ^ " keeps meaning"; holds_of = keeps_meaning keeping t }

let prenex = Transform.(negation_normal_form >> prenex_form)

let everywhere nnf =
  [
    { name = "search and evaluation agree"; holds_of = search_agrees };
    { name = "strategies agree"; holds_of = strategies_agree };
    { name = "the checker confirms"; holds_of = confirmed };
    keeps Every_verdict Transform.simplification;
    keeps nnf Transform.negation_normal_form;
  ]

let of_people =
  everywhere Every_verdict
  @ [
      keeps True_and_false prenex;
      { name = "what is open is not guessed"; holds_of = open_is_not_guessed };
      {
        name = "an answer rests on all it needs";
        holds_of = rests_on_all_it_needs;
      };
      {
        name = "marking what is worked out changes nothing";
        holds_of = marking_changes_nothing;
      };
      {
        name = "what is known part by part comes to the same";
        holds_of = parts_come_to_the_same;
      };
      {
        name = "contradictions are contained";
        holds_of = contradictions_contained;
      };
    ]

let of_dates =
  (* Another form may limit a date that nothing limited before, and so come upon
     a contradiction. *)
  everywhere True_and_false
  @ [
      keeps Never_opposite prenex;
      { name = "dates as if gone through"; holds_of = dates_as_gone_through };
    ]

let of_quantified =
  { name = "as if unfolded into rules without"; holds_of = as_if_unfolded }
  :: of_people

(** {1 Unification}

    Two terms made from one by putting variables in place of parts can be made
    the same again; and what unification gives does make them the same. *)

let unification_of_people r =
  let rec people_list n =
    if n = 0 then Cases.c "nil"
    else
      Apply
        ( "cons",
          [ pick r [ Cases.c "ana"; Cases.c "ben" ]; people_list (n - 1) ] )
  in
  let rec with_holes vars t =
    if one_in r 4 then (
      let sort =
        match t with
        | Apply (("nil" | "cons"), _) -> Cases.people
        | _ -> Cases.person
      in
      match List.find_opt (fun (_, t') -> t' = t) !vars with
      | Some (v, _) when one_in r 2 -> Var v
      | _ ->
          let v = fresh (Printf.sprintf "v%d" (List.length !vars)) sort in
          vars := (v, t) :: !vars;
          Var v)
    else
      match t with
      | Apply (f, ts) -> Apply (f, List.map (with_holes vars) ts)
      | t -> t
  in
  let sg = Cases.lists.signature in
  let unify = Unify.unify sg Unify.empty in
  let t = people_list (below r 5) in
  let vars = ref [] in
  let a = with_holes vars t in
  let b = with_holes vars t in
  let shown = Printf.sprintf "%s with %s" (Show.term a) (Show.term b) in
  let same a b s =
    if Unify.apply s a <> Unify.apply s b then
      fails "%s\nare not made the same: %s and %s" shown
        (Show.term (Unify.apply s a))
        (Show.term (Unify.apply s b))
  in
  (match (unify a b, unify b a) with
  | Ok s, Ok s' ->
      same a b s;
      same a b s'
  | _ -> fails "%s\nboth can be %s, and are not unified" shown (Show.term t));
  (* Two that may have nothing in common: only what is given is checked. *)
  let other = with_holes vars (people_list (below r 5)) in
  match (unify a other, unify other a) with
  | Ok s, Ok _ -> same a other s
  | Error _, Error _ -> ()
  | _ -> fails "%s with %s: one way round only" (Show.term a) (Show.term other)

(** The same of dates counted from others (L24): two rows of dates that name the
    same ones, where each variable is some date, can be unified; and what that
    gives leaves each variable free to be that date. *)
let unification_of_dates r =
  let sg = Cases.lists.signature in
  let dates =
    List.init 4 (fun _ -> Logic.days (below r 60 - 30) (pick r Generate.days))
  in
  let vars =
    List.init 4 (fun i ->
        (fresh (Printf.sprintf "d%d" i) (Value Date), pick r dates))
  in
  let is_so = substitute_term vars in
  let between a b =
    match (a, b) with
    | Literal (Date_value a), Literal (Date_value b) ->
        day_number b.year b.month b.day - day_number a.year a.month a.day
    | _ -> assert false
  in
  (* [day] as so many days from a variable, or from a date. *)
  let named day =
    let v, is = pick r vars in
    match below r 4 with
    | 0 -> day
    | 1 ->
        let n = below r 9 - 4 in
        Days (n, Days (between is day - n, Var v))
    | _ -> Days (between is day, Var v)
  in
  let row = several r 5 (fun r -> pick r dates) in
  let a = List.map named row and b = List.map named row in
  let rows a b =
    let shown ts = String.concat "; " (List.map Show.term ts) in
    Printf.sprintf "%s\nwith %s" (shown a) (shown b)
  in
  let unify = Unify.unify_all sg Unify.empty in
  let same a b s =
    let given = List.map (Unify.apply s) in
    if given a <> given b then
      fails "%s\nare not made the same: %s" (rows a b)
        (rows (given a) (given b))
  in
  (match (unify a b, unify b a) with
  | Ok s, Ok s' ->
      same a b s;
      same a b s';
      List.iter
        (fun (v, is) ->
          if counted (is_so (Unify.apply s (Var v))) <> is then
            fails "%s\nleaves no room for %s to be %s" (rows a b) v.name
              (Show.term is))
        vars
  | _ -> fails "%s\nname the same dates, and are not unified" (rows a b));
  let other = List.map (fun _ -> named (pick r dates)) row in
  match (unify a other, unify other a) with
  | Ok s, Ok _ -> same a other s
  | Error _, Error _ -> ()
  | _ -> fails "%s: one way round only" (rows a other)

let unification r =
  unification_of_people r;
  unification_of_dates r

(** {1 The notation}

    What is written and read back is the same (R3), whatever things are called;
    and a text with something wrong in it is refused or read, never more. *)

(** Names that could be taken for something else. *)
let awkward =
  [
    "may confirm";
    "search and rescue";
    "not";
    "if";
    "for every";
    "waiting for";
    "every";
    "true";
    "date";
    "whole number";
    "person first";
    "2nd";
    "-5";
    "2027-04-20";
    "a";
    "a'";
    "Ana's";
    "x = y";
    "a:b";
    "say \"so\"";
    "back`quote";
    "back\\slash";
    " spaced  out ";
    "caf\xc3\xa9";
    "two\nlines";
    "#1";
    "p(x)";
    "from";
    "ask";
    "theory";
    "for any x";
    "or else";
    "then";
    "false alarm";
    "_";
    "";
  ]

(** The case with everything in it called something else: things of one kind by
    names that differ, variables by any. *)
let renamed r case =
  let names used =
    let table = Hashtbl.create 8 in
    fun n ->
      match Hashtbl.find_opt table n with
      | Some n' -> n'
      | None ->
          let n' = if one_in r 3 then n else pick r awkward in
          (* The sort checker has nothing to say of an empty name. *)
          let n' = if n' = "" then "x" else n' in
          let rec unused n' =
            if List.mem n' !used then unused (n' ^ pick r [ "'"; " b"; "2" ])
            else n'
          in
          let n' = unused n' in
          used := n' :: !used;
          Hashtbl.replace table n n';
          n'
  in
  let a_sort = names (ref []) in
  let func = names (ref []) in
  let a_pred = names (ref []) in
  let a_rule = names (ref []) in
  let sort = function Named s -> Named (a_sort s) | s -> s in
  let called = Hashtbl.create 8 in
  let var (v : var) =
    let name =
      match Hashtbl.find_opt called v.id with
      | Some n -> n
      | None ->
          let n =
            if one_in r 3 then func (pick r case.signature.funcs).fname
            else pick r ("x" :: "x" :: awkward)
          in
          Hashtbl.replace called v.id n;
          n
    in
    { v with name; sort = sort v.sort }
  in
  let rec term = function
    | Var v -> Var (var v)
    | Bound i -> Bound i
    | Apply (f, ts) -> Apply (func f, List.map term ts)
    | Literal v -> Literal v
    | Days (n, t) -> Days (n, term t)
  in
  let fact (f : fact) = { pred = a_pred f.pred; args = List.map term f.args } in
  let atom = function
    | Holds f -> Holds (fact f)
    | Equal (a, b) ->
        let a = term a in
        Equal (a, term b)
    | Less (a, b) ->
        let a = term a in
        Less (a, term b)
    | At_most (a, b) ->
        let a = term a in
        At_most (a, term b)
  in
  let binder (b : binder) =
    { hint = pick r (b.hint :: awkward); ranges_over = sort b.ranges_over }
  in
  let rec formula = function
    | Atom a -> Atom (atom a)
    | Not f -> Not (formula f)
    | And fs -> And (List.map formula fs)
    | Or fs -> Or (List.map formula fs)
    | Implies (a, b) ->
        let a = formula a in
        Implies (a, formula b)
    | Iff (a, b) ->
        let a = formula a in
        Iff (a, formula b)
    | Forall (b, f) ->
        let b = binder b in
        Forall (b, formula f)
    | Exists (b, f) ->
        let b = binder b in
        Exists (b, formula f)
  in
  {
    case with
    signature =
      {
        sorts = List.map a_sort case.signature.sorts;
        funcs =
          List.map
            (fun f ->
              {
                f with
                fname = func f.fname;
                takes = List.map sort f.takes;
                gives = sort f.gives;
              })
            case.signature.funcs;
        preds =
          List.map
            (fun p ->
              { p with pname = a_pred p.pname; over = List.map sort p.over })
            case.signature.preds;
      };
    things = List.map (fun (s, xs) -> (a_sort s, List.map term xs)) case.things;
    rules =
      List.map
        (fun (x : rule) ->
          {
            rule_name = a_rule x.rule_name;
            conclude = { x.conclude with about = fact x.conclude.about };
            given =
              List.map
                (fun (k : condition) -> { k with test = formula k.test })
                x.given;
          })
        case.rules;
    facts = List.map fact case.facts;
    values =
      List.map
        (fun (v : Interpretation.function_value) ->
          {
            Interpretation.func = func v.func;
            args = List.map term v.args;
            is = term v.is;
          })
        case.values;
    opens = List.map a_pred case.opens;
    asks = List.map formula case.asks;
  }

(** What is known, in one text, or in several that add to one another. *)
let known_in_parts r of_theory known =
  let rec go names adds_to known =
    match names with
    | called :: names when one_in r 2 ->
        let here, more = in_two (fun _ -> one_in r 3) known in
        let base = Option.fold ~none:Interpretation.nothing ~some:snd adds_to in
        Notation.known_for ~called ?adds_to of_theory here
        :: go names (Some (called, Interpretation.add base here)) more
    | _ -> [ Notation.known_for ?adds_to of_theory known ]
  in
  go [ "Monday"; "a: b"; "for any" ] None known

let parts_of ~known_as case =
  let constraints =
    List.filteri (fun i _ -> i < 4) (List.rev case.asks)
    |> List.mapi (fun i f ->
        {
          constraint_name = List.nth [ "one"; "two words"; "3"; "a:b" ] i;
          must_hold = f;
        })
  in
  let known = known case in
  let known =
    {
      known with
      facts =
        List.mapi
          (fun i (s : Interpretation.stated) ->
            {
              s with
              source =
                (if i mod 3 = 0 then Some (List.nth awkward (i mod 30))
                 else None);
            })
          known.facts;
    }
  in
  (* What a rule's conditions ask, with its variables to be found. *)
  let queries =
    List.map
      (fun (r : rule) ->
        let f = And (List.map wants r.given) in
        Notation.Ask { find = free_vars f; such_that = f })
      case.rules
  in
  Notation.Theory
    { name = "for any: 1"; theory = { (theory case) with constraints } }
  :: (known_as "for any: 1" known
     @ List.map (fun f -> Notation.Ask { find = []; such_that = f }) case.asks
     @ queries)

let read_back parts text =
  match Notation.read text with
  | Error fs ->
      fails "%s\nis refused:\n%s" text
        (String.concat "\n" (List.map Notation.show_fault fs))
  | Ok back ->
      if not (List.equal Notation.same parts back) then
        fails "%s\nis read back as another:\n%s" text (Notation.write back)

(** The text with something in it lost, doubled, or put elsewhere. *)
let mangled r text =
  let n = String.length text in
  let i = below r n in
  let k = min (n - i) (1 + below r 6) in
  let piece = String.sub text i k in
  let before = String.sub text 0 i in
  let after = String.sub text (i + k) (n - i - k) in
  match below r 4 with
  | 0 -> before ^ after
  | 1 -> before ^ piece ^ piece ^ after
  | 2 ->
      before
      ^ pick r [ "("; ")"; ":"; "\n"; "`"; "\""; " not "; "-"; "," ]
      ^ after
  | _ ->
      let rest = before ^ after in
      let j = below r (String.length rest) in
      String.sub rest 0 j ^ piece ^ String.sub rest j (String.length rest - j)

(** How many mangled texts were still read. *)
let notation r =
  let quantified = one_in r 2 in
  let case =
    if one_in r 3 then about_dates ~quantified r else about_people ~quantified r
  in
  let case = if one_in r 4 then case else renamed r case in
  let case = if one_in r 2 then case else marked case in
  let parts = parts_of ~known_as:(known_in_parts r) case in
  match
    Check.theory
      (match parts with Theory t :: _ -> t.theory | _ -> assert false)
  with
  | _ :: _ as fs -> fails "%s" (String.concat "; " (List.map Check.show fs))
  | [] ->
      let text = Notation.write parts in
      read_back parts text;
      let still = ref 0 in
      for _ = 1 to 10 do
        let text = mangled r text in
        match Notation.read text with
        | exception e -> fails "%s\nraises %s" text (Printexc.to_string e)
        | Error [] -> fails "%s\nis refused with no reason" text
        | Error _ -> ()
        | Ok parts ->
            incr still;
            read_back parts (Notation.write parts)
      done;
      !still

(** {1 Trying them} *)

(** How a property fails of a case, if it does. An exception is a failure too.
*)
let failure p case =
  match Model.build (theory case) (known case) with
  | Error _ -> Ok 0
  | Ok m -> (
      match p.holds_of case m with
      | n -> Ok n
      | exception Fails says -> Error says
      | exception (Out_of_memory as e) -> raise e
      | exception e -> Error ("it raises " ^ Printexc.to_string e))

let () =
  let seed = ref 1 and total = ref 150 and only = ref None in
  Arg.parse
    [
      ("--seed", Arg.Set_int seed, "N  which cases to try (1)");
      ("--count", Arg.Set_int total, "N  how many of each kind (150)");
      ( "--only",
        Arg.Int (fun n -> only := Some n),
        "N  only the case of this number" );
    ]
    (fun a -> raise (Arg.Bad ("unexpected: " ^ a)))
    "properties [--seed N] [--count N] [--only N]";
  let numbers =
    match !only with Some n -> [ n ] | None -> List.init !total Fun.id
  in
  let failed = ref false in
  let report p number says =
    failed := true;
    Printf.printf "\nNOT SO: %s\n(--seed %d --only %d)\n%s\n%!" p !seed number
      says
  in
  let chance kind n = Random.State.make [| !seed; kind; n |] in
  let try_kind kind title make properties =
    let tried = List.map (fun p -> (p.name, ref 0)) properties in
    let broken = Hashtbl.create 4 in
    let refused = ref 0 in
    List.iter
      (fun n ->
        let case = make (chance kind n) in
        if Result.is_error (Model.build (theory case) (known case)) then
          incr refused
        else
          List.iter
            (fun p ->
              if not (Hashtbl.mem broken p.name) then
                match failure p case with
                | Ok k ->
                    let so_far = List.assoc p.name tried in
                    so_far := !so_far + k
                | Error _ ->
                    (* One of each is enough to go on. *)
                    Hashtbl.replace broken p.name ();
                    let fails case = Result.is_error (failure p case) in
                    let case = shrink fails case in
                    report p.name n
                      (show case ^ "\n"
                      ^ Result.fold ~ok:string_of_int ~error:Fun.id
                          (failure p case)))
            properties)
      numbers;
    Printf.printf "\n%s: %d cases, %d of them refused as theories\n" title
      (List.length numbers) !refused;
    List.iter
      (fun (name, n) ->
        if not (Hashtbl.mem broken name) then
          Printf.printf "  %s: held %d times\n" name !n)
      tried
  in
  try_kind 0 "rules over people" about_people of_people;
  try_kind 1 "formulas over dates" about_dates of_dates;
  try_kind 4 "rules that go through people"
    (about_people ~quantified:true)
    of_quantified;
  try_kind 5 "rules that go through dates"
    (about_dates ~quantified:true)
    of_dates;
  (match
     List.iter
       (fun n ->
         try unification (chance 2 n)
         with Fails says -> report "unification" n says)
       numbers
   with
  | () -> Printf.printf "\nunification: %d pairs\n" (List.length numbers));
  let still = ref 0 in
  List.iter
    (fun n ->
      try still := !still + notation (chance 3 n) with
      | Fails says -> report "the notation" n says
      | e -> report "the notation" n (Printexc.to_string e))
    numbers;
  Printf.printf
    "\nnotation: %d texts read back; of %d mangled ones, %d still read\n"
    (List.length numbers)
    (10 * List.length numbers)
    !still;
  if !failed then exit 1
