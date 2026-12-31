(** Random cases for the properties (L16), and making a failing one smaller.

    A case is everything a property needs, so that the same case always gives
    the same result, and one with a part taken out is a case too. *)

open Vivace_logic
open Logic
open Cases

type case = {
  signature : signature;
  things : (string * term list) list;
  rules : rule list;
  facts : fact list;
  values : Interpretation.function_value list;
  opens : string list;  (** the open predicates *)
  asks : formula list;  (** closed *)
  more : fact list;  (** of one predicate, for a property that adds facts *)
  filling : fact list;  (** for one that closes the open predicates *)
  choices : bool list;  (** for one that settles contradictions *)
}

let theory case =
  { signature = case.signature; rules = case.rules; constraints = [] }

let known ?(opens = true) ?(more = []) case =
  knowing ~things:case.things ~values:case.values
    ~open_preds:(if opens then case.opens else [])
    (List.sort_uniq compare (case.facts @ more)
    |> List.map (fun (f : fact) -> stated f.pred f.args))

(** What is known in two parts, the second to be added to the first (L23):
    [later] says, by their place, what the first is to go without. A fact waits
    for the things it speaks of. *)
let in_two later (k : Interpretation.t) =
  let split xs =
    let xs = List.mapi (fun i x -> (later i, x)) xs in
    let part which =
      List.filter_map (fun (l, x) -> if l = which then Some x else None) xs
    in
    (part false, part true)
  in
  let things = List.map (fun (s, xs) -> (s, split xs)) k.things in
  let new_things = List.concat_map (fun (_, (_, xs)) -> xs) things in
  let facts, new_facts = split k.facts in
  let facts, waiting =
    List.partition
      (fun (s : Interpretation.stated) ->
        not (List.exists (fun t -> List.mem t new_things) s.fact.about.args))
      facts
  in
  let open_preds, new_open_preds = split k.open_preds in
  let some = List.filter (fun (_, xs) -> xs <> []) in
  ( {
      k with
      things = List.map (fun (s, (xs, _)) -> (s, xs)) things;
      facts;
      open_preds;
    },
    {
      Interpretation.nothing with
      things = some (List.map (fun (s, (_, xs)) -> (s, xs)) things);
      facts = waiting @ new_facts;
      open_preds = new_open_preds;
    } )

(** {1 Chance} *)

type chance = Random.State.t
(** A source of chance, so that a case is given again by its seed and number. *)

let below (r : chance) n = Random.State.int r n
let one_in r n = below r n = 0
let pick r xs = List.nth xs (below r (List.length xs))
let several r n make = List.init n (fun _ -> make r)

(** Each of [xs] with a chance of one in [n]. *)
let some_of r n xs = List.filter (fun _ -> one_in r n) xs

(** Every fact there could be of [preds], over listed things. *)
let possible things preds =
  let rec rows = function
    | [] -> [ [] ]
    | Named s :: rest ->
        List.concat_map
          (fun x -> List.map (List.cons x) (rows rest))
          (List.assoc s things)
    | Value _ :: _ -> invalid_arg "Generate.possible: not listed"
  in
  List.concat_map
    (fun (p : pred) -> List.map (fact p.pname) (rows p.over))
    preds

(** {1 Rules over a few people}

    Few things and few predicates, so that rules meet, go round in circles and
    contradict one another. *)

let people = [ c "a"; c "b"; c "d" ]

let relations =
  let one name = pred name [ person ]
  and two name = pred name [ person; person ] in
  [ one "b0"; one "b1"; two "e"; one "o"; one "p"; one "q"; two "r"; one "s" ]

(** What rules conclude; the others are only stated. *)
let concluded =
  List.filter (fun p -> List.mem p.pname [ "p"; "q"; "r"; "s" ]) relations

let about r preds term : fact =
  let p = pick r preds in
  fact p.pname (List.map (fun _ -> term r) p.over)

(** A closed formula, [depth] deep, from atoms that [atom] makes of the terms in
    scope, and the quantifiers [over]. *)
let rec some_formula r ~atom ~over depth scope =
  let sub () = some_formula r ~atom ~over (depth - 1) scope in
  let quantified make =
    let name, sort = pick r over in
    make name sort (fun x ->
        some_formula r ~atom ~over (depth - 1) (x :: scope))
  in
  if depth = 0 then atom r scope
  else
    match below r 7 with
    | 0 -> Not (sub ())
    | 1 ->
        let a = sub () in
        And [ a; sub () ]
    | 2 ->
        let a = sub () in
        Or [ a; sub () ]
    | 3 ->
        let a = sub () in
        Implies (a, sub ())
    | 4 ->
        let a = sub () in
        Iff (a, sub ())
    | 5 -> quantified forall
    | _ -> quantified exists

(** A "for every" or "for some" over people, about [vars] too (L21). *)
let quantified_condition r vars =
  let atom r scope =
    let term r = if one_in r 6 then pick r people else pick r (scope @ vars) in
    if one_in r 8 then Atom (Equal (term r, term r))
    else Atom (Holds (about r relations term))
  in
  let make = if one_in r 3 then exists else forall in
  {
    wanted = not (one_in r 5);
    test =
      make "v" person (fun v ->
          (* Mostly the usual shape: "if this, then that". *)
          if one_in r 2 then
            let guard = atom r [ v ] in
            Implies (guard, atom r [ v ])
          else some_formula r ~atom ~over:[ ("w", person) ] (below r 3) [ v ]);
  }

let some_rule ?(quantified = false) r i =
  let vars = List.map (fun n -> Var (fresh n person)) [ "x"; "y"; "z" ] in
  let term r = if one_in r 6 then pick r people else pick r vars in
  let condition r =
    if quantified && one_in r 2 then quantified_condition r vars
    else
      match below r 8 with
      | 0 | 1 -> no (Holds (about r relations term))
      | 2 -> { wanted = one_in r 2; test = Atom (Equal (term r, term r)) }
      | _ -> yes (Holds (about r relations term))
  in
  {
    rule_name = Printf.sprintf "r%d" i;
    conclude = { positive = below r 5 > 1; about = about r concluded term };
    given = several r (1 + below r 3) condition;
  }

let about_people ?quantified r =
  let things = [ ("person", people) ] in
  let all = possible things relations in
  let atom r scope =
    let term r =
      if scope <> [] && not (one_in r 3) then pick r scope else pick r people
    in
    Atom (Holds (about r relations term))
  in
  let opens =
    pick r [ []; [ "o" ]; [ "o" ]; [ "o"; "b0" ]; [ "e" ]; [ "q" ] ]
  in
  let added = pick r relations in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = List.map (fun n -> const n "person") [ "a"; "b"; "d" ];
        preds = relations;
      };
    things;
    rules = List.init (2 + below r 5) (some_rule ?quantified r);
    facts = some_of r 5 all;
    opens;
    asks =
      List.map (fun f -> Atom (Holds f)) all
      @ several r 15 (fun r ->
          some_formula r ~atom
            ~over:[ ("x", person); ("y", person) ]
            (1 + below r 3)
            []);
    more = some_of r 5 (possible things [ added ]);
    values = [];
    filling =
      some_of r 5
        (possible things
           (List.filter (fun p -> List.mem p.pname opens) relations));
    choices = several r 40 (fun r -> one_in r 2);
  }

(** {1 Formulas over dates}

    A sort that is not listed: which dates could matter has to be worked out
    (L11). *)

let day_sort = Value Date
let days = [ date 2024 3 1; date 2027 1 1; date 2029 3 1 ]
let travellers = [ c "ana"; c "ben" ]

let seen =
  let t = Var (fresh "t" traveller) and d = Var (fresh "d" day_sort) in
  rule "seen" "seen" [ t; d ]
    [ if_ "expires" [ t; d ]; no (Holds (fact "holiday" [ d ])) ]

(** Counts of days that bring one of [days] to another, or near it. *)
let counts = [ 0; 1; 365; 790; 1036; 1035 ]

let about_dates ?(quantified = false) r =
  (* In one case in two, dates counted from others (L24): so many days, one way
     or the other. *)
  let counted = if one_in r 2 then Some (pick r counts) else None in
  let from r d =
    match counted with
    | Some n when one_in r 2 -> Days ((if one_in r 2 then n else -n), d)
    | _ -> d
  in
  (* Sometimes a day that a function gives, or that none is known to be. *)
  let functions = one_in r 3 in
  let atom r scope =
    let someone () = pick r travellers in
    let day () =
      from r
        (if functions && one_in r 6 then
           Apply ("joined", [ (if one_in r 6 then c "ben" else c "ana") ])
         else if scope <> [] && not (one_in r 4) then pick r scope
         else pick r days)
    in
    match below r 10 with
    | 9 -> holds "due" [ someone (); day () ]
    | 0 | 1 -> holds "expires" [ someone (); day () ]
    | 2 -> holds "seen" [ someone (); day () ]
    | 3 -> holds "holiday" [ day () ]
    | 4 -> holds "never" [ day () ]
    | 5 -> holds "ready" [ someone () ]
    | 6 ->
        let d = day () in
        Atom (Less (d, day ()))
    | 7 ->
        let d = day () in
        Atom (Equal (d, day ()))
    | _ -> pick r [ And []; Or [] ]
  in
  let over_days = [ ("d", day_sort) ] in
  (* Rules that go through dates in a condition (L21). *)
  let clear i =
    let t = Var (fresh "t" traveller) in
    let atom r scope =
      match atom r scope with
      | Atom (Holds { pred = ("expires" | "seen" | "ready") as pred; args })
        when one_in r 2 ->
          holds pred (t :: List.tl args)
      | f -> f
    in
    let condition r =
      {
        wanted = not (one_in r 5);
        test =
          (if one_in r 3 then exists else forall) "d" day_sort (fun d ->
              if one_in r 2 then
                let guard = holds "expires" [ t; d ] in
                Implies (guard, some_formula r ~atom ~over:over_days 1 [ d ])
              else some_formula r ~atom ~over:over_days (1 + below r 2) [ d ]);
      }
    in
    let given = several r (1 + below r 2) condition in
    rule
      ~positive:(not (one_in r 4))
      (Printf.sprintf "clear %d" i)
      "clear" [ t ] given
  in
  let due =
    let t = Var (fresh "t" traveller) and d = Var (fresh "d" day_sort) in
    let e = from r d in
    rule "due" "due" [ t; from r d ] [ if_ "expires" [ t; e ] ]
  in
  (* From one day to another, and round again: up to a last day, or back to a
     first. *)
  let again =
    match counted with
    | Some n when n > 300 && one_in r 3 ->
        let t = Var (fresh "t" traveller) and d = Var (fresh "d" day_sort) in
        let n, within =
          if one_in r 2 then (n, Less (d, date 2029 1 1))
          else (-n, Less (date 2024 1 1, d))
        in
        [
          rule "due again" "due"
            [ t; Days (n, d) ]
            [ if_ "due" [ t; d ]; { wanted = true; test = Atom within } ];
        ]
    | _ -> []
  in
  let rules =
    (seen :: due :: again)
    @ if quantified then List.init (1 + below r 3) clear else []
  in
  let atom r scope =
    if quantified && one_in r 4 then holds "clear" [ pick r travellers ]
    else atom r scope
  in
  let all =
    List.concat_map
      (fun d -> List.map (fun t -> fact "expires" [ t; d ]) travellers)
      days
    @ List.map (fun d -> fact "holiday" [ d ]) days
    @ List.map (fun t -> fact "ready" [ t ]) travellers
  in
  {
    signature =
      {
        sorts = [ "traveller" ];
        funcs =
          [
            const "ana" "traveller";
            const "ben" "traveller";
            {
              fname = "joined";
              takes = [ traveller ];
              gives = day_sort;
              role = Function;
            };
          ];
        preds =
          [
            pred "clear" [ traveller ];
            pred "due" [ traveller; day_sort ];
            pred "expires" [ traveller; day_sort ];
            pred "holiday" [ day_sort ];
            pred "never" [ day_sort ];
            pred "ready" [ traveller ];
            pred "seen" [ traveller; day_sort ];
          ];
      };
    things = [ ("traveller", travellers) ];
    rules;
    facts = some_of r 3 all;
    values = [ { func = "joined"; args = [ c "ana" ]; is = pick r days } ];
    opens = pick r [ []; []; [ "expires" ]; [ "holiday" ] ];
    asks =
      (if quantified then List.map (fun t -> holds "clear" [ t ]) travellers
       else [])
      @ several r 30 (fun r ->
          (if one_in r 2 then forall else exists) "d" day_sort (fun d ->
              some_formula r ~atom ~over:over_days (1 + below r 3) [ d ]));
    more = [];
    filling = [];
    choices = [];
  }

(** {1 Making a case smaller} *)

(** The list with one of its members left out, each in turn. *)
let without_one xs =
  List.mapi (fun i _ -> List.filteri (fun j _ -> j <> i) xs) xs

(** The list with one of its members made smaller, each way in turn. *)
let with_one_smaller smaller xs =
  List.concat
    (List.mapi
       (fun i x ->
         List.map
           (fun x' -> List.mapi (fun j y -> if i = j then x' else y) xs)
           (smaller x))
       xs)

(** Closed formulas simpler than a closed one, the simplest first. *)
let rec simpler things f =
  let sub = simpler things in
  let junction make fs =
    fs @ List.map make (without_one fs @ with_one_smaller sub fs)
  in
  let both make a b =
    [ a; b ]
    @ List.map (fun a -> make (a, b)) (sub a)
    @ List.map (fun b -> make (a, b)) (sub b)
  in
  match f with
  | Atom _ -> []
  | Not g -> g :: List.map (fun g -> Not g) (sub g)
  | And fs -> junction (fun fs -> And fs) fs
  | Or fs -> junction (fun fs -> Or fs) fs
  | Implies (a, b) -> both (fun (a, b) -> Implies (a, b)) a b
  | Iff (a, b) -> both (fun (a, b) -> Iff (a, b)) a b
  | Forall (b, g) | Exists (b, g) -> (
      match b.ranges_over with
      | Named s when List.mem_assoc s things ->
          List.map (fun x -> instantiate x g) (List.assoc s things)
      | Value Date -> List.map (fun x -> instantiate x g) days
      | _ -> [])

(** Conditions simpler than a quantified one. *)
let simpler_condition things (k : condition) =
  let within make b g =
    List.map (fun g -> make (b, g)) (simpler things g)
    @ simpler things (make (b, g))
  in
  (match k.test with
    | Forall (b, g) -> within (fun (b, g) -> Forall (b, g)) b g
    | Exists (b, g) -> within (fun (b, g) -> Exists (b, g)) b g
    | _ -> [])
  |> List.filter_map (fun test ->
      match test with
      | Atom _ | Forall _ | Exists _ -> Some { k with test }
      | _ -> None)

(** Cases smaller than [case] by one step, those that save most first. *)
let smaller case =
  (match case.asks with
    | [] | [ _ ] -> []
    | asks -> List.map (fun f -> { case with asks = [ f ] }) asks)
  @ List.map (fun rules -> { case with rules }) (without_one case.rules)
  @ List.map (fun facts -> { case with facts }) (without_one case.facts)
  @ List.map (fun opens -> { case with opens }) (without_one case.opens)
  @ List.map (fun more -> { case with more }) (without_one case.more)
  @ List.map (fun filling -> { case with filling }) (without_one case.filling)
  @ List.map
      (fun rules -> { case with rules })
      (with_one_smaller
         (fun (r : rule) ->
           List.map
             (fun given -> { r with given })
             (without_one r.given
             @ with_one_smaller (simpler_condition case.things) r.given))
         case.rules)
  @ List.map
      (fun asks -> { case with asks })
      (with_one_smaller (simpler case.things) case.asks)

(** The smallest case that still [fails], going down one step at a time. *)
let rec shrink fails case =
  match List.find_opt fails (smaller case) with
  | Some case -> shrink fails case
  | None -> case

let show case =
  let block title = function
    | [] -> []
    | lines -> title :: List.map (fun l -> "  " ^ l) lines
  in
  String.concat "\n"
    (block "rules:" (List.map Show.rule case.rules)
    @ block "stated:" (List.map (fun f -> Show.fact f) case.facts)
    @ block "values:"
        (List.map
           (fun (v : Interpretation.function_value) ->
             Show.formula (Atom (Equal (Apply (v.func, v.args), v.is))))
           case.values)
    @ block "open:" case.opens
    @ block "added after:" (List.map (fun f -> Show.fact f) case.more)
    @ block "to fill in what is open:"
        (List.map (fun f -> Show.fact f) case.filling)
    @ block "asked:" (List.map (fun f -> Show.formula f) case.asks))
