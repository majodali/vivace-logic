(** Runs the acceptance cases. The output is pinned in run.expected. *)

open Vivace_logic
open Logic
open Cases

let section s = Printf.printf "\n== %s ==\n" s
let faults fs = List.iter (fun f -> print_endline ("fault: " ^ Check.show f)) fs

let build t k =
  match Model.build t k with
  | Ok m -> m
  | Error fs ->
      faults fs;
      failwith "the case has faults"

let kind = function
  | Outcome.True _ -> "TRUE"
  | False _ -> "FALSE"
  | Contradiction _ -> "CONTRADICTION"
  | Unknown _ -> "UNKNOWN"

(* Search and evaluation are two methods that can answer the same question:
   each answer of one is checked against the other's. *)
(* Every derivation shown is confirmed by the checker (R10), which shares no
   code with search or evaluation. Only a refusal is printed; the count is at
   the end. *)
let confirmed = ref 0
let on_trust = ref 0

let confirm m what = function
  | Ok trusted ->
      incr confirmed;
      on_trust := !on_trust + List.length trusted
  | Error (f : Confirm.fault) ->
      Printf.printf "checker refuses the %s, at %s: %s\n" what
        (Show.formula f.at) f.says;
      ignore m

let check_verdict m what v =
  confirm m what (Confirm.verdict m.Model.theory m.Model.known v)

let check_answers ?strategy m q =
  match Search.solve ?strategy m q with
  | Error _ -> ()
  | Ok next ->
      let rec go n next =
        if n < 20 then
          match next () with
          | Outcome.Answer (a, next) ->
              confirm m "answer" (Confirm.answer m.Model.theory m.Model.known a);
              go (n + 1) next
          | End _ -> ()
      in
      go 0 next

let cross m f v =
  check_verdict m "evaluation" v;
  (match Search.verdict m f with
  | Ok s -> check_verdict m "search" s
  | Error _ -> ());
  match Search.verdict m f with
  | Ok s when kind s = kind v -> print_endline "search agrees"
  | Ok s when kind v = "UNKNOWN" ->
      print_endline ("search settles it:\n" ^ Show.verdict s)
  | Ok s -> print_endline ("search differs:\n" ^ Show.verdict s)
  | Error fs -> faults fs

let ask m f =
  Printf.printf "\n%s\n" (Show.formula f);
  match Model.evaluate m f with
  | Ok v ->
      print_endline (Show.verdict v);
      cross m f v
  | Error fs -> faults fs

let constraints m =
  List.iter
    (fun (k : constraint_) ->
      let v = List.assoc k.constraint_name (Model.constraints m) in
      Printf.printf "\nconstraint %S\n%s\n" k.constraint_name (Show.verdict v);
      cross m k.must_hold v)
    m.Model.theory.constraints

(* Goes through the calendar a day at a time, by the lengths of the months, and
   sees that counting days comes to the same: from the day before, from the day
   after, and from the first. *)
let calendar () =
  let next (y, m, d) =
    if Check.valid_date y m (d + 1) then (y, m, d + 1)
    else if m < 12 then (y, m + 1, 1)
    else (y + 1, 1, 1)
  in
  let first = (-401, 1, 1) and last = (2801, 1, 1) in
  let date (y, m, d) = date y m d in
  let rec go n day =
    if day = last then Printf.printf "%d days, each in its place\n" n
    else
      let after = next day in
      if
        days 1 (date day) <> date after
        || days (-1) (date after) <> date day
        || days n (date first) <> date day
      then Printf.printf "out of place: %s\n" (Show.term (date day))
      else go (n + 1) after
  in
  go 0 first

let unify a b =
  Printf.printf "%s with %s: " (Show.term a) (Show.term b);
  match Unify.unify lists.signature Unify.empty a b with
  | Ok s ->
      print_endline
        (String.concat ", "
           (List.map
              (fun (v : var) ->
                v.name ^ " = " ^ Show.term (Unify.apply s (Var v)))
              (List.filter
                 (fun (v : var) -> Unify.apply s (Var v) <> Var v)
                 (List.fold_left term_vars [] [ a; b ]))))
  | Error (Clash (x, y)) ->
      Printf.printf "no: %s and %s are different things\n" (Show.term x)
        (Show.term y)
  | Error (Occurs (v, t)) ->
      Printf.printf "no: %s would stand inside itself, in %s\n" v.name
        (Show.term t)
  | Error (Sorts (v, t)) ->
      Printf.printf "no: %s is of the sort %s, and %s is not\n" v.name
        (Show.sort v.sort) (Show.term t)
  | Error (Not_structural t) ->
      Printf.printf "no: %s is worked out, not taken apart\n" (Show.term t)

let query ?(most = 20) ?derivations ?strategy m q =
  Printf.printf "\n%s\n" (Show.formula q.such_that);
  match Search.solve ?strategy m q with
  | Ok next ->
      print_endline (Show.answers ~most ?derivations next);
      check_answers ?strategy m q
  | Error fs -> faults fs

let strategy ?(remember = false) ?steps ?depth order =
  Strategy.{ order; remember; limits = { no_limits with steps; depth } }

let () =
  (* R2: names of bound variables do not matter; which is bound where does. *)
  assert (equal (every_bed "b") (every_bed "patch"));
  let pair swap =
    forall "x" bed (fun x ->
        forall "y" bed (fun y ->
            holds "beside" (if swap then [ y; x ] else [ x; y ])))
  in
  assert (not (equal (pair false) (pair true)));
  let nested inner =
    forall "x" bed (fun x ->
        exists inner bed (fun y -> holds "beside" [ x; y ]))
  in
  assert (equal (nested "x") (nested "y"));
  print_endline (Show.formula (nested "x"));

  section "Every bed is dug and sown";
  let m = build garden garden_known in
  constraints m;
  assert (List.assoc "every bed is ready" (Model.constraints m) = garden_verdict);
  constraints (build garden garden_dug);
  (match Search.verdict m (every_bed "b") with
  | Ok v ->
      Printf.printf
        "\nby search, a counterexample's own assumptions are kept:\n%s\n"
        (Show.verdict v)
  | Error fs -> faults fs);

  section "The confirmer is not the finisher";
  let m = build work own_work in
  constraints m;
  ask m (holds "may confirm" [ c "ana"; c "o1" ]);
  ask m (holds "may confirm" [ c "ben"; c "o1" ]);
  ask m (Atom (Equal (Apply ("finisher of", [ c "o1" ]), c "ana")));
  ask m (Atom (Equal (Apply ("finisher of", [ c "o2" ]), c "ana")));
  constraints (build work checked_by_another);
  let m = build work allowed_anyway in
  ask m (holds "may confirm" [ c "ana"; c "o1" ]);
  Printf.printf "\ncontradictions: %d\n" (List.length (Model.contradictions m));

  section "At most one value; valid for a trip";
  let m = build travel travel_known in
  constraints m;
  ask m (holds "valid for" [ c "ben"; c "tokyo" ]);
  ask m (holds "valid for" [ c "ana"; c "tokyo" ]);
  constraints (build travel two_expiries);
  let m = build travel expiries_open in
  constraints m;
  ask m (holds "valid for" [ c "ana"; c "tokyo" ]);

  section "Ancestors, with a cycle";
  let m = build family family_known in
  ask m (holds "ancestor" [ c "a"; c "a" ]);
  ask m (holds "ancestor" [ c "a"; c "d" ]);
  ask m (holds "unrelated" [ c "d"; c "a" ]);
  ask m (exists "x" person (fun x -> holds "ancestor" [ x; c "d" ]));
  print_endline "";
  (match Model.build liar family_known with
  | Ok _ -> print_endline "no faults"
  | Error fs -> faults fs);

  section "Appending lists";
  let m = build lists (knowing []) in
  ask m
    (holds "append"
       [
         cons (c "ana") nil;
         cons (c "ben") nil;
         cons (c "ana") (cons (c "ben") nil);
       ]);
  query ~derivations:true m splits;

  section "Unification";
  let x = Var (fresh "x" people)
  and y = Var (fresh "y" people)
  and h = Var (fresh "h" person) in
  unify (cons h x) (cons (c "ana") (cons (c "ben") y));
  unify x (cons (c "ana") x);
  unify (cons (c "ana") nil) (cons (c "ben") nil);
  unify h nil;
  let work_sg = work.signature in
  (match
     Unify.unify work_sg Unify.empty
       (Apply ("finisher of", [ c "o1" ]))
       (c "ana")
   with
  | Error (Not_structural t) ->
      Printf.printf "%s with ana: no: %s is worked out, not taken apart\n"
        (Show.term t) (Show.term t)
  | _ -> print_endline "unexpected");

  section "Appending lists, in every direction";
  let l = fresh "l" people and r = fresh "r" people in
  let ana_ben = cons (c "ana") (cons (c "ben") nil) in
  query m
    {
      find = [ r ];
      such_that =
        holds "append" [ cons (c "ana") nil; cons (c "ben") nil; Var r ];
    };
  query m
    {
      find = [ l ];
      such_that = holds "append" [ Var l; cons (c "ben") nil; ana_ben ];
    };
  query m
    {
      find = [ l ];
      such_that = holds "append" [ cons (c "ana") nil; Var l; ana_ben ];
    };
  let a = fresh "a" people and b = fresh "b" people and z = fresh "z" people in
  query ~most:3
    ~strategy:(strategy ~steps:1000 Depth_first)
    m
    { find = [ a; b; z ]; such_that = holds "append" [ Var a; Var b; Var z ] };
  query m
    {
      find = [ a ];
      such_that =
        holds "append" [ Var a; cons (c "ben") nil; cons (c "ben") nil ];
    };
  query m
    {
      find = [ a ];
      such_that = holds "append" [ Var a; cons (c "ana") nil; ana_ben ];
    };
  let yes_no strategy f =
    Printf.printf "\n%s\n" (Show.formula f);
    match Search.verdict ~strategy m f with
    | Ok v ->
        print_endline (Show.verdict v);
        check_verdict m "search" v
    | Error fs -> faults fs
  in
  yes_no Strategy.default
    (holds "append" [ cons (c "ana") nil; cons (c "ben") nil; ana_ben ]);
  yes_no Strategy.default
    (holds "append" [ cons (c "ben") nil; cons (c "ana") nil; ana_ben ]);
  yes_no Strategy.default
    (exists "a" people (fun a -> holds "append" [ a; a; ana_ben ]));

  section "Ancestors, by search";
  let m = build family family_known in
  let p = fresh "p" person in
  let of_a = { find = [ p ]; such_that = holds "ancestor" [ c "a"; Var p ] } in
  let of_d = { find = [ p ]; such_that = holds "ancestor" [ Var p; c "d" ] } in
  let try_each m =
    List.iter
      (fun (name, st, most) ->
        Printf.printf "\n-- %s\n" name;
        query ~most ~strategy:st m of_a;
        query ~most ~strategy:st m of_d)
      [
        ("depth first", strategy ~steps:200 Depth_first, 6);
        ("breadth first", strategy ~steps:200 Breadth_first, 6);
        ( "iterative deepening",
          strategy ~steps:500 (Iterative_deepening { first = 1; step = 1 }),
          6 );
        ("depth first, limited depth", strategy ~depth:3 Depth_first, 20);
        ("depth first, remembering", strategy ~remember:true Depth_first, 20);
        ("breadth first, remembering", strategy ~remember:true Breadth_first, 20);
      ]
  in
  try_each m;
  print_endline "\n-- the recursive rule first";
  let m =
    build
      { family with rules = List.rev ancestor_rules @ [ unrelated ] }
      family_known
  in
  try_each m;
  query
    ~strategy:(strategy ~remember:true Depth_first)
    ~derivations:true m
    { find = [ p ]; such_that = holds "unrelated" [ c "d"; Var p ] };

  section "Found in review";
  ask (build sightings sightings_known) seen_before;
  List.iter
    (fun preds ->
      ask (build (unless_open preds) unless_known) (holds "zz" [ c "a" ]))
    [ unless_preds; List.rev unless_preds ];
  (* A contradiction in a part that does not decide the whole (L15). *)
  ask
    (build work allowed_anyway)
    (Or
       [
         holds "finishes" [ c "ana"; c "o1" ];
         holds "may confirm" [ c "ana"; c "o1" ];
       ]);

  section "Summaries";
  List.iter
    (fun (t, k) ->
      List.iter
        (fun (n, v) ->
          Printf.printf "\nconstraint %S\n%s\n" n (Show.verdict_summary v))
        (Model.constraints (build t k)))
    [ (work, checked_by_another); (travel, two_expiries) ];
  let m = build family family_known in
  let f = exists "x" person (fun x -> holds "ancestor" [ x; c "d" ]) in
  (match Model.evaluate m f with
  | Ok v -> Printf.printf "\n%s\n%s\n" (Show.formula f) (Show.verdict_summary v)
  | Error fs -> faults fs);
  (match Model.evaluate m (holds "ancestor" [ c "a"; c "a" ]) with
  | Ok v -> Printf.printf "\nancestor(a, a)\n%s\n" (Show.verdict_summary v)
  | Error fs -> faults fs);

  section "Transformations";
  let evaluations theory knowns f =
    List.map
      (fun k ->
        match Model.evaluate (build theory k) f with
        | Ok v -> kind v
        | Error fs ->
            faults fs;
            "FAULT")
      knowns
  in
  let keeps (tr : (formula, formula) Transform.t) theory knowns f =
    let g = tr.apply f in
    let before = evaluations theory knowns f
    and after = evaluations theory knowns g in
    Printf.printf "  %s: %s\n    evaluation %s\n" tr.name (Show.formula g)
      (if before = after then "kept: " ^ String.concat ", " before
       else
         "differs: " ^ String.concat ", " before ^ " became "
         ^ String.concat ", " after)
  in
  let prenex = Transform.(negation_normal_form >> prenex_form) in
  List.iter
    (fun (theory, knowns, f) ->
      Printf.printf "\n%s\n" (Show.formula f);
      List.iter
        (fun tr -> keeps tr theory knowns f)
        [ Transform.simplification; Transform.negation_normal_form; prenex ])
    [
      (garden, [ garden_known; garden_dug ], every_bed "b");
      (work, [ own_work; checked_by_another ], independent);
      (travel, [ travel_known; two_expiries; expiries_open ], at_most_one);
      (sightings, [ sightings_known ], seen_before);
      ( garden,
        [ garden_known; garden_dug ],
        Not
          (Iff
             ( And [ holds "dug" [ c "north" ]; And [] ],
               Not (Not (holds "sown" [ c "north" ])) )) );
      ( family,
        [ family_known ],
        Implies
          ( exists "x" person (fun x -> holds "ancestor" [ x; c "d" ]),
            forall "y" person (fun y -> holds "unrelated" [ y; c "d" ]) ) );
    ];
  Printf.printf "\n%s preserves %s, provided %s\n" prenex.name
    (Transform.show_preserves prenex.preserves)
    (String.concat "; " prenex.provided);

  let clause_form sg f =
    Printf.printf "\n%s\n" (Show.formula f);
    let sg', cs = Transform.clause_form.apply (sg, f) in
    List.iter
      (fun (fn : func) ->
        if not (List.memq fn sg.funcs) then
          match fn.takes with
          | [] ->
              Printf.printf "  new: %s, a %s\n" fn.fname (Show.sort fn.gives)
          | ts ->
              Printf.printf "  new: %s, from %s to %s\n" fn.fname
                (String.concat " and " (List.map Show.sort ts))
                (Show.sort fn.gives))
      sg'.funcs;
    List.iteri
      (fun i cl ->
        Printf.printf "  clause: %s\n" (Transform.show_clause cl);
        match
          Transform.rule_of_clause (Printf.sprintf "clause %d" (i + 1)) cl
        with
        | Ok r -> Printf.printf "    a rule: %s\n" (Show.rule r)
        | Error why -> Printf.printf "    not a rule: %s\n" why)
      cs;
    (sg', cs)
  in
  ignore (clause_form work.signature independent);
  ignore (clause_form travel.signature at_most_one);
  ignore (clause_form garden.signature (Not (every_bed "b")));
  ignore
    (clause_form work.signature
       (forall "o" outcome (fun o ->
            exists "p" person (fun p -> holds "finishes" [ p; o ]))));
  Printf.printf "\n%s preserves %s\n" Transform.clause_form.name
    (Transform.show_preserves Transform.clause_form.preserves);
  print_endline "\nrules, as formulas and back:";
  List.iter
    (fun (r : rule) ->
      let f = Transform.rule_formula r in
      let _, cs = Transform.clause_form.apply (family.signature, f) in
      let back =
        List.map
          (fun cl ->
            match Transform.rule_of_clause r.rule_name cl with
            | Ok r' -> Show.rule r'
            | Error why -> why)
          cs
      in
      Printf.printf "  %s\n    %s\n    %s\n" (Show.rule r) (Show.formula f)
        (if back = [ Show.rule r ] then "back the same"
         else "back as: " ^ String.concat "; " back))
    family.rules;

  section "What bounds a date";
  let kinds open_preds f =
    let m = build bounds (bounds_known open_preds) in
    let ask f =
      match Model.evaluate m f with
      | Ok v ->
          check_verdict m "evaluation" v;
          kind v
      | Error _ -> "FAULT"
    in
    let v = ask f in
    List.iter
      (fun (tr : (formula, formula) Transform.t) ->
        let w = ask (tr.apply f) in
        if w <> v then Printf.printf "  %s changes it to %s\n" tr.name w)
      [ Transform.simplification; Transform.negation_normal_form ];
    let s =
      match Search.verdict m f with Ok s -> kind s | Error _ -> "FAULT"
    in
    if s = v then v else v ^ " (search: " ^ s ^ ")"
  in
  List.iter
    (fun f ->
      Printf.printf "\n%s\n  %s; with \"expires\" open, %s\n" (Show.formula f)
        (kinds [] f) (kinds [ "expires" ] f))
    bounded;
  ask (build bounds (bounds_known [])) (List.nth bounded 11);
  ask
    (build bounds (bounds_known []))
    (forall "d" (Value Date) (fun d ->
         Implies (holds "holiday" [ d ], holds "holiday" [ d ])));

  section "What a \"no\" rests on";
  let ana_valid = holds "valid for" [ c "ana"; c "tokyo" ] in
  let returns_open =
    build travel
      (knowing ~things:travellers ~open_preds:[ "returns" ] passports)
  in
  ask (build travel travel_known) ana_valid;
  ask returns_open ana_valid;
  ask (build family family_known) (holds "unrelated" [ c "a"; c "b" ]);
  ask (build family family_known) (holds "ancestor" [ c "a"; c "d" ]);
  List.iter
    (fun open_preds ->
      let m = build round_a_cycle (round_a_cycle_known open_preds) in
      ask m (holds "q" [ c "a" ]))
    [ []; [ "u" ] ];

  section "Working back from the goal";
  let within steps (s : Strategy.t) =
    { s with limits = { Strategy.no_limits with steps = Some steps } }
  in
  let tables = { Strategy.default with order = Depth_first } in
  let settle m name strategy f =
    match Search.verdict ~strategy m f with
    | Ok v ->
        check_verdict m "search" v;
        Printf.printf "  %s: %s\n" name (kind v)
    | Error fs -> faults fs
  in
  let m = build endless endless_known in
  List.iter
    (fun f ->
      print_endline (Show.formula f);
      settle m "in rounds" (within 10_000 Strategy.default) f;
      settle m "tables first" (within 1_000 tables) f)
    endless_questions;
  let m = build no_circle no_circle_known in
  print_endline "\nnot a circle: q(a)";
  settle m "in rounds" (within 10_000 Strategy.default) (holds "q" [ c "a" ]);
  settle m "tables first" (within 10_000 tables) (holds "q" [ c "a" ]);

  section "What leans on a contradiction";
  List.iter
    (fun owners ->
      let m = build closing (closing_known owners) in
      Printf.printf "\nowners: %s\n"
        (if owners = [] then "none" else String.concat ", " owners);
      List.iter
        (fun f ->
          print_endline (Show.formula f);
          (match Model.evaluate m f with
          | Ok v ->
              check_verdict m "evaluation" v;
              Printf.printf "  evaluation: %s\n" (kind v)
          | Error fs -> faults fs);
          settle m "search" Strategy.default f)
        closing_questions)
    [ []; [ "ana" ] ];
  let m = build closing (closing_known []) in
  ask m (List.nth closing_questions 2);
  let p = fresh "p" person in
  (match
     Search.solve m
       { find = [ p ]; such_that = holds "can close" [ Var p; c "o1" ] }
   with
  | Ok next -> Printf.printf "\nwho can close?\n%s\n" (Show.answers next)
  | Error fs -> faults fs);
  ask
    (build denied_through_not denied_through_not_known)
    (forall "x" person (fun x ->
         exists "y" person (fun y -> Iff (holds "q" [ x ], holds "b1" [ y ]))));
  let m = build unknown_in_part unknown_in_part_known in
  ask m (holds "p" [ c "a" ]);
  ask m (holds "r" [ c "a"; c "a" ]);
  let m = build shown_false_though_open shown_false_though_open_known in
  ask m (holds "s" [ c "b" ]);
  ask m (holds "s" [ c "a" ]);
  ask (build shown_false_late shown_false_late_known) (holds "q" [ c "a" ]);
  ask
    (build denied_in_a_circle denied_in_a_circle_known)
    (holds "r" [ c "b"; c "b" ]);
  ask
    (build circle_through_itself circle_through_itself_known)
    (holds "s" [ c "a" ]);
  let m = build endless_denied endless_known in
  (match
     Search.verdict
       ~strategy:(within 10_000 Strategy.default)
       m
       (holds "content" [ c "a" ])
   with
  | Ok v -> Printf.printf "\ncontent(a), denied?\n%s\n" (Show.verdict v)
  | Error fs -> faults fs);

  section "Why not, by search";
  let why_not m f =
    match Search.verdict m f with
    | Ok v ->
        check_verdict m "search" v;
        Printf.printf "\n%s\n%s\n" (Show.formula f) (Show.verdict v)
    | Error fs -> faults fs
  in
  let m = build family family_known in
  why_not m (holds "ancestor" [ c "d"; c "a" ]);
  why_not m (forall "x" person (fun x -> holds "unrelated" [ c "d"; x ]));
  why_not m
    (exists "x" person (fun x ->
         And [ holds "parent" [ c "d"; x ]; holds "ancestor" [ x; c "a" ] ]));
  let m = build each_for_want_of_the_other each_for_want_of_the_other_known in
  why_not m (holds "p" [ c "a" ]);
  why_not m (holds "r" [ c "a" ]);

  section "Checking derivations";
  let m = build travel travel_known in
  let ben_valid = holds "valid for" [ c "ben"; c "tokyo" ] in
  let d =
    match Search.verdict m ben_valid with
    | Ok (True a) -> a.derivation
    | _ -> failwith "expected true"
  in
  let tamper name (fn : Outcome.derivation -> Outcome.derivation) =
    match Confirm.derivation m.theory m.known (fn d) with
    | Ok _ -> Printf.printf "%s: confirmed\n" name
    | Error f ->
        Printf.printf "%s: refused, at %s: %s\n" name (Show.formula f.at) f.says
  in
  let conditions fn (d : Outcome.derivation) =
    match d.because with
    | By_rule r ->
        { d with because = By_rule { r with conditions = fn r.conditions } }
    | _ -> d
  in
  tamper "as found" Fun.id;
  tamper "for ana instead of ben" (fun d ->
      { d with claim = holds "valid for" [ c "ana"; c "tokyo" ] });
  tamper "a fact not stated"
    (conditions (function
      | (p : Outcome.derivation) :: rest ->
          { p with claim = holds "expires" [ c "ben"; date 2031 1 1 ] } :: rest
      | [] -> []));
  tamper "a comparison the wrong way"
    (conditions (fun ps ->
         List.map
           (fun (p : Outcome.derivation) ->
             match p.claim with
             | Atom (Less (a, b)) -> { p with claim = Atom (Less (b, a)) }
             | _ -> p)
           ps));
  tamper "a condition left out"
    (conditions (function _ :: rest -> rest | [] -> []));
  tamper "another rule" (fun d ->
      match d.because with
      | By_rule r ->
          { d with because = By_rule { r with rule = "valid at home" } }
      | _ -> d);
  let m = build family family_known in
  (match
     Search.verdict m
       (forall "x" person (fun x -> holds "unrelated" [ c "d"; x ]))
   with
  | Ok v ->
      print_endline (Show.verdict v);
      check_verdict m "search" v
  | Error fs -> faults fs);
  (match
     Confirm.derivation m.theory m.known
       Outcome.
         {
           claim = holds "ancestor" [ c "a"; c "d" ];
           holds = false;
           because = Not_derivable;
         }
   with
  | Ok trusted ->
      Printf.printf
        "\"not derivable\" alone: confirmed, with %d step taken on trust\n"
        (List.length trusted)
  | Error f -> print_endline f.says);

  let m = build travel travel_known in
  let ana_valid = holds "valid for" [ c "ana"; c "tokyo" ] in
  let absent =
    match Model.evaluate m ana_valid with
    | Ok (False { derivation = { because = Ruled_out a; _ }; _ }) -> a
    | _ -> failwith "expected ruled out"
  in
  let tamper name ?(claim = ana_valid) (a : Outcome.absence) =
    match
      Confirm.derivation m.theory m.known
        { claim; holds = false; because = Ruled_out a }
    with
    | Ok trusted ->
        Printf.printf "%s: confirmed, with %d steps taken on trust\n" name
          (List.length trusted)
    | Error f ->
        Printf.printf "%s: refused, at %s: %s\n" name (Show.formula f.at) f.says
  in
  tamper "why ana's is not valid" absent;
  tamper "a rule left out" { absent with ways = Some [] };
  tamper "no explanation" { absent with ways = None };
  tamper "the same said of ben" ~claim:ben_valid
    { absent with pattern = fact "valid for" [ c "ben"; c "tokyo" ] };
  tamper "a stated fact said absent"
    ~claim:(holds "returns" [ c "tokyo"; date 2027 4 20 ])
    {
      pattern = fact "returns" [ c "tokyo"; date 2027 4 20 ];
      but = [];
      ways = Some [];
    };

  section "The notation (L17 to L19)";
  let read text =
    match Notation.read text with
    | Ok parts -> parts
    | Error fs ->
        List.iter (fun f -> print_endline (Notation.show_fault f)) fs;
        []
  in
  let file name = In_channel.with_open_text name In_channel.input_all in
  let written name theory known asks =
    let parts =
      Notation.Theory { name; theory }
      :: List.map (Notation.known_for name) known
      @ List.map (fun q -> Notation.Ask q) asks
    in
    let text = Notation.write parts in
    Printf.printf "\n%s%s" text
      (if List.equal Notation.same parts (read text) then
         "(read back the same)\n"
       else "(NOT read back the same)\n")
  in
  written "beds" garden [ garden_known ] [];
  written "work" work [ own_work; allowed_anyway ] [];
  written "family" family [ family_known ] [];
  written "lists" lists [] [ splits ];
  written "open to other readings"
    {
      signature =
        {
          sorts = [ "person"; "date" ];
          funcs = [ const "ana" "person"; const "x" "person"; const "1" "date" ];
          preds =
            [
              pred "search and rescue" [ person ]; pred "met" [ person; person ];
            ];
        };
      rules =
        (let v n = Var (fresh n person) in
         [
           rule "a variable named as a constant is" "search and rescue"
             [ v "ana" ]
             [];
           rule "two of one name" "met" [ v "p"; v "p" ] [];
         ]);
      constraints =
        [
          {
            constraint_name = "everyone, or ana?";
            must_hold =
              forall "ana" person (fun x -> holds "met" [ x; c "ana" ]);
          };
        ];
    }
    [] [];

  print_endline "\nA text read, and what it asks answered:";
  let answer name =
    List.fold_left
      (fun (theory, model) (part : Notation.part) ->
        match (part, theory, model) with
        | Theory { theory; _ }, _, _ -> (Some theory, None)
        | Known { known; _ }, Some t, _ -> (theory, Some (build t known))
        | Ask { find = []; such_that }, _, Some m ->
            ask m such_that;
            (theory, model)
        | Ask q, _, Some m ->
            Printf.printf "\n%s\n" (Show.formula q.such_that);
            (match Search.solve m q with
            | Ok next -> print_endline (Show.answers next)
            | Error fs -> faults fs);
            (theory, model)
        | _ -> (theory, model))
      (None, None)
      (read (file name))
    |> ignore
  in
  answer "../examples/passport.logic";
  List.iter
    (fun name ->
      Printf.printf "\n%s:\n" name;
      ignore (read (file ("texts/" ^ name))))
    [
      "misread.logic";
      "misread_known.logic";
      "misnamed.logic";
      "unsound.logic";
      "misread_conditions.logic";
      "unsound_conditions.logic";
      "unsound_worked_out.logic";
      "stated_worked_out.logic";
      "misadded.logic";
      "misread_days.logic";
      "unsound_days.logic";
    ];

  section "What is known, added to (L23)";
  answer "texts/layers.logic";

  section "Dates counted from others (L24)";
  calendar ();
  answer "texts/days.logic";

  section "\"For every\" in a rule's conditions (L21)";
  answer "texts/every.logic";
  answer "texts/open_facts.logic";
  List.iter
    (fun name ->
      let parts = read (file ("texts/" ^ name)) in
      Printf.printf "\n%s: %s\n" name
        (if List.equal Notation.same parts (read (Notation.write parts)) then
           "read back the same"
         else "NOT read back the same"))
    [
      "layers.logic";
      "days.logic";
      "every.logic";
      "open_facts.logic";
      "circular_conditions.logic";
    ];
  let m =
    match read (file "texts/every.logic") with
    | Theory { theory; _ } :: Known { known; _ } :: _ -> build theory known
    | _ -> failwith "expected a theory and what is known"
  in
  (* Doctors every step that [fn] knows, all the way down. *)
  let rec doctored fn (d : Outcome.derivation) : Outcome.derivation =
    let all = List.map (doctored fn) in
    let because =
      match d.because with
      | By_rule r -> Outcome.By_rule { r with conditions = all r.conditions }
      | From_parts ds -> From_parts (all ds)
      | Instance (x, d) -> Instance (x, doctored fn d)
      | Every_instance xs ->
          Every_instance (List.map (fun (x, d) -> (x, doctored fn d)) xs)
      | Ruled_out ({ ways = Some ways; _ } as a) ->
          let failure = function
            | Outcome.Fails (i, d) -> Outcome.Fails (i, doctored fn d)
            | f -> f
          in
          let ways = List.map (fun (r, f) -> (r, failure f)) ways in
          Ruled_out { a with ways = Some ways }
      | b -> b
    in
    fn { d with because }
  in
  let tamper what name fn =
    match Model.evaluate m (holds "can be done" [ c what ]) with
    | Ok (True a | False a) -> (
        match
          Confirm.derivation m.theory m.known (doctored fn a.derivation)
        with
        | Ok trusted ->
            Printf.printf "%s, %s: confirmed, with %d steps taken on trust\n"
              what name (List.length trusted)
        | Error f ->
            Printf.printf "%s, %s: refused, at %s: %s\n" what name
              (Show.formula f.at) f.says)
    | _ -> print_endline "unexpected"
  in
  print_endline "";
  tamper "water" "as found" Fun.id;
  tamper "water" "a task left out" (fun d ->
      match d.because with
      | Every_instance (_ :: rest) -> { d with because = Every_instance rest }
      | _ -> d);
  tamper "water" "\"for some\" in place of \"for every\"" (fun d ->
      match (d.claim, d.because) with
      | Forall (b, f), Every_instance ((x, d') :: _) ->
          { d with claim = Exists (b, f); because = Instance (x, d') }
      | _ -> d);
  tamper "paint" "as found" Fun.id;
  tamper "paint" "referred back to what is not being ruled out" (fun d ->
      match d.because with
      | Ruled_out { ways = None; but; _ } ->
          let pattern = fact "can be done" [ c "dig" ] in
          {
            d with
            claim = Atom (Holds pattern);
            because = Ruled_out { pattern; but; ways = None };
          }
      | _ -> d);
  tamper "paint" "a task that is no counterexample" (fun d ->
      match d.because with
      | Instance (_, d') -> { d with because = Instance (c "sow", d') }
      | _ -> d);

  section "Faults";
  (match Model.build broken broken_known with
  | Ok _ -> print_endline "no faults"
  | Error fs -> faults fs);
  ask (build garden garden_known) (holds "dug" [ Var (fresh "b" bed) ]);
  Printf.printf
    "\nderivations confirmed by the checker: %d, with %d steps taken on trust\n"
    !confirmed !on_trust
