(** The acceptance cases of docs/requirements.md §5. *)

open Vivace_logic
open Logic

let named s = Named s

let const ?(role = Constructor) name sort =
  { fname = name; takes = []; gives = named sort; role }

let pred ?(worked_out = false) pname over = { pname; over; worked_out }
let c name = Apply (name, [])
let fact pred args = { pred; args }
let holds pred args = Atom (Holds (fact pred args))
let yes atom = { wanted = true; test = Atom atom }
let no atom = { wanted = false; test = Atom atom }
let if_ pred args = yes (Holds (fact pred args))

let rule ?(positive = true) rule_name pred args given =
  { rule_name; conclude = { positive; about = fact pred args }; given }

let stated ?(positive = true) pred args =
  Interpretation.{ fact = { positive; about = fact pred args }; source = None }

let date year month day = Literal (Date_value { year; month; day })

let knowing ?(things = []) ?(values = []) ?(open_sorts = []) ?(open_preds = [])
    facts =
  Interpretation.{ things; facts; values; open_sorts; open_preds }

(** {1 Every bed is dug and sown} *)

let bed = named "bed"

let every_bed x =
  forall x bed (fun b -> And [ holds "dug" [ b ]; holds "sown" [ b ] ])

let garden =
  {
    signature =
      {
        sorts = [ "bed" ];
        funcs = [ const "north" "bed"; const "south" "bed" ];
        preds = [ pred "dug" [ bed ]; pred "sown" [ bed ] ];
      };
    rules = [];
    constraints =
      [ { constraint_name = "every bed is ready"; must_hold = every_bed "b" } ];
  }

let beds = [ ("bed", [ c "north"; c "south" ]) ]

let garden_known =
  knowing ~things:beds ~open_preds:[ "sown" ]
    [ stated "dug" [ c "north" ]; stated "sown" [ c "north" ] ]

let garden_dug =
  knowing ~things:beds ~open_preds:[ "sown" ]
    [
      stated "dug" [ c "north" ];
      stated "dug" [ c "south" ];
      stated "sown" [ c "north" ];
    ]

(** What the first must give, written out by hand when the types were drafted.
*)
let garden_verdict =
  let dug b = holds "dug" [ c b ] and sown b = holds "sown" [ c b ] in
  let not_dug =
    Outcome.
      {
        claim = dug "south";
        holds = false;
        because =
          Ruled_out
            { pattern = fact "dug" [ c "south" ]; but = []; ways = Some [] };
      }
  in
  let ready = And [ dug "south"; sown "south" ] in
  Outcome.(
    False
      {
        bindings = [];
        derivation =
          {
            claim = every_bed "b";
            holds = false;
            because =
              Instance
                ( c "south",
                  {
                    claim = ready;
                    holds = false;
                    because = From_parts [ not_dug ];
                  } );
          };
        rests_on = [ Complete_pred "dug" ];
      })

(** {1 The confirmer of an outcome is not its finisher} *)

let person = named "person"
let outcome = named "outcome"

let independent =
  forall "o" outcome (fun o ->
      forall "p" person (fun p ->
          forall "q" person (fun q ->
              Implies
                ( And [ holds "confirms" [ p; o ]; holds "finishes" [ q; o ] ],
                  Not (Atom (Equal (p, q))) ))))

let may_not_confirm =
  let p = Var (fresh "p" person) and o = Var (fresh "o" outcome) in
  rule ~positive:false "no one confirms their own work" "may confirm" [ p; o ]
    [ if_ "finishes" [ p; o ] ]

let work =
  {
    signature =
      {
        sorts = [ "person"; "outcome" ];
        funcs =
          [
            const "ana" "person";
            const "ben" "person";
            const "o1" "outcome";
            const "o2" "outcome";
            {
              fname = "finisher of";
              takes = [ outcome ];
              gives = person;
              role = Function;
            };
          ];
        preds =
          [
            pred "confirms" [ person; outcome ];
            pred "finishes" [ person; outcome ];
            pred "may confirm" [ person; outcome ];
          ];
      };
    rules = [ may_not_confirm ];
    constraints =
      [ { constraint_name = "independent checks"; must_hold = independent } ];
  }

let staff =
  [ ("person", [ c "ana"; c "ben" ]); ("outcome", [ c "o1"; c "o2" ]) ]

let own_work =
  knowing ~things:staff
    ~values:[ { func = "finisher of"; args = [ c "o1" ]; is = c "ana" } ]
    [
      stated "confirms" [ c "ana"; c "o1" ];
      stated "finishes" [ c "ana"; c "o1" ];
    ]

let checked_by_another =
  knowing ~things:staff
    [
      stated "confirms" [ c "ben"; c "o1" ];
      stated "finishes" [ c "ana"; c "o1" ];
    ]

let allowed_anyway =
  knowing ~things:staff
    [
      stated "finishes" [ c "ana"; c "o1" ];
      stated "may confirm" [ c "ana"; c "o1" ];
    ]

(** {1 A fact has at most one value; a passport is valid for a trip} *)

let traveller = named "traveller"
let trip = named "trip"

let at_most_one =
  forall "t" traveller (fun t ->
      forall "d" (Value Date) (fun d ->
          forall "e" (Value Date) (fun e ->
              Implies
                ( And [ holds "expires" [ t; d ]; holds "expires" [ t; e ] ],
                  Atom (Equal (d, e)) ))))

let valid =
  let t = Var (fresh "t" traveller)
  and tr = Var (fresh "trip" trip)
  and expiry = Var (fresh "expiry" (Value Date))
  and return = Var (fresh "return" (Value Date)) in
  rule "valid for a trip" "valid for" [ t; tr ]
    [
      if_ "expires" [ t; expiry ];
      if_ "returns" [ tr; return ];
      yes (Less (return, expiry));
    ]

let travel =
  {
    signature =
      {
        sorts = [ "traveller"; "trip" ];
        funcs =
          [
            const "ana" "traveller";
            const "ben" "traveller";
            const "tokyo" "trip";
          ];
        preds =
          [
            pred "expires" [ traveller; Value Date ];
            pred "returns" [ trip; Value Date ];
            pred "valid for" [ traveller; trip ];
          ];
      };
    rules = [ valid ];
    constraints =
      [ { constraint_name = "one expiry"; must_hold = at_most_one } ];
  }

let travellers =
  [ ("traveller", [ c "ana"; c "ben" ]); ("trip", [ c "tokyo" ]) ]

let passports =
  [
    stated "expires" [ c "ben"; date 2029 3 1 ];
    stated "returns" [ c "tokyo"; date 2027 4 20 ];
  ]

let travel_known = knowing ~things:travellers passports

let two_expiries =
  knowing ~things:travellers
    (stated "expires" [ c "ben"; date 2030 1 1 ] :: passports)

let expiries_open =
  knowing ~things:travellers ~open_preds:[ "expires" ] passports

(** {1 Ancestors, with a cycle} *)

let ancestor_rules =
  let x = Var (fresh "x" person)
  and y = Var (fresh "y" person)
  and z = Var (fresh "z" person) in
  [
    rule "a parent" "ancestor" [ x; z ] [ if_ "parent" [ x; z ] ];
    rule "a parent's ancestor" "ancestor" [ x; z ]
      [ if_ "ancestor" [ x; y ]; if_ "parent" [ y; z ] ];
  ]

let unrelated =
  let x = Var (fresh "x" person) and y = Var (fresh "y" person) in
  rule "unrelated" "unrelated" [ x; y ]
    [ no (Holds (fact "ancestor" [ x; y ])); no (Equal (x, y)) ]

let family_signature =
  {
    sorts = [ "person" ];
    funcs = List.map (fun n -> const n "person") [ "a"; "b"; "c"; "d" ];
    preds =
      [
        pred "parent" [ person; person ];
        pred "ancestor" [ person; person ];
        pred "unrelated" [ person; person ];
      ];
  }

let family =
  {
    signature = family_signature;
    rules = ancestor_rules @ [ unrelated ];
    constraints = [];
  }

let family_known =
  knowing
    ~things:[ ("person", List.map c [ "a"; "b"; "c"; "d" ]) ]
    [
      stated "parent" [ c "a"; c "b" ];
      stated "parent" [ c "b"; c "c" ];
      stated "parent" [ c "c"; c "a" ];
    ]

(** A rule that reads its own absence. *)
let liar =
  let x = Var (fresh "x" person) in
  {
    family with
    signature =
      {
        family_signature with
        preds = pred "contrary" [ person ] :: family_signature.preds;
      };
    rules =
      [
        rule "contrary" "contrary" [ x ] [ no (Holds (fact "contrary" [ x ])) ];
      ];
  }

(** {1 Appending lists} *)

let people = named "people"
let cons h t = Apply ("cons", [ h; t ])
let nil = c "nil"

let append_rules =
  let h = Var (fresh "h" person)
  and t = Var (fresh "t" people)
  and l = Var (fresh "l" people)
  and r = Var (fresh "r" people) in
  [
    rule "nothing before" "append" [ nil; l; l ] [];
    rule "one more before" "append"
      [ cons h t; l; cons h r ]
      [ if_ "append" [ t; l; r ] ];
  ]

let lists =
  {
    signature =
      {
        sorts = [ "person"; "people" ];
        funcs =
          [
            const "ana" "person";
            const "ben" "person";
            const "nil" "people";
            {
              fname = "cons";
              takes = [ person; people ];
              gives = people;
              role = Constructor;
            };
          ];
        preds = [ pred "append" [ people; people; people ] ];
      };
    rules = append_rules;
    constraints = [];
  }

let splits =
  let a = fresh "a" people and b = fresh "b" people in
  {
    find = [ a; b ];
    such_that =
      holds "append" [ Var a; Var b; cons (c "ana") (cons (c "ben") nil) ];
  }

(** {1 Faults} *)

let broken =
  let b = Var (fresh "b" bed) in
  {
    signature =
      {
        garden.signature with
        funcs = const "west" "bed" :: garden.signature.funcs;
        preds = pred "dug on" [ bed; Value Date ] :: garden.signature.preds;
      };
    rules =
      [
        rule "dig" "dug" [ b ] [ if_ "dig" [ b ] ];
        rule "in order" "sown" [ b ] [ yes (Less (b, c "north")) ];
        rule "wrong sort" "dug" [ b ] [ if_ "dug on" [ b; c "south" ] ];
      ];
    constraints =
      [ { constraint_name = "free"; must_hold = holds "dug" [ b ] } ];
  }

let broken_known =
  knowing ~things:beds
    ~values:[ { func = "north"; args = []; is = c "south" } ]
    [ stated "dug" [ c "west" ]; stated "dug on" [ c "north"; date 2027 2 30 ] ]

(** {1 Found in review, 2026-12-21} *)

(** A "for every" over dates whose guard is a derived predicate: the answer
    rests on what the guard's rules read, too. *)
let sightings =
  let x = Var (fresh "x" person) and d = Var (fresh "d" (Value Date)) in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = [ const "a" "person"; const "b" "person" ];
        preds =
          [
            pred "recorded" [ person; Value Date ];
            pred "seen" [ person; Value Date ];
          ];
      };
    rules =
      [ rule "seen if recorded" "seen" [ x; d ] [ if_ "recorded" [ x; d ] ] ];
    constraints = [];
  }

let sightings_known =
  knowing
    ~things:[ ("person", [ c "a"; c "b" ]) ]
    [ stated "recorded" [ c "a"; date 2027 1 1 ] ]

let seen_before =
  forall "d" (Value Date) (fun d ->
      Implies (holds "seen" [ c "a"; d ], Atom (Less (d, date 2028 1 1))))

(** An open predicate read under "not": the answer must not depend on the order
    in which predicates are declared. *)
let unless_open preds =
  let x = Var (fresh "x" person) in
  {
    signature = { sorts = [ "person" ]; funcs = [ const "a" "person" ]; preds };
    rules =
      [
        rule "aa from base" "aa" [ x ] [ if_ "base" [ x ] ];
        rule "zz unless aa" "zz" [ x ] [ no (Holds (fact "aa" [ x ])) ];
      ];
    constraints = [];
  }

let unless_preds =
  [ pred "zz" [ person ]; pred "aa" [ person ]; pred "base" [ person ] ]

let unless_known =
  knowing
    ~things:[ ("person", [ c "a" ]) ]
    ~open_preds:[ "aa" ]
    [ stated "base" [ c "a" ] ]

(** {1 What bounds a variable that cannot be listed (L11)}

    Formulas that mean the same must be answered the same, however they are
    written. *)

let bounds =
  {
    signature =
      {
        sorts = [ "traveller" ];
        funcs = [ const "ana" "traveller"; const "ben" "traveller" ];
        preds =
          [
            pred "expires" [ traveller; Value Date ];
            pred "renewed" [ traveller; Value Date ];
            pred "holiday" [ Value Date ];
          ];
      };
    rules = [];
    constraints = [];
  }

let bounds_known open_preds =
  knowing
    ~things:[ ("traveller", [ c "ana"; c "ben" ]) ]
    ~open_preds
    [
      stated "expires" [ c "ben"; date 2029 3 1 ];
      stated "renewed" [ c "ben"; date 2024 3 1 ];
      stated "holiday" [ date 2027 1 1 ];
    ]

let bounded =
  let every = forall "d" (Value Date) and some = exists "d" (Value Date) in
  let late d = Atom (Less (date 2028 1 1, d))
  and expires d = holds "expires" [ c "ben"; d ]
  and renewed d = holds "renewed" [ c "ben"; d ]
  and holiday d = holds "holiday" [ d ] in
  [
    every (fun d -> Implies (expires d, late d));
    every (fun d -> Implies (Not (late d), Not (expires d)));
    every (fun d -> Implies (late d, Implies (expires d, late d)));
    every (fun d -> Implies (Or [ expires d; holiday d ], late d));
    every (fun d -> Implies (Atom (Equal (d, date 2029 3 1)), late d));
    every (fun d -> Iff (expires d, renewed d));
    every (fun d -> Implies (expires d, Not (late d)));
    some (fun d -> expires d);
    some (fun d -> And [ expires d; And [] ]);
    some (fun d -> Or [ expires d; holiday d ]);
    some (fun d -> Not (Implies (expires d, Not (late d))));
    every (fun d -> late d);
  ]

(** {1 A fact not known, round a cycle of rules}

    [p] is not known, since [u] is open, and [q] follows from [p]: so [q] is not
    known either, though the two rules lean on each other. *)

let round_a_cycle =
  let x = Var (fresh "x" person) in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = [ const "a" "person" ];
        preds =
          [ pred "p" [ person ]; pred "q" [ person ]; pred "u" [ person ] ];
      };
    rules =
      [
        rule "q if p" "q" [ x ] [ if_ "p" [ x ] ];
        rule "p if q" "p" [ x ] [ if_ "q" [ x ] ];
        rule "p unless u" "p" [ x ] [ no (Holds (fact "u" [ x ])) ];
      ];
    constraints = [];
  }

let round_a_cycle_known open_preds =
  knowing ~things:[ ("person", [ c "a" ]) ] ~open_preds []

(** {1 A rule that never finishes (L13)}

    Open on a day, then open on the next: there is no end to the facts derived.
    It is put beside the passports, which it has nothing to do with, and beside
    people linked in a circle, where the answers do end. *)

let day = named "day"

let rec days_after n t =
  if n = 0 then t else Apply ("next", [ days_after (n - 1) t ])

let endless =
  let d = Var (fresh "d" day)
  and p = Var (fresh "p" person)
  and q = Var (fresh "q" person)
  and r = Var (fresh "r" person) in
  {
    travel with
    signature =
      {
        sorts = [ "day"; "person" ] @ travel.signature.sorts;
        funcs =
          [
            { fname = "next"; takes = [ day ]; gives = day; role = Constructor };
            const "today" "day";
            const "launch" "day";
            const "a" "person";
            const "b" "person";
            const "z" "person";
          ]
          @ travel.signature.funcs;
        preds =
          [
            pred "open on" [ day ];
            pred "closed on" [ day ];
            pred "knows" [ person; person ];
            pred "linked" [ person; person ];
            pred "always in" [ person ];
            pred "content" [ person ];
          ]
          @ travel.signature.preds;
      };
    rules =
      travel.rules
      @ [
          rule "open the day after" "open on"
            [ days_after 1 d ]
            [ if_ "open on" [ d ] ];
          rule "linked by a link" "linked" [ p; r ]
            [ if_ "linked" [ p; q ]; if_ "knows" [ q; r ] ];
          rule "linked directly" "linked" [ p; q ] [ if_ "knows" [ p; q ] ];
          rule "someone is always in" "always in" [ p ]
            [ if_ "open on" [ d ]; if_ "closed on" [ d ] ];
          (* The first way needs what never ends to end; the second does not. *)
          rule "content if not always in" "content" [ p ]
            [ no (Holds (fact "always in" [ p ])) ];
          rule "content if linked" "content" [ p ] [ if_ "linked" [ p; p ] ];
        ];
  }

let endless_known =
  {
    travel_known with
    things = ("person", [ c "a"; c "b"; c "z" ]) :: travel_known.things;
    facts =
      [
        stated "open on" [ c "today" ];
        stated "knows" [ c "a"; c "b" ];
        stated "knows" [ c "b"; c "a" ];
      ]
      @ travel_known.facts;
  }

let endless_questions =
  [
    holds "valid for" [ c "ben"; c "tokyo" ];
    holds "valid for" [ c "ana"; c "tokyo" ];
    holds "open on" [ days_after 20 (c "today") ];
    holds "open on" [ days_after 3 (c "launch") ];
    exists "d" day (fun d -> holds "open on" [ days_after 2 d ]);
    holds "linked" [ c "a"; c "a" ];
    holds "linked" [ c "a"; c "z" ];
    holds "content" [ c "a" ];
    holds "content" [ c "z" ];
  ]

(** {1 Not a circle (found in testing L13)}

    [q] and [s] read the same goal of [o], one inside the "not" of the other.
    Nothing here needs itself settled first. *)

let no_circle =
  let v n = Var (fresh n person) in
  let x = v "x" and y = v "y" and z = v "z" in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = [ const "a" "person"; const "b" "person"; const "d" "person" ];
        preds =
          [
            pred "o" [ person ];
            pred "q" [ person ];
            pred "r" [ person; person ];
            pred "s" [ person ];
          ];
      };
    rules =
      [
        rule "q unless s" "q" [ x ]
          [ if_ "q" [ z ]; no (Holds (fact "s" [ z ])) ];
        rule "s if o and r" "s" [ x ] [ if_ "o" [ z ]; if_ "r" [ c "b"; y ] ];
        rule "q if o" "q" [ z ] [ yes (Equal (z, y)); if_ "o" [ x ] ];
      ];
    constraints = [];
  }

let no_circle_known =
  knowing
    ~things:[ ("person", [ c "a"; c "b"; c "d" ]) ]
    [ stated "q" [ c "d" ]; stated "r" [ c "a"; c "b" ]; stated "o" [ c "a" ] ]

(** {1 A fact both true and false (L15)}

    Ana manages the outcome, so she may confirm it; she finishes it, so she may
    not. Whoever may confirm can close, and so can the owner. *)

let closing =
  let p = Var (fresh "p" person) and o = Var (fresh "o" outcome) in
  let over_outcomes name = pred name [ person; outcome ] in
  {
    signature =
      {
        sorts = [ "person"; "outcome" ];
        funcs =
          [ const "ana" "person"; const "ben" "person"; const "o1" "outcome" ];
        preds =
          List.map over_outcomes
            [
              "finishes"; "manages"; "owns"; "asks"; "may confirm"; "can close";
            ];
      };
    rules =
      [
        rule "managers confirm" "may confirm" [ p; o ]
          [ if_ "manages" [ p; o ] ];
        may_not_confirm;
        rule "whoever confirms closes" "can close" [ p; o ]
          [ if_ "may confirm" [ p; o ] ];
        rule "owners close" "can close" [ p; o ] [ if_ "owns" [ p; o ] ];
      ];
    constraints = [];
  }

let closing_known owners =
  knowing
    ~things:[ ("person", [ c "ana"; c "ben" ]); ("outcome", [ c "o1" ]) ]
    ~open_preds:[ "asks" ]
    ([
       stated "finishes" [ c "ana"; c "o1" ];
       stated "manages" [ c "ana"; c "o1" ];
     ]
    @ List.map (fun p -> stated "owns" [ c p; c "o1" ]) owners)

let closing_questions =
  let ana x = holds x [ c "ana"; c "o1" ] in
  [
    ana "may confirm";
    Not (ana "may confirm");
    ana "can close";
    And [ ana "finishes"; ana "may confirm" ];
    Or [ ana "finishes"; ana "may confirm" ];
    Or [ ana "asks"; ana "may confirm" ];
    Implies (ana "may confirm", ana "finishes");
    exists "p" person (fun p -> holds "can close" [ p; c "o1" ]);
    holds "can close" [ c "ben"; c "o1" ];
  ]

(** Shown, but whether the opposite can be shown is a search that never ends. *)
let endless_denied =
  let p = Var (fresh "p" person) in
  {
    endless with
    rules =
      endless.rules
      @ [
          rule ~positive:false "not content if always in" "content" [ p ]
            [ if_ "always in" [ p ] ];
        ];
  }

(** Whether [q(d)] is also false turns on a "not" that may be being settled
    already, for the question itself: that is no circle. *)
let denied_through_not =
  let v n = Var (fresh n person) in
  let x = v "x" and y = v "y" and z = v "z" in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = List.map (fun n -> const n "person") [ "a"; "b"; "d" ];
        preds =
          [
            pred "q" [ person ];
            pred "p" [ person ];
            pred "b1" [ person ];
            pred "r" [ person; person ];
          ];
      };
    rules =
      [
        rule ~positive:false "r0" "q" [ z ]
          [ no (Holds (fact "p" [ x ])); no (Holds (fact "r" [ x; x ])) ];
        rule ~positive:false "r1" "r" [ y; y ]
          [ if_ "q" [ z ]; if_ "b1" [ c "b" ] ];
      ];
    constraints = [];
  }

let denied_through_not_known =
  knowing
    ~things:[ ("person", [ c "a"; c "b"; c "d" ]) ]
    [
      stated "p" [ c "d" ];
      stated "q" [ c "d" ];
      stated "r" [ c "a"; c "a" ];
      stated "r" [ c "a"; c "b" ];
    ]

(** Only [r(_, a)] can follow from something open, so [p(a)], which would need
    [r(a, b)], is still a "no"; and that is what shows [r(a, a)] false. *)
let unknown_in_part =
  let v n = Var (fresh n person) in
  let x = v "x" and y = v "y" and z = v "z" in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = List.map (fun n -> const n "person") [ "a"; "b" ];
        preds =
          [
            pred "o" [ person ];
            pred "p" [ person ];
            pred "s" [ person ];
            pred "r" [ person; person ];
          ];
      };
    rules =
      [
        rule "r0" "r" [ y; c "a" ] [ if_ "o" [ z ] ];
        rule "r2" "p" [ z ] [ if_ "r" [ z; x ]; if_ "s" [ x ] ];
        rule ~positive:false "r3" "r" [ y; z ] [ no (Holds (fact "p" [ y ])) ];
      ];
    constraints = [];
  }

let unknown_in_part_known =
  knowing
    ~things:[ ("person", [ c "a"; c "b" ]) ]
    ~open_preds:[ "o" ]
    [ stated "r" [ c "a"; c "a" ]; stated "s" [ c "b" ] ]

(** [q(a)] is shown false, though [q] is open: that settles [s(b)], and so shows
    [s(a)] false as well. [t(a)] leans on [s], which is shown false only later
    on. *)
let shown_false_though_open =
  let v n = Var (fresh n person) in
  let x = v "x" and y = v "y" and z = v "z" in
  let over_people name = pred name [ person ] in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = List.map (fun n -> const n "person") [ "a"; "b" ];
        preds = List.map over_people [ "b0"; "e"; "q"; "s"; "t"; "u" ];
      };
    rules =
      [
        rule "r0" "t" [ z ] [ if_ "s" [ y ] ];
        rule "r1" "s" [ z ] [ if_ "e" [ x ]; if_ "q" [ x ] ];
        rule ~positive:false "r2" "s" [ z ]
          [ no (Holds (fact "s" [ y ])); if_ "b0" [ z ] ];
        rule ~positive:false "r3" "q" [ y ] [ if_ "u" [ y ] ];
      ];
    constraints = [];
  }

let shown_false_though_open_known =
  knowing
    ~things:[ ("person", [ c "a"; c "b" ]) ]
    ~open_preds:[ "q" ]
    [
      stated "b0" [ c "a" ];
      stated "e" [ c "a" ];
      stated "u" [ c "a" ];
      stated "s" [ c "a" ];
    ]

(** Everything [s] is false by [r1], worked out only after [q] has asked: what
    is not known of [e] no longer matters. *)
let shown_false_late =
  let x = Var (fresh "x" person) and y = Var (fresh "y" person) in
  let over_people name = pred name [ person ] in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = List.map (fun n -> const n "person") [ "a"; "b" ];
        preds = List.map over_people [ "e"; "q"; "s"; "u" ];
      };
    rules =
      [
        rule "r0" "q" [ x ] [ if_ "s" [ y ] ];
        rule "r1" "s" [ x ] [ if_ "e" [ x ] ];
        rule ~positive:false "r2" "s" [ x ] [ no (Holds (fact "u" [ x ])) ];
      ];
    constraints = [];
  }

let shown_false_late_known =
  knowing ~things:[ ("person", [ c "a"; c "b" ]) ] ~open_preds:[ "e" ] []

(** [r(b, b)] is false too, by [r3], for want of [s(a)]. That [s(a)] is false
    turns on another "not" of [r], which could be shown by [r3] in turn: what is
    cut short inside that circle is not final outside it. *)
let denied_in_a_circle =
  let v n = Var (fresh n person) in
  let x = v "x" and y = v "y" and z = v "z" in
  let not_ p args = no (Holds (fact p args)) in
  let one name = pred name [ person ] in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = List.map (fun n -> const n "person") [ "a"; "b"; "d" ];
        preds = [ one "p"; one "s"; pred "r" [ person; person ] ];
      };
    rules =
      [
        rule ~positive:false "r0" "s" [ z ] [ not_ "r" [ x; y ]; if_ "p" [ y ] ];
        rule ~positive:false "r1" "s"
          [ c "d" ]
          [ no (Equal (c "a", z)); if_ "s" [ x ] ];
        rule "r2" "p" [ z ] [ not_ "s" [ x ] ];
        rule ~positive:false "r3" "r" [ y; y ]
          [ not_ "s" [ x ]; if_ "p" [ c "d" ] ];
        rule "r4" "s" [ y ] [ if_ "s" [ z ]; if_ "r" [ z; x ] ];
      ];
    constraints = [];
  }

let denied_in_a_circle_known =
  let a = c "a" and b = c "b" and d = c "d" in
  knowing
    ~things:[ ("person", [ a; b; d ]) ]
    [
      stated "p" [ a ];
      stated "r" [ b; b ];
      stated "r" [ d; b ];
      stated "s" [ a ];
      stated "s" [ d ];
    ]

(** [s(a)] is true by [r3], for want of [q(b)]. Whether [p(b)] is false goes
    round a circle, but through itself alone: that is settled, and it is not. *)
let circle_through_itself =
  let v n = Var (fresh n person) in
  let x = v "x" and y = v "y" and z = v "z" in
  let not_ p args = no (Holds (fact p args)) in
  let one name = pred name [ person ]
  and two name = pred name [ person; person ] in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = List.map (fun n -> const n "person") [ "a"; "b"; "d" ];
        preds =
          [ one "b0"; two "e"; one "o"; one "p"; one "q"; two "r"; one "s" ];
      };
    rules =
      [
        rule ~positive:false "r0" "p"
          [ c "b" ]
          [ if_ "o" [ z ]; if_ "q" [ z ]; not_ "e" [ z; x ] ];
        rule "r1" "p" [ z ] [ no (Equal (z, y)) ];
        rule "r3" "s" [ x ] [ yes (Equal (x, c "a")); not_ "q" [ c "b" ] ];
        rule ~positive:false "r4" "s" [ x ] [ if_ "r" [ y; z ] ];
        rule "r5" "q" [ x ]
          [ if_ "b0" [ c "b" ]; not_ "p" [ y ]; if_ "o" [ y ] ];
      ];
    constraints = [];
  }

let circle_through_itself_known =
  let a = c "a" and b = c "b" and d = c "d" in
  knowing
    ~things:[ ("person", [ a; b; d ]) ]
    ~open_preds:[ "o" ]
    [
      stated "b0" [ b ];
      stated "p" [ a ];
      stated "p" [ d ];
      stated "r" [ b; d ];
      stated "o" [ d ];
    ]

(** Each is false for want of the other: [p] by a rule, as [r] is not derivable;
    [r] as nothing shows [p]. *)
let each_for_want_of_the_other =
  let x = Var (fresh "x" person) in
  {
    signature =
      {
        sorts = [ "person" ];
        funcs = [ const "a" "person" ];
        preds =
          [ pred "p" [ person ]; pred "q" [ person ]; pred "r" [ person ] ];
      };
    rules =
      [
        rule ~positive:false "r0" "p" [ x ]
          [ no (Holds (fact "r" [ x ])); if_ "q" [ x ] ];
        rule "r1" "r" [ x ] [ if_ "p" [ x ] ];
      ];
    constraints = [];
  }

let each_for_want_of_the_other_known =
  knowing ~things:[ ("person", [ c "a" ]) ] [ stated "q" [ c "a" ] ]
