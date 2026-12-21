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

let ask m f =
  Printf.printf "\n%s\n" (Show.formula f);
  match Model.evaluate m f with
  | Ok v -> print_endline (Show.verdict v)
  | Error fs -> faults fs

let constraints m =
  List.iter
    (fun (n, v) -> Printf.printf "\nconstraint %S\n%s\n" n (Show.verdict v))
    (Model.constraints m)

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
  Printf.printf "\n%s\n" (Show.formula splits.such_that);
  faults (Check.query lists.signature splits);
  print_endline "(a query: answers need search, not yet built)";

  section "Found in review";
  ask (build sightings sightings_known) seen_before;
  List.iter
    (fun preds ->
      ask (build (unless_open preds) unless_known) (holds "zz" [ c "a" ]))
    [ unless_preds; List.rev unless_preds ];
  (* Open to the maintainer (status.md section 4, point 5): a contradiction in a
     part that does not decide the whole. *)
  ask
    (build work allowed_anyway)
    (Or
       [
         holds "finishes" [ c "ana"; c "o1" ];
         holds "may confirm" [ c "ana"; c "o1" ];
       ]);

  section "Faults";
  (match Model.build broken broken_known with
  | Ok _ -> print_endline "no faults"
  | Error fs -> faults fs);
  ask (build garden garden_known) (holds "dug" [ Var (fresh "b" bed) ])
