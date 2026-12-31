(** The sort checker: only well-sorted expressions with declared symbols are
    accepted (R1). Each fault names the part at fault. *)

open Logic

type fault = { at : string; says : string }

let show f = f.at ^ ": " ^ f.says

type ctx = { sg : signature; faults : fault list ref }

let fault c at says =
  let f = { at; says } in
  if not (List.mem f !(c.faults)) then c.faults := !(c.faults) @ [ f ]

let find_func sg n = List.find_opt (fun f -> f.fname = n) sg.funcs
let find_pred sg n = List.find_opt (fun p -> p.pname = n) sg.preds
let declared sg = function Named s -> List.mem s sg.sorts | Value _ -> true

let a_ s =
  match Show.sort s with
  | n when String.contains "aeiou" n.[0] -> "an " ^ n
  | n -> "a " ^ n

let twice names =
  let rec go seen = function
    | [] -> []
    | x :: rest ->
        if List.mem x seen && not (List.mem x (go [] rest)) then
          x :: go seen rest
        else go (x :: seen) rest
  in
  List.sort_uniq compare (go [] names)

let signature_in c =
  let sg = c.sg in
  List.iter
    (fun s ->
      fault c "the signature"
        (Printf.sprintf "the sort %S is declared twice." s))
    (twice sg.sorts);
  List.iter
    (fun s ->
      fault c "the signature"
        (Printf.sprintf "%S is declared twice as a function or constant." s))
    (twice (List.map (fun f -> f.fname) sg.funcs));
  List.iter
    (fun s ->
      let both =
        List.exists (fun p -> p.pname = s && p.worked_out) sg.preds
        && List.exists (fun p -> p.pname = s && not p.worked_out) sg.preds
      in
      fault c "the signature"
        (Printf.sprintf "the predicate %S is declared twice%s." s
           (if both then ", under \"facts\" and under \"worked out\"" else "")))
    (twice (List.map (fun p -> p.pname) sg.preds));
  let sort_ok at s =
    if not (declared sg s) then
      fault c at (Printf.sprintf "the sort %S is not declared." (Show.sort s))
  in
  List.iter
    (fun f ->
      let at = Printf.sprintf "%S" f.fname in
      List.iter (sort_ok at) (f.gives :: f.takes);
      match (f.gives, f.role) with
      | Value _, Constructor ->
          fault c at
            (Printf.sprintf
               "a constructor builds new things, and %s is built in. Make it a \
                function."
               (Show.sort f.gives))
      | _ -> ())
    sg.funcs;
  List.iter
    (fun p -> List.iter (sort_ok (Printf.sprintf "%S" p.pname)) p.over)
    sg.preds

let valid_date y m d =
  let leap = (y mod 4 = 0 && y mod 100 <> 0) || y mod 400 = 0 in
  let days =
    [| 31; (if leap then 29 else 28); 31; 30; 31; 30; 31; 31; 30; 31; 30; 31 |]
  in
  m >= 1 && m <= 12 && d >= 1 && d <= days.(m - 1)

(** So that no count of days goes past what a number can be. *)
let most_years = 1_000_000

(** Days that can be counted at once: some 2,700 years. *)
let most_days = 1_000_000

(** A term as its formula names it. *)
let shown binders t =
  Show.term ~names:(List.map (fun (b : binder) -> b.hint) binders) t

(** The sort of a term, with [binders] innermost first; [None] when it has a
    fault, which is reported. *)
let rec term c at binders t =
  match t with
  | Var v ->
      if declared c.sg v.sort then Some v.sort
      else (
        fault c at
          (Printf.sprintf "%s is of the sort %S, which is not declared." v.name
             (Show.sort v.sort));
        None)
  | Bound i -> (
      match List.nth_opt binders i with
      | Some b -> Some b.ranges_over
      | None ->
          fault c at "a bound variable stands outside any quantifier.";
          None)
  | Literal (Int_value _) -> Some (Value Int)
  | Literal (Text_value _) -> Some (Value Text)
  | Literal (Date_value { year; month; day } as v) ->
      if not (valid_date year month day) then
        fault c at (Printf.sprintf "%s is not a date." (Show.value v))
      else if abs year > most_years then
        fault c at
          (Printf.sprintf
             "%s is too far off: days are counted up to the year %d."
             (Show.value v) most_years);
      Some (Value Date)
  | Days (n, t) ->
      if abs n > most_days then
        fault c at
          (Printf.sprintf "%d days are more than can be counted: at most %d."
             (abs n) most_days);
      (match term c at binders t with
      | Some s when s <> Value Date ->
          fault c at
            (Printf.sprintf "%s is %s, and days are counted from a date."
               (shown binders t) (a_ s))
      | _ -> ());
      Some (Value Date)
  | Apply (f, ts) -> (
      match find_func c.sg f with
      | None ->
          fault c at
            (Printf.sprintf "%S is not a declared function or constant." f);
          List.iter (fun t -> ignore (term c at binders t)) ts;
          None
      | Some fn ->
          args c at binders (Printf.sprintf "%S" f) fn.takes ts;
          Some fn.gives)

and args c at binders what expected ts =
  if List.length ts <> List.length expected then
    fault c at
      (Printf.sprintf "%s takes %d, and is given %d." what
         (List.length expected) (List.length ts))
  else
    List.iteri
      (fun i (t, want) ->
        match term c at binders t with
        | Some s when s <> want ->
            fault c at
              (Printf.sprintf "%s is %s, where %s takes %s (place %d)."
                 (shown binders t) (a_ s) what (a_ want) (i + 1))
        | _ -> ())
      (List.combine ts expected)

let fact c at binders { pred; args = ts } =
  match find_pred c.sg pred with
  | None ->
      fault c at (Printf.sprintf "%S is not a declared predicate." pred);
      List.iter (fun t -> ignore (term c at binders t)) ts
  | Some p -> args c at binders (Printf.sprintf "%S" pred) p.over ts

let atom c at binders a =
  match a with
  | Holds f -> fact c at binders f
  | Equal (x, y) -> (
      match (term c at binders x, term c at binders y) with
      | Some sx, Some sy when sx <> sy ->
          fault c at
            (Printf.sprintf "%s is %s and %s is %s: they are never equal."
               (shown binders x) (a_ sx) (shown binders y) (a_ sy))
      | _ -> ())
  | Less (x, y) | At_most (x, y) -> (
      match (term c at binders x, term c at binders y) with
      | Some sx, Some sy when sx <> sy ->
          fault c at
            (Printf.sprintf "%s is %s and %s is %s: they cannot be compared."
               (shown binders x) (a_ sx) (shown binders y) (a_ sy))
      | Some (Value (Int | Date)), _ -> ()
      | Some s, _ ->
          fault c at
            (Printf.sprintf
               "only whole numbers and dates are in order, and %s is %s."
               (shown binders x) (a_ s))
      | None, _ -> ())

let rec formula_in c at binders f =
  match f with
  | Atom a -> atom c at binders a
  | Not g -> formula_in c at binders g
  | And gs | Or gs -> List.iter (formula_in c at binders) gs
  | Implies (a, b) | Iff (a, b) ->
      formula_in c at binders a;
      formula_in c at binders b
  | Forall (b, g) | Exists (b, g) ->
      if not (declared c.sg b.ranges_over) then
        fault c at
          (Printf.sprintf "%s ranges over %S, which is not a declared sort."
             b.hint (Show.sort b.ranges_over));
      formula_in c at (b :: binders) g

let run sg f =
  let c = { sg; faults = ref [] } in
  f c;
  !(c.faults)

let signature sg = run sg signature_in

(** A formula with no free variables. *)
let closed sg ~at f =
  run sg (fun c ->
      formula_in c at [] f;
      match free_vars f with
      | [] -> ()
      | vs ->
          fault c at
            (Printf.sprintf "%s %s free: a formula here says what it is about."
               (String.concat ", " (List.map (fun v -> v.name) vs))
               (if List.length vs = 1 then "is" else "are")))

let query sg (q : query) =
  run sg (fun c ->
      let at = "the query" in
      formula_in c at [] q.such_that;
      List.iter
        (fun v ->
          if not (List.exists (fun w -> w.id = v.id) q.find) then
            fault c at
              (Printf.sprintf "%s is free and not among what is to be found."
                 v.name))
        (free_vars q.such_that))

let theory (t : theory) =
  run t.signature (fun c ->
      signature_in c;
      List.iter
        (fun n ->
          fault c "the theory" (Printf.sprintf "two rules are named %S." n))
        (twice (List.map (fun r -> r.rule_name) t.rules));
      List.iter
        (fun n ->
          fault c "the theory"
            (Printf.sprintf "two constraints are named %S." n))
        (twice (List.map (fun k -> k.constraint_name) t.constraints));
      List.iter
        (fun p ->
          let shows (r : rule) =
            r.conclude.positive && r.conclude.about.pred = p.pname
          in
          if p.worked_out && not (List.exists shows t.rules) then
            fault c
              (Printf.sprintf "worked out %S" p.pname)
              "no rule shows it true, so it could never hold. Write a rule for \
               it, or list it under \"facts\" if it is to be stated.")
        t.signature.preds;
      List.iter
        (fun r ->
          let at = Printf.sprintf "rule %S" r.rule_name in
          fact c at [] r.conclude.about;
          List.iteri
            (fun i (k : condition) ->
              let at = Printf.sprintf "%s, condition %d" at (i + 1) in
              (match k.test with
              | Atom _ | Forall _ | Exists _ -> ()
              | _ ->
                  fault c at
                    "a condition is one fact or comparison, or a \"for every\" \
                     or \"for some\".");
              formula_in c at [] k.test)
            r.given)
        t.rules;
      List.iter
        (fun k ->
          c.faults :=
            !(c.faults)
            @ List.filter
                (fun f -> not (List.mem f !(c.faults)))
                (closed t.signature
                   ~at:(Printf.sprintf "constraint %S" k.constraint_name)
                   k.must_hold))
        t.constraints)

let rec constructed sg = function
  | Apply (f, ts) -> (
      match find_func sg f with
      | Some { role = Constructor; _ } -> List.for_all (constructed sg) ts
      | _ -> false)
  | Literal _ -> true
  | Var _ | Bound _ | Days _ -> false

let interpretation sg (k : Interpretation.t) =
  let worked_out p =
    match find_pred sg p with Some p -> p.worked_out | None -> false
  in
  run sg (fun c ->
      List.iter
        (fun s ->
          fault c "the interpretation"
            (Printf.sprintf "the %s are listed twice." s))
        (twice (List.map fst k.things));
      List.iter
        (fun (s, xs) ->
          let at = Printf.sprintf "the list of %s" s in
          if not (List.mem s sg.sorts) then
            fault c at (Printf.sprintf "%S is not a declared sort." s)
          else
            List.iter
              (fun x ->
                (match term c at [] x with
                | Some s' when s' <> Named s ->
                    fault c at
                      (Printf.sprintf "%s is %s, not %s." (Show.term x) (a_ s')
                         (a_ (Named s)))
                | _ -> ());
                if not (constructed sg x) then
                  fault c at
                    (Printf.sprintf
                       "%s is not built of constructors, so which thing it is \
                        cannot be told."
                       (Show.term x)))
              xs)
        k.things;
      let unlisted at t =
        (* A thing of a listed sort that is not in the list. *)
        match term { c with faults = ref [] } at [] t with
        | Some (Named s) when constructed sg t -> (
            match List.assoc_opt s k.things with
            | Some xs when not (List.mem t xs) ->
                fault c at
                  (Printf.sprintf "%s is not listed as %s." (Show.term t)
                     (a_ (Named s)))
            | _ -> ())
        | _ -> ()
      in
      List.iter
        (fun (st : Interpretation.stated) ->
          let at =
            Printf.sprintf "the stated fact %s" (Show.fact st.fact.about)
          in
          fact c at [] st.fact.about;
          if worked_out st.fact.about.pred then
            fault c at
              (Printf.sprintf
                 "%S is only worked out, by the rules of the theory, and is \
                  not stated. State what it follows from; or, if it may be \
                  stated too, list it in the theory under \"facts\"."
                 st.fact.about.pred);
          List.iter
            (fun t ->
              if not (ground t) then
                fault c at "a stated fact has no variables."
              else unlisted at t)
            st.fact.about.args)
        k.facts;
      List.iter
        (fun p ->
          fault c "the interpretation"
            (Printf.sprintf "%s is said twice." (Show.term p)))
        (twice
           (List.map
              (fun (v : Interpretation.function_value) ->
                Apply (v.func, v.args))
              k.values));
      List.iter
        (fun (v : Interpretation.function_value) ->
          let at =
            Printf.sprintf "the value of %s"
              (Show.term (Apply (v.func, v.args)))
          in
          match find_func sg v.func with
          | Some { role = Constructor; _ } ->
              fault c at
                (Printf.sprintf
                   "%S is a constructor: it builds a thing of its own and has \
                    no other value."
                   v.func)
          | None ->
              fault c at
                (Printf.sprintf "%S is not a declared function." v.func)
          | Some fn ->
              args c at [] (Printf.sprintf "%S" v.func) fn.takes v.args;
              (match term c at [] v.is with
              | Some s when s <> fn.gives ->
                  fault c at
                    (Printf.sprintf "%s is %s, and %S gives %s."
                       (Show.term v.is) (a_ s) v.func (a_ fn.gives))
              | _ -> ());
              List.iter
                (fun t ->
                  if not (ground t) then fault c at "a value has no variables.")
                (v.is :: v.args);
              unlisted at v.is)
        k.values;
      List.iter
        (fun s ->
          if not (List.mem s sg.sorts) then
            fault c "the interpretation"
              (Printf.sprintf "%S is marked open and is not a declared sort." s))
        k.open_sorts;
      List.iter
        (fun p ->
          if find_pred sg p = None then
            fault c "the interpretation"
              (Printf.sprintf
                 "%S is marked open and is not a declared predicate." p)
          else if worked_out p then
            fault c "the interpretation"
              (Printf.sprintf
                 "%S is marked open, and is only worked out: it holds where \
                  the rules show it, and nowhere else. Mark open what its \
                  rules read, where that is not all known."
                 p))
        k.open_preds)
