(** Search: answers to a query, by resolution over the stated facts and the
    rules (R7 to R9), driven by a strategy (L4).

    A goal is a formula to be shown true. An atom is resolved against stated
    facts and against the rules that conclude it, unifying (R6) its arguments
    with theirs. And, or, implies, if and only if and "for some" are taken
    apart. "Not", and "for every", are settled by a search of their own once
    their variables are bound: false where that search covered everything and
    knowledge is complete (L3, L7), unknown where it did not. A condition whose
    variables are never bound is tried for every listed thing of their sort, or
    else left unsettled.

    With [remember], each goal's answers are kept in a table, and the tables are
    filled again until none grows: a goal met again inside itself reads the
    answers found so far instead of running for ever.

    The search reads stated facts and rules, not the facts worked out by
    {!Model}, so that the two can be checked against each other. *)

open Logic
open Logic.Counted
module O = Outcome
module U = Unify
module Ids = Map.Make (Int)

(** {1 Goals and states} *)

type kind =
  | Form of formula  (** to be shown true *)
  | Negated of fact
      (** to be shown false, by a stated negative or a rule concluding "not" *)
  | Eval of var * string * term list
      (** the variable is the value of a [Function] symbol *)

type goal = { gid : int; kind : kind; depth : int }

(** How a goal was settled; read back into a derivation once a branch ends. *)
type just =
  | J_stated of Interpretation.stated
  | J_rule of string * (var * term) list * int list
      (** the rule's own variables, and the goals of its conditions *)
  | J_computed
  | J_parts of int list
  | J_instance of term * int
  | J_given of O.derivation  (** complete already: a table's, or a negation's *)

type node = { claim : formula; holds : bool; just : just }

type dispute = O.answer * O.answer
(** What shows a fact true, and what shows it false. *)

type state = {
  goals : goal list;
  s : U.subst;
  nodes : node Ids.t;
  rests : O.assumption list;
  depth : int;  (** rules applied one inside another, at the deepest *)
  unsure : O.unknown list;
      (** what this branch takes for granted that is not known: it matters only
          if nothing else in the branch fails *)
  over : dispute option;
      (** a fact both true and false that this branch leans on (L15) *)
}

(** {1 Tables} *)

type status = Complete | Filling of int  (** in the fixpoint numbered *)

(** How well a table's fact is settled, the least first: a way to it that is
    better settled takes the place of the others. *)
type standing = Leaning | Not_known of O.unknown list | Settled

type found = {
  inst : fact;
  how : O.derivation;
  on : O.assumption list;
  leans : dispute option;
  maybe : O.unknown list;
      (** why it is not known, if it is not: it is no answer, but nor is it a
          "no" *)
}

type table = {
  call : fact;
  sign : bool;  (** whether it holds the facts shown true, or false *)
  mutable found : found list;
  index : standing U.Keyed.t;  (** the facts of [found] *)
  mutable status : status;
  mutable t_unsettled : O.unknown list;
  mutable t_used : O.assumption list;
}

type decision =
  | Yes of O.answer
  | No of O.answer  (** its derivation shows the formula false *)
  | Both of dispute  (** it cannot be settled without a fact that is both *)
  | Undecided of O.unknown list
  | Later  (** the effort allowed for now was not enough *)

(** Whether something shows a fact so, whatever shows the opposite. *)
type told =
  | Told of O.answer
  | Not_told of O.unknown list * O.assumption list
      (** why it is not known, if so, or what it rests on that nothing does *)
  | In_circle
      (** it depends on another being looked for, which this is part of *)
  | Not_yet  (** the effort allowed for now was not enough *)
  | Gave_up of O.unknown list  (** it cannot be worked out, and why *)

type t = {
  m : Model.t;
  sg : signature;
  strategy : Strategy.t;
  pos_facts : (fact * Interpretation.stated) list;
  neg_facts : (fact * Interpretation.stated) list;
  steps : int ref;
  next_gid : int ref;
  tables : table list U.Keyed.t;
      (** of one goal: at most one complete, and one for each fixpoint *)
  order : table list ref;  (** those not complete, newest first *)
  current : int ref;  (** the fixpoint being worked out; 0 for none *)
  fixpoints : int ref;
  changed : bool ref;
  negating : formula list ref;  (** "not"s being settled, innermost first *)
  decisions : (formula * decision) list U.Keyed.t;
      (** "not"s settled for good, by their terms *)
  completions : int ref;  (** how many times tables were completed *)
  pending : bool ref;  (** some "not" of this fixpoint needs more effort *)
  effort : int ref;  (** steps a "not" is allowed for now *)
  deadline : int option ref;  (** when the outermost "not" gives up *)
  deniable : string list;  (** predicates that something could show false *)
  through : string list;
      (** predicates that depend on themselves by way of a "for every" or "for
          some" in a rule's conditions (L21) *)
  denied_in_turn : string list;
      (** predicates whose facts are shown false by way of others being shown
          false, and those in turn of these *)
  disputable : string list;
      (** predicates that something could show true, and something false *)
  telling : bool;
      (** finding only whether a fact is shown so, and not whether the opposite
          is too: a disputed fact counts as true where it is wanted true, and as
          false where it is wanted false *)
  aside : (table list U.Keyed.t * table list ref) option;
      (** the tables for that, kept apart *)
  told : told U.Keyed.t;  (** what it found *)
  being_told : (string * term list) list ref;
  denied : O.answer option U.Keyed.t;
      (** facts shown false, leaning on no dispute *)
  being_denied : (string * term list) list ref;
  unchecked : formula list ref;
      (** facts shown, whose opposite is still being looked for *)
}

exception Out_of_steps
exception Out_of_effort

type run = {
  mutable cut : bool;  (** a branch was cut at the depth limit *)
  mutable unsettled : O.unknown list;
  mutable used : O.assumption list;  (** sorts gone through thing by thing *)
  mutable disputes : dispute list;
      (** those that branches otherwise done lean on *)
}

let new_run () = { cut = false; unsettled = []; used = []; disputes = [] }
let union a b = List.sort_uniq compare (a @ b)

(** A reason with its variables numbered by their order: the same reason met
    again, with fresh variables, is no news. *)
let settled_names why =
  let number f =
    let _, left =
      List.fold_left
        (fun (i, acc) (v : var) -> (i - 1, (v, Var { v with id = i }) :: acc))
        (-1, []) (free_vars f)
    in
    substitute left f
  in
  match why with
  | O.Not_bound f -> O.Not_bound (number f)
  | Circular f -> Circular (number f)
  | Not_checked f -> Not_checked (number f)
  | w -> w

let lean run dispute = if run.disputes = [] then run.disputes <- [ dispute ]

let unsettle run why =
  run.unsettled <- union run.unsettled (List.map settled_names why)

let make ?(strategy = Strategy.default) (m : Model.t) =
  let facts positive =
    List.filter_map
      (fun (st : Interpretation.stated) ->
        if st.fact.positive <> positive then None
        else
          match List.map (Model.norm m) st.fact.about.args with
          | args -> Some ({ pred = st.fact.about.pred; args }, st)
          | exception _ -> None)
      m.known.facts
  in
  let shown positive =
    List.filter_map
      (fun (st : Interpretation.stated) ->
        if st.fact.positive = positive then Some st.fact.about.pred else None)
      m.known.facts
    @ List.filter_map
        (fun (r : rule) ->
          if r.conclude.positive = positive then Some r.conclude.about.pred
          else None)
        m.theory.rules
  in
  let false_ones = shown false in
  (* What a rule reads of the circle of rules that its conclusion belongs to:
     each predicate, and whether as true. *)
  let around (r : rule) =
    let head = (r.conclude.about.pred, r.conclude.positive) in
    let circle =
      Option.value ~default:[] (List.find_opt (List.mem head) m.strata)
    in
    List.map
      (fun (k : condition) ->
        (k, List.filter (fun read -> List.mem read circle) (reads (wants k))))
      r.given
  in
  let all_around = List.concat_map around m.theory.rules in
  let through =
    List.concat_map
      (fun ((k : condition), read) ->
        match k.test with Atom _ -> [] | _ -> List.map fst read)
      all_around
  in
  let denied_in_turn =
    List.concat_map
      (fun (_, read) ->
        List.filter_map (fun (p, so) -> if so then None else Some p) read)
      all_around
  in
  {
    m;
    sg = m.theory.signature;
    strategy;
    pos_facts = facts true;
    neg_facts = facts false;
    steps = ref 0;
    next_gid = ref 0;
    tables = U.Keyed.create 64;
    order = ref [];
    current = ref 0;
    fixpoints = ref 0;
    changed = ref false;
    negating = ref [];
    decisions = U.Keyed.create 64;
    completions = ref 0;
    pending = ref false;
    effort = ref 0;
    deadline = ref None;
    deniable = List.sort_uniq compare false_ones;
    through = List.sort_uniq compare through;
    denied_in_turn = List.sort_uniq compare denied_in_turn;
    denied = U.Keyed.create 16;
    being_denied = ref [];
    disputable =
      List.sort_uniq compare
        (List.filter (fun p -> List.mem p false_ones) (shown true));
    telling = false;
    aside = Some (U.Keyed.create 16, ref []);
    told = U.Keyed.create 16;
    being_told = ref [];
    unchecked = ref [];
  }

(** Whether tables are filled a round at a time, answers coming out between. *)
let in_rounds c = c.strategy.remember && c.strategy.order = Breadth_first

let is_circular = function O.Circular _ -> true | _ -> false

(** Whether something goes round a circle through what is being settled outside:
    a "not", or one of [outer]. Through itself alone, it is settled: nothing
    follows from a circle. *)
let circles_outside c (outer : (string * term list) list) why =
  let through = function
    | O.Circular f -> (
        List.exists (equal f) !(c.negating)
        ||
        match f with
        | Atom (Holds fa) ->
            let pred, args = U.variant fa in
            List.exists
              (fun (p, xs) -> xs = args && (p = pred || p = "not " ^ pred))
              outer
        | _ -> false)
    | _ -> false
  in
  List.exists through why

(** Whether what is found now is part of settling something else, so that a
    circle may be one only inside it. *)
let inside_another c =
  !(c.negating) <> [] || !(c.being_told) <> [] || !(c.being_denied) <> []

let finding_told c =
  match c.aside with
  | Some (tables, order) ->
      {
        c with
        tables;
        order;
        aside = None;
        telling = true;
        decisions = U.Keyed.create 16;
        (* A question of its own: the "not"s being settled outside are no circle
           here. *)
        negating = ref [];
      }
  | None -> c

let start root =
  {
    goals = [ root ];
    s = U.empty;
    nodes = Ids.empty;
    rests = [];
    depth = 0;
    unsure = [];
    over = None;
  }

(** Of two disputes, the first met. *)
let either a b = match a with Some _ -> a | None -> b

let tick c =
  incr c.steps;
  (match c.strategy.limits.steps with
  | Some n when !(c.steps) > n -> raise Out_of_steps
  | _ -> ());
  match !(c.deadline) with
  | Some n when !(c.steps) > n -> raise Out_of_effort
  | _ -> ()

let goal c depth kind =
  incr c.next_gid;
  { gid = !(c.next_gid); kind; depth }

let claim_of = function
  | Form f -> (f, true)
  | Negated fa -> (Atom (Holds fa), false)
  | Eval (v, f, args) -> (Atom (Equal (Apply (f, args), Var v)), true)

(** [g] settled by [just], and replaced in the goals by [news]. *)
let settle st g just news =
  let claim, holds = claim_of g.kind in
  {
    st with
    goals =
      List.concat_map (fun x -> if x.gid = g.gid then news else [ x ]) st.goals;
    nodes = Ids.add g.gid { claim; holds; just } st.nodes;
  }

(** {1 Derivations} *)

let rec map_derivation ~formula fn (d : O.derivation) : O.derivation =
  let map_derivation = map_derivation ~formula in
  {
    claim = formula d.claim;
    holds = d.holds;
    because =
      (match d.because with
      | By_rule r ->
          By_rule
            {
              r with
              bindings = List.map (fun (v, t) -> (v, fn t)) r.bindings;
              conditions = List.map (map_derivation fn) r.conditions;
            }
      | From_parts ds -> From_parts (List.map (map_derivation fn) ds)
      | Instance (x, d) -> Instance (fn x, map_derivation fn d)
      | Every_instance xs ->
          Every_instance
            (List.map (fun (x, d) -> (fn x, map_derivation fn d)) xs)
      | b -> b);
  }

let rec build st id : O.derivation =
  let n = Ids.find id st.nodes in
  let f = U.apply st.s in
  match n.just with
  | J_given d -> map_derivation ~formula:(U.apply_formula st.s) f d
  | j ->
      {
        claim = U.apply_formula st.s n.claim;
        holds = n.holds;
        because =
          (match j with
          | J_stated x -> Stated x
          | J_rule (rule, bs, ids) ->
              By_rule
                {
                  rule;
                  bindings = List.map (fun (v, t) -> (v, f t)) bs;
                  conditions = List.map (build st) ids;
                }
          | J_computed -> Computed
          | J_parts ids -> From_parts (List.map (build st) ids)
          | J_instance (x, id) -> Instance (f x, build st id)
          | J_given _ -> assert false);
      }

(** Variables left in an answer, named apart where two share a name. *)
let named_apart (find : var list) bindings derivation =
  let left = List.fold_left term_vars [] (List.map snd bindings) in
  let taken = ref (List.map (fun (v : var) -> v.name) find) in
  let ren =
    List.filter_map
      (fun (v : var) ->
        if not (List.mem v.name !taken) then (
          taken := v.name :: !taken;
          None)
        else
          let rec pick i =
            let n = v.name ^ string_of_int i in
            if List.mem n !taken then pick (i + 1) else n
          in
          let n = pick 2 in
          taken := n :: !taken;
          Some (v, Var { v with name = n }))
      left
  in
  let fn = substitute_term ren in
  ( List.map (fun (v, t) -> (v, fn t)) bindings,
    map_derivation ~formula:(substitute ren) fn derivation )

let answer_of st (root : goal) find : O.answer =
  let bindings, derivation =
    named_apart find (U.bindings st.s find) (build st root.gid)
  in
  { bindings; derivation; rests_on = st.rests }

(** {1 Terms} *)

let rec has_function c = function
  | Apply (f, ts) -> U.is_function c.sg f || List.exists (has_function c) ts
  | Days (_, t) -> has_function c t
  | _ -> false

let atom_terms = function
  | Holds f -> f.args
  | Equal (a, b) | Less (a, b) | At_most (a, b) -> [ a; b ]

(** A term with each [Function] symbol replaced by a fresh variable, and what
    each variable is to be the value of, innermost first. *)
let rec flatten c t =
  match t with
  | Apply (f, ts) ->
      let ts, evs = flatten_list c ts in
      if U.is_function c.sg f then
        let gives =
          match Check.find_func c.sg f with
          | Some fn -> fn.gives
          | None -> invalid_arg "Search.flatten"
        in
        let v = fresh f gives in
        (Var v, evs @ [ (v, f, ts) ])
      else (Apply (f, ts), evs)
  | Days (n, t) ->
      let t, evs = flatten c t in
      (Days (n, t), evs)
  | t -> (t, [])

and flatten_list c ts =
  let pairs = List.map (flatten c) ts in
  (List.map fst pairs, List.concat_map snd pairs)

let flatten_atom c a =
  match a with
  | Holds { pred; args } ->
      let args, evs = flatten_list c args in
      (Holds { pred; args }, evs)
  | Equal (x, y) | Less (x, y) | At_most (x, y) -> (
      let x, e1 = flatten c x and y, e2 = flatten c y in
      let evs = e1 @ e2 in
      match a with
      | Equal _ -> (Equal (x, y), evs)
      | Less _ -> (Less (x, y), evs)
      | _ -> (At_most (x, y), evs))

let variant = U.variant
let rename_apart = U.rename_apart

(** {1 Expanding a goal} *)

(** A negation settled by a search of its own, once it is closed: of an atom, or
    of "for some". Any other is taken apart, as in [push_not]. *)
let waits = function Atom _ | Exists _ -> true | _ -> false

(** "Not" moved one step inward. Each step holds in three-valued logic as in
    two-valued. *)
let push_not = function
  | Not g -> g
  | And gs -> Or (List.map (fun g -> Not g) gs)
  | Or gs -> And (List.map (fun g -> Not g) gs)
  | Implies (a, b) -> And [ a; Not b ]
  | Iff (a, b) -> Or [ And [ a; Not b ]; And [ Not a; b ] ]
  | Forall (b, g) -> Exists (b, Not g)
  | f -> Not f

let ground_in s t = ground (U.apply s t)

let ready c st g =
  match g.kind with
  | Form (Atom a) when List.exists (has_function c) (atom_terms a) -> true
  | Form (Atom (Less (a, b) | At_most (a, b))) ->
      ground_in st.s a && ground_in st.s b
  | Form (Not f) when not (waits f) -> true
  | Form (Not f) | Form (Forall _ as f) ->
      free_vars (U.apply_formula st.s f) = []
  | Eval (_, _, args) -> List.for_all (ground_in st.s) args
  | _ -> true

let over cap depth = match cap with Some k -> depth > k | None -> false

(** A step of a search, before it is read back as answers. *)
type sstep =
  | S_answer of state * (unit -> sstep)
  | S_end of O.ending * O.assumption list * dispute list

let open_pred c p = List.mem p c.m.known.open_preds

(** A variable in the goals whose sort is listed, one listed in full first. *)
let listed_in c st =
  let vars =
    List.fold_left
      (fun acc g ->
        let ts =
          match g.kind with
          | Eval (_, _, args) -> List.map (U.apply st.s) args
          | k -> terms_of (U.apply_formula st.s (fst (claim_of k)))
        in
        List.fold_left term_vars acc ts)
      [] st.goals
  in
  let listed (v : var) =
    match v.sort with
    | Named s -> List.mem_assoc s c.m.known.things
    | Value _ -> false
  in
  let complete (v : var) =
    match v.sort with
    | Named s -> not (List.mem s c.m.known.open_sorts)
    | Value _ -> false
  in
  let vars = List.filter listed vars in
  match List.find_opt complete vars with
  | Some v -> Some v
  | None -> List.nth_opt vars 0

(** What a table is kept under. *)
let table_key (fa : fact) ~positive =
  let pred, args = variant fa in
  ((if positive then pred else "not " ^ pred), args)

(** States after resolving [fa], the atom of [g], with stated facts and with
    rules, positive or negative. *)
let rec resolve c run ~cap st g (fa : fact) ~positive =
  let facts =
    List.filter_map
      (fun ((h : fact), stated) ->
        if h.pred <> fa.pred then None
        else
          match U.unify_all c.sg st.s fa.args h.args with
          | Ok s -> Some (settle { st with s } g (J_stated stated) [])
          | Error _ -> None)
      (if positive then c.pos_facts else c.neg_facts)
  in
  let rules =
    List.filter
      (fun (r : rule) ->
        r.conclude.positive = positive && r.conclude.about.pred = fa.pred)
      c.m.theory.rules
  in
  let deeper = g.depth + 1 in
  let by_rules =
    if rules = [] then []
    else if over cap deeper then (
      run.cut <- true;
      [])
    else
      List.filter_map
        (fun (r : rule) ->
          let ren = rename_apart (rule_vars r) in
          let head, evs =
            flatten_list c
              (List.map (substitute_term ren) r.conclude.about.args)
          in
          match U.unify_all c.sg st.s fa.args head with
          | Error _ -> None
          | Ok s ->
              let news =
                List.map
                  (fun (v, f, args) -> goal c deeper (Eval (v, f, args)))
                  evs
                @ List.map
                    (fun k -> goal c deeper (Form (substitute ren (wants k))))
                    r.given
              in
              Some
                (settle
                   { st with s; depth = max st.depth deeper }
                   g
                   (J_rule (r.rule_name, ren, List.map (fun x -> x.gid) news))
                   news))
        rules
  in
  facts @ by_rules

(** States after reading the table of [fa]. *)
and from_table c run st g (fa : fact) ~positive =
  let t = complete c (U.apply_fact st.s fa) ~positive in
  run.used <- union run.used t.t_used;
  (if t.t_unsettled = [] then [] else [ granting st g t.t_unsettled ])
  @ List.filter_map
      (fun { inst; how = d; on = rests; leans; maybe } ->
        tick c;
        let ren = rename_apart (List.fold_left term_vars [] inst.args) in
        let args = List.map (substitute_term ren) inst.args in
        match U.unify_all c.sg st.s fa.args args with
        | Error _ -> None
        | Ok s ->
            Some
              (settle
                 {
                   st with
                   s;
                   rests = union st.rests rests;
                   over = either st.over leans;
                   unsure = union st.unsure maybe;
                 }
                 g
                 (J_given
                    (if ren = [] then d
                     else
                       map_derivation ~formula:(substitute ren)
                         (substitute_term ren) d))
                 []))
      t.found

(** The table of [fa], complete unless this fixpoint is filling it. *)
and complete c (fa : fact) ~positive =
  let key = table_key fa ~positive in
  let known = Option.value ~default:[] (U.Keyed.find_opt c.tables key) in
  let being_filled k t = t.status = Filling k in
  match
    ( List.find_opt (fun t -> t.status = Complete) known,
      List.find_opt (being_filled !(c.current)) known )
  with
  | Some t, _ | None, Some t -> t
  | None, None ->
      (* A table that another fixpoint is filling is left to it, and filled
         apart: a real circle comes back to the same "not". *)
      let t =
        {
          call = fa;
          sign = positive;
          found = [];
          index = U.Keyed.create 16;
          status = Filling !(c.current);
          t_unsettled = [];
          t_used = [];
        }
      in
      U.Keyed.replace c.tables key (t :: known);
      c.order := t :: !(c.order);
      if !(c.current) <> 0 then (
        c.changed := true;
        t)
      else (
        incr c.fixpoints;
        let k = !(c.fixpoints) in
        t.status <- Filling k;
        within_fixpoint c k (fun () -> while fill_round c k do () done);
        completed c k;
        t)

(** Runs [fn] with [k] as the fixpoint being worked out. *)
and within_fixpoint : 'a. t -> int -> (unit -> 'a) -> 'a =
 fun c k fn ->
  let current = !(c.current)
  and changed = !(c.changed)
  and pending = !(c.pending) in
  c.current := k;
  c.changed := false;
  c.pending := false;
  Fun.protect
    ~finally:(fun () ->
      c.current := current;
      c.changed := changed;
      c.pending := pending)
    fn

(** Fills every table of fixpoint [k] once from the tables as they stand. Gives
    whether anything changed. *)
and fill_round c k =
  c.changed := false;
  List.iter
    (fun t -> if t.status = Filling k then fill c t)
    (List.rev !(c.order));
  !(c.changed)

and forget c drop =
  let gone, kept = List.partition drop !(c.order) in
  c.order := kept;
  List.iter
    (fun t ->
      let key = table_key t.call ~positive:t.sign in
      let left =
        List.filter
          (fun u -> u != t)
          (Option.value ~default:[] (U.Keyed.find_opt c.tables key))
      in
      if left = [] then U.Keyed.remove c.tables key
      else U.Keyed.replace c.tables key left)
    gone

(** The tables of fixpoint [k] are complete. One left unsettled by a circle
    through the "not"s being settled is so only inside them, and is not kept. *)
and completed c k =
  let circular t =
    inside_another c
    && List.exists is_circular
         (t.t_unsettled @ List.concat_map (fun (f : found) -> f.maybe) t.found)
  in
  forget c (fun t -> t.status = Filling k && circular t);
  let mine, others =
    List.partition (fun t -> t.status = Filling k) !(c.order)
  in
  List.iter (fun t -> t.status <- Complete) mine;
  c.order := others;
  if mine <> [] then incr c.completions

(** One pass over the clauses of [t]'s call, the goals inside read from the
    tables as they stand. *)
and fill c t =
  let kind = if t.sign then Form (Atom (Holds t.call)) else Negated t.call in
  let root = goal c 0 kind in
  let st0 = start root in
  let run = new_run () in
  let children = resolve c run ~cap:None st0 root t.call ~positive:t.sign in
  let run', next = explore c ~unsure:true ~breadth:false ~cap:None children in
  let add st =
    let inst = U.apply_fact st.s t.call in
    let key = variant inst in
    let before = U.Keyed.find_opt t.index key in
    let now =
      match (before, st.unsure, st.over) with
      | _, [], None -> Settled
      | Some (Not_known w), (_ :: _ as why), _ -> Not_known (union w why)
      | _, (_ :: _ as why), _ -> Not_known (union [] why)
      | _, [], Some _ -> Leaning
    in
    let better =
      match (before, now) with
      | None, _ -> true
      | Some Settled, _ | Some _, Leaning -> false
      | Some (Not_known w), Not_known w' ->
          List.exists (fun x -> not (List.mem x w)) w'
      | Some _, _ -> true
    in
    if better then (
      U.Keyed.replace t.index key now;
      let others =
        if before = None then t.found
        else List.filter (fun (f : found) -> variant f.inst <> key) t.found
      in
      t.found <-
        others
        @ [
            {
              inst;
              how = build st root.gid;
              on = st.rests;
              leans = st.over;
              maybe = (match now with Not_known w -> w | _ -> []);
            };
          ];
      c.changed := true)
  in
  let rec keep st =
    let fa = U.apply_fact st.s t.call in
    let sure = st.unsure = [] && st.over = None in
    (* Not known only until a "not" being settled outside is: to drop it would
       hide the circle. *)
    let circular = inside_another c && List.exists is_circular st.unsure in
    (* Shown false, it may still be true as well, where that is what could not
       be worked out. *)
    let unworked = List.exists O.of_method st.unsure in
    if
      (not t.sign) || sure || circular || unworked
      || not (List.mem fa.pred c.deniable)
    then add st
    else if List.for_all ground fa.args then
      match denied c run fa with
      | Ok () -> ()
      | Error why -> add { st with unsure = union st.unsure why }
    else if listed_in c { st with goals = [ root ] } <> None then
      (* Some of these may be shown false, so each is looked at. *)
      List.iter keep (enumerate c run st ~over:[ root ])
    else add st
  in
  let rec drain () =
    match next () with
    | None -> ()
    | Some st ->
        keep st;
        drain ()
  in
  drain ();
  let why = union run.unsettled run'.unsettled in
  if List.exists (fun w -> not (List.mem w t.t_unsettled)) why then (
    t.t_unsettled <- union t.t_unsettled why;
    c.changed := true);
  let own =
    if (not t.sign) || open_pred c t.call.pred then []
    else [ O.Complete_pred t.call.pred ]
  in
  let used = union (own @ run.used) run'.used in
  if List.exists (fun w -> not (List.mem w t.t_used)) used then (
    t.t_used <- union t.t_used used;
    c.changed := true)

(** The states that follow from the first goal that is ready. *)
and expand c run ~cap st : state list =
  (* An open predicate is read last: where another condition fails, what is not
     known of it cannot matter (L12). *)
  let is_open g =
    match g.kind with Form (Atom (Holds f)) -> open_pred c f.pred | _ -> false
  in
  let can = List.filter (ready c st) st.goals in
  let first =
    match List.find_opt (fun g -> not (is_open g)) can with
    | Some g -> Some g
    | None ->
        (* Trying the listed things that another condition waits for may rule the
           branch out as well. *)
        let waiting = List.filter (fun g -> not (is_open g)) st.goals in
        if listed_in c { st with goals = waiting } <> None then None
        else List.nth_opt can 0
  in
  match first with
  | None ->
      let waiting = List.filter (fun g -> not (is_open g)) st.goals in
      enumerate c run st ~over:(if waiting = [] then st.goals else waiting)
  | Some g -> (
      match g.kind with
      | Form (Atom a) when List.exists (has_function c) (atom_terms a) ->
          let a', evs = flatten_atom c a in
          let news =
            List.map
              (fun (v, f, args) -> goal c g.depth (Eval (v, f, args)))
              evs
            @ [ goal c g.depth (Form (Atom a')) ]
          in
          [ settle st g (J_parts (List.map (fun x -> x.gid) news)) news ]
      | Form (Atom (Holds fa)) ->
          let known =
            if c.strategy.remember then from_table c run st g fa ~positive:true
            else resolve c run ~cap st g fa ~positive:true
          in
          if open_pred c fa.pred then
            let fa = U.apply_fact st.s fa in
            let nameless = List.fold_left term_vars [] fa.args <> [] in
            if
              nameless
              && List.mem fa.pred c.deniable
              && listed_in c { st with goals = [ g ] } <> None
            then
              (* Some of these may be shown false, so each is looked at. *)
              enumerate c run st ~over:[ g ]
            else
              known
              @
              match denied c run fa with
              | Ok () -> []
              | Error why -> [ granting st g (O.Open_pred fa.pred :: why) ]
          else (
            run.used <- union run.used [ O.Complete_pred fa.pred ];
            known)
      | Form (Atom (Equal (a, b))) -> (
          match U.unify c.sg st.s a b with
          | Ok s -> [ settle { st with s } g J_computed [] ]
          | Error _ -> [])
      | Form (Atom ((Less (a, b) | At_most (a, b)) as at)) ->
          let k = Model.compare_values (U.apply st.s a) (U.apply st.s b) in
          let holds = match at with Less _ -> k < 0 | _ -> k <= 0 in
          if holds then [ settle st g J_computed [] ] else []
      | Eval (v, f, args) -> (
          let args = List.map (U.apply st.s) args in
          let value =
            List.find_map
              (fun (fv : Interpretation.function_value) ->
                if fv.func <> f then None
                else
                  match
                    (List.map (Model.norm c.m) fv.args, Model.norm c.m fv.is)
                  with
                  | xs, x when xs = args -> Some x
                  | _ -> None
                  | exception _ -> None)
              c.m.known.values
          in
          match value with
          | None ->
              unsettle run [ O.No_value (Apply (f, args)) ];
              []
          | Some x -> (
              match U.unify c.sg st.s (Var v) x with
              | Ok s -> [ settle { st with s } g J_computed [] ]
              | Error _ -> []))
      | Form (Not f) when not (waits f) ->
          let child = goal c g.depth (Form (push_not f)) in
          [ settle st g (J_parts [ child.gid ]) [ child ] ]
      | Form (Not (Atom (Holds fa))) when in_turn c fa ->
          not_so c run st g (U.apply_fact st.s fa)
      | Form (Not f) -> (
          let f = U.apply_formula st.s f in
          let shown_false =
            match f with
            | Atom (Holds fa) when c.telling -> (
                match told c fa ~positive:false with
                | Told a -> Some (No a)
                | Not_told _ -> None
                | In_circle -> (
                    match decide c f with
                    | (No _ | Later) as d -> Some d
                    | _ -> Some (Undecided [ O.Circular f ]))
                | Not_yet -> Some Later
                | Gave_up why -> Some (Undecided why))
            | _ -> None
          in
          match (shown_false, f) with
          | None, Exists (b, body) when gone_through c f ->
              List.map
                (fun st ->
                  match (Ids.find g.gid st.nodes).just with
                  | J_given d when d.because <> O.Not_derivable ->
                      let part = { d with claim = Forall (b, Not body) } in
                      let just =
                        J_given
                          {
                            claim = Not f;
                            holds = true;
                            because = From_parts [ part ];
                          }
                      in
                      settle st g just []
                  | _ -> st)
                (each_in_turn c run ~cap st g b (Not body))
          | _ -> (
              match
                match shown_false with Some d -> d | None -> decide c f
              with
              | No a ->
                  [
                    settle
                      { st with rests = union st.rests a.rests_on }
                      g
                      (J_given
                         {
                           claim = Not f;
                           holds = true;
                           because = From_parts [ a.derivation ];
                         })
                      [];
                  ]
              | Yes a ->
                  (* This branch fails because of [a], so a "no" rests on what [a]
                 does. *)
                  run.used <- union run.used a.rests_on;
                  []
              | Undecided why -> [ granting st g why ]
              | Both dispute -> [ leaning st g dispute ]
              | Later ->
                  c.pending := true;
                  []))
      | Form (Forall _ as f) when gone_through c f -> (
          match U.apply_formula st.s f with
          | Forall (b, body) -> each_in_turn c run ~cap st g b body
          | _ -> assert false)
      | Form (Forall (b, body) as f) -> (
          let f = U.apply_formula st.s f in
          let body = match f with Forall (_, body) -> body | _ -> body in
          match decide c (Exists (b, Not body)) with
          | No a ->
              [
                settle
                  { st with rests = union st.rests a.rests_on }
                  g
                  (J_given
                     {
                       claim = f;
                       holds = true;
                       because = From_parts [ a.derivation ];
                     })
                  [];
              ]
          | Yes a ->
              (* This branch fails because of [a], so a "no" rests on what [a]
                 does. *)
              run.used <- union run.used a.rests_on;
              []
          | Undecided why -> [ granting st g why ]
          | Both dispute -> [ leaning st g dispute ]
          | Later ->
              c.pending := true;
              [])
      | Form (And fs) ->
          let news = List.map (fun f -> goal c g.depth (Form f)) fs in
          [ settle st g (J_parts (List.map (fun x -> x.gid) news)) news ]
      | Form (Or fs) -> List.map (branch c st g) fs
      | Form (Implies (a, b)) -> List.map (branch c st g) [ Not a; b ]
      | Form (Iff (a, b)) ->
          List.map (branch c st g) [ And [ a; b ]; And [ Not a; Not b ] ]
      | Form (Exists (b, body)) ->
          let x = Var (fresh b.hint b.ranges_over) in
          let child = goal c g.depth (Form (instantiate x body)) in
          [ settle st g (J_instance (x, child.gid)) [ child ] ]
      | Negated fa when in_turn c fa -> from_table c run st g fa ~positive:false
      | Negated fa -> resolve c run ~cap st g fa ~positive:false)

(** Whether what shows [fa] false may go by way of showing others false, and
    round again: that is worked out in tables, as facts shown true are, and not
    each by a search inside another. *)
and in_turn c (fa : fact) =
  c.strategy.remember
  && List.mem fa.pred c.denied_in_turn
  && not (List.exists (has_function c) fa.args)

(** [g], "not" [fa]: by what shows it false, from its table as it stands, or
    because nothing shows it true. *)
and not_so c run st g (fa : fact) =
  let f = Atom (Holds fa) in
  let so st d =
    let because = O.From_parts [ d ] in
    settle st g (J_given { claim = Not f; holds = true; because }) []
  in
  let shown =
    List.map
      (fun st ->
        match (Ids.find g.gid st.nodes).just with
        | J_given ({ because = By_rule _ | Stated _; _ } as d) -> so st d
        | _ -> st)
      (from_table c run st g fa ~positive:false)
  in
  let nothing_shows_it rests =
    let because = O.Not_derivable in
    [
      so
        { st with rests = union st.rests rests }
        { claim = f; holds = false; because };
    ]
  in
  let unknown why = granting st g why :: shown in
  let later () =
    c.pending := true;
    shown
  in
  (* Shown true, only what may be false as well is left. *)
  let fails (a : O.answer) =
    run.used <- union run.used a.rests_on;
    List.filter (fun st -> List.exists O.of_method st.unsure) shown
  in
  match
    List.find_opt (fun x -> x.unsure = st.unsure && x.over = st.over) shown
  with
  | Some st -> [ st ]
  | None when c.telling -> (
      match told c fa ~positive:true with
      | Told a -> fails a
      | Not_told ([], rests) -> nothing_shows_it rests
      | Not_told (why, _) | Gave_up why -> unknown why
      | In_circle -> unknown [ O.Circular f ]
      | Not_yet -> later ())
  | None -> (
      match decide ~explicit:false c f with
      | Yes a -> fails a
      | No a -> nothing_shows_it a.rests_on
      | Undecided why -> unknown why
      | Both dispute -> leaning st g dispute :: shown
      | Later -> later ())

(** Whether "for every" is to be gone through, thing by thing, and not settled
    by looking for one of which it is not so: where a rule leads back to it,
    that would be to ask a "not" of what is still being worked out; and where
    only what can be shown is looked for, one of which it is not so may be one
    of which it is so too. *)
and gone_through c f =
  c.telling
  || c.strategy.remember
     && List.exists (fun (p, _) -> List.mem p c.through) (reads f)

(** [g], "for every", settled from the tables as they stand for each thing in
    turn. *)
and each_in_turn c run ~cap st g b body =
  let claim, _ = claim_of g.kind in
  let claim = U.apply_formula st.s claim in
  let over things rests gaps =
    let rec go done_ rests why leans = function
      | [] ->
          if why <> [] then [ granting st g why ]
          else if leans <> None then [ leaning st g (Option.get leans) ]
          else
            let because = O.Every_instance (List.rev done_) in
            [
              settle
                { st with rests = union st.rests rests }
                g
                (J_given { claim; holds = true; because })
                [];
            ]
      | x :: rest -> (
          match once c run ~cap g.depth (instantiate x body) with
          | Yes a ->
              go
                ((x, a.derivation) :: done_)
                (union rests a.rests_on) why leans rest
          | Undecided more -> go done_ rests (union why more) leans rest
          | Both dispute ->
              go done_ rests why (either leans (Some dispute)) rest
          | No _ | Later -> [])
    in
    go [] rests gaps None things
  in
  match b.ranges_over with
  | Named s when List.mem_assoc s c.m.known.things ->
      let things = List.assoc s c.m.known.things in
      if List.mem s c.m.known.open_sorts then over things [] [ O.Open_sort s ]
      else over things [ O.Complete_sort s ] []
  | _ when c.telling -> (
      (* Those of which it can be shown not to be so; of the others it is so. *)
      match nested c (fun () -> every_example c b (Not body)) with
      | Some (xs, rests, why) -> over xs rests why
      | None ->
          c.pending := true;
          [])
  | _ -> (
      match decide c (Exists (b, Not body)) with
      | No a ->
          let because = O.From_parts [ a.derivation ] in
          [
            settle
              { st with rests = union st.rests a.rests_on }
              g
              (J_given { claim; holds = true; because })
              [];
          ]
      | Yes a ->
          run.used <- union run.used a.rests_on;
          []
      | Undecided why -> [ granting st g why ]
      | Both dispute -> [ leaning st g dispute ]
      | Later ->
          c.pending := true;
          [])

(** A closed formula, settled from the tables as they stand by the first way
    found: [No], with nothing to show for it, if there is none yet. *)
and once c run ~cap depth f : decision =
  let root = goal c depth (Form f) in
  let within, next =
    explore c ~unsure:true ~breadth:false ~cap [ { (start root) with depth } ]
  in
  let rec go why leans =
    match next () with
    | Some st when st.unsure = [] && st.over = None ->
        Yes (answer_of st root [])
    | Some st -> go (union why st.unsure) (either leans st.over)
    | None -> (
        run.used <- union run.used within.used;
        run.cut <- run.cut || within.cut;
        match (union why within.unsettled, leans) with
        | [], None ->
            let because = O.Not_derivable in
            let derivation = { O.claim = f; holds = false; because } in
            No { bindings = []; derivation; rests_on = within.used }
        | [], Some dispute -> Both dispute
        | why, _ -> Undecided why)
  in
  go [] None

(** Every example of "for some" that can be found, by a search of its own, with
    what it rests on that there are no others, or why there may be. *)
and every_example c b body =
  let current = !(c.current) in
  c.current := 0;
  Fun.protect
    ~finally:(fun () -> c.current := current)
    (fun () ->
      let v = fresh b.hint b.ranges_over in
      let root = goal c 0 (Form (instantiate (Var v) body)) in
      let limits = { c.strategy.limits with answers = None } in
      let all = { c with strategy = { c.strategy with limits } } in
      let rec go xs next =
        let ending used why = (List.sort_uniq compare xs, used, why) in
        match next () with
        | S_answer (st, next) ->
            (* A variable left in it stands for anything: one thing will do. *)
            let any (w : var) =
              Option.map (fun t -> (w, t)) (Model.some_thing c.m w.sort)
            in
            let x = U.apply st.s (Var v) in
            let x = substitute_term (List.filter_map any (term_vars [] x)) x in
            if ground x then go (x :: xs) next
            else ending [] [ O.Not_bound (Exists (b, body)) ]
        | S_end ((Searched_everything | Contradicted _), used, _) ->
            ending used []
        | S_end (Unsettled why, used, _) -> ending used why
        | S_end (Stopped l, used, _) -> ending used [ O.Search_stopped l ]
      in
      go [] (stream all [ start root ]))

(** [g] taken for granted, though it is not known. *)
and granting st g why =
  let claim, holds = claim_of g.kind in
  settle
    { st with unsure = union st.unsure (List.map settled_names why) }
    g
    (J_given { claim; holds; because = Not_derivable })
    []

(** [g] taken as settled, though only by a dispute. What it is settled by is
    never shown: the dispute is. *)
and leaning st g dispute =
  let claim, holds = claim_of g.kind in
  settle
    { st with over = either st.over (Some dispute) }
    g
    (J_given { claim; holds; because = Not_derivable })
    []

(** A branch that ends, once the facts it uses are checked: where the opposite
    of one can be shown too, it leans on a dispute. [None] where that is not
    settled. *)
and audit c run st =
  if c.telling || c.disputable = [] then Some st
  else
    let check id (n : node) kept =
      match (kept, n.claim, n.just) with
      | None, _, _ -> None
      | Some _, Atom (Holds fa), (J_stated _ | J_rule _)
        when List.mem fa.pred c.disputable -> (
          let fa = U.apply_fact st.s fa in
          let claim = Atom (Holds fa) in
          let checked () =
            c.unchecked :=
              List.filter (fun f -> not (equal f claim)) !(c.unchecked)
          in
          match told c fa ~positive:(not n.holds) with
          | Not_told _ | In_circle ->
              checked ();
              kept
          | Told _ when List.fold_left term_vars [] fa.args <> [] ->
              unsettle run [ O.Not_checked claim ];
              None
          | Told a ->
              checked ();
              let own =
                {
                  O.bindings = [];
                  derivation = build st id;
                  rests_on = st.rests;
                }
              in
              let dispute = if n.holds then (own, a) else (a, own) in
              Option.map
                (fun kept ->
                  if st.over <> None then kept
                  else { kept with over = either kept.over (Some dispute) })
                kept
          | Not_yet ->
              c.pending := true;
              if not (List.exists (equal claim) !(c.unchecked)) then
                c.unchecked := claim :: !(c.unchecked);
              None
          | Gave_up why ->
              unsettle run (why @ [ O.Not_checked claim ]);
              None)
      | _ -> kept
    in
    Ids.fold check st.nodes (Some st)

(** Whether something shows [fa] so. *)
and told c (fa : fact) ~positive =
  let pred, args = variant fa in
  let key = ((if positive then "" else "not ") ^ pred, args) in
  match U.Keyed.find_opt c.told key with
  | Some found -> found
  | None -> (
      if List.mem key !(c.being_told) then In_circle
      else
        let c = finding_told c in
        let kind = if positive then Form (Atom (Holds fa)) else Negated fa in
        let outer = !(c.being_told) in
        c.being_told := key :: outer;
        let found =
          Fun.protect
            ~finally:(fun () -> c.being_told := outer)
            (fun () -> nested c (fun () -> first c kind))
        in
        match found with
        | None -> Not_yet
        | Some (Ok a) ->
            U.Keyed.replace c.told key (Told a);
            Told a
        | Some (Error (O.Stopped l, _, _)) -> Gave_up [ O.Search_stopped l ]
        | Some (Error (O.Unsettled why, _, _)) when circles_outside c outer why
          ->
            In_circle
        | Some (Error (ending, used, _)) ->
            let why = match ending with O.Unsettled why -> why | _ -> [] in
            let found =
              match List.filter O.of_method why with
              | [] -> Not_told (why, used)
              | why -> Gave_up why
            in
            U.Keyed.replace c.told key found;
            found)

(** Whether [fa], which is not known or leans on a dispute, is all the same
    shown false, and so false. [Error] with what else makes it not known if not:
    that it depends on another being looked for. Where it is still being looked
    for, it is taken not to be, and [pending]. *)
and denied c run (fa : fact) =
  let because (a : O.answer) =
    run.used <- union run.used a.rests_on;
    Ok ()
  in
  let later () =
    c.pending := true;
    Error []
  in
  let circle = Error [ O.Circular (Atom (Holds fa)) ] in
  if not (List.mem fa.pred c.deniable && List.for_all ground fa.args) then
    Error []
  else
    match told c fa ~positive:false with
    | Not_told _ | Gave_up _ -> Error []
    | In_circle -> circle
    | Not_yet -> later ()
    | Told a when c.telling -> because a
    | Told _ -> (
        let key = variant fa in
        match U.Keyed.find_opt c.denied key with
        | Some found -> Option.fold ~none:(Error []) ~some:because found
        | None when List.mem key !(c.being_denied) -> circle
        | None -> (
            let outer = !(c.being_denied) in
            c.being_denied := key :: outer;
            match
              Fun.protect
                ~finally:(fun () -> c.being_denied := outer)
                (fun () -> nested c (fun () -> first c (Negated fa)))
            with
            | None -> later ()
            | Some (Ok a) ->
                U.Keyed.replace c.denied key (Some a);
                because a
            | Some (Error (O.Stopped _, _, _)) -> Error []
            | Some (Error (O.Unsettled why, _, _))
              when circles_outside c outer why ->
                circle
            | Some (Error _) ->
                U.Keyed.replace c.denied key None;
                Error []))

and branch c st g f =
  let child = goal c g.depth (Form f) in
  settle st g (J_parts [ child.gid ]) [ child ]

(** No goal is ready: try a variable they wait on for every listed thing of its
    sort, or leave the branch unsettled. *)
and enumerate c run st ~over =
  match listed_in c { st with goals = over } with
  | Some ({ sort = Named s; _ } as v) ->
      if List.mem s c.m.known.open_sorts then unsettle run [ O.Open_sort s ]
      else run.used <- union run.used [ O.Complete_sort s ];
      List.filter_map
        (fun x ->
          match U.unify c.sg st.s (Var v) x with
          | Ok s -> Some { st with s }
          | Error _ -> None)
        (List.assoc s c.m.known.things)
  | _ ->
      (match st.goals with
      | g :: _ ->
          unsettle run
            [ O.Not_bound (U.apply_formula st.s (fst (claim_of g.kind))) ]
      | [] -> ());
      []

(** The branches that end, one at a time; those that are not known too if
    [unsure]. *)
and explore ?(unsure = false) c ~breadth ~cap (init : state list) =
  let run = new_run () in
  let stack = ref [] and queue = Queue.create () in
  let push xs =
    if breadth then List.iter (fun x -> Queue.add x queue) xs
    else stack := xs @ !stack
  in
  let pop () =
    if breadth then Queue.take_opt queue
    else
      match !stack with
      | [] -> None
      | x :: rest ->
          stack := rest;
          Some x
  in
  push init;
  let rec next () =
    match pop () with
    | None -> None
    | Some st when st.goals = [] && st.unsure <> [] ->
        if unsure then Some st
        else (
          unsettle run st.unsure;
          next ())
    | Some st when st.goals = [] -> (
        match audit c run st with None -> next () | done_ -> done_)
    | Some st ->
        tick c;
        push (expand c run ~cap st);
        next ()
  in
  (run, next)

(** [settle_by_search], remembering what is settled for good, and within the
    effort allowed where this is part of a search in rounds. Without [explicit],
    what shows a fact false is left out. *)
and decide ?(explicit = true) c f : decision =
  let key = ((if explicit then "" else "shown"), terms_of f) in
  let known = Option.value ~default:[] (U.Keyed.find_opt c.decisions key) in
  match List.find_opt (fun (g, _) -> equal f g) known with
  | Some (_, d) -> d
  | None ->
      let d =
        match nested c (fun () -> settle_by_search c f ~explicit) with
        | Some d -> d
        | None -> Later
      in
      (match d with
      | Yes _ | No _ | Both _ ->
          U.Keyed.replace c.decisions key ((f, d) :: known)
      | Undecided _ | Later -> ());
      d

(** A search inside another, within the effort allowed where the other goes in
    rounds; [None] if that was not enough. *)
and nested : 'a. t -> (unit -> 'a) -> 'a option =
 fun c fn ->
  let before = !(c.fixpoints) and deadline = !(c.deadline) in
  let completions = !(c.completions) in
  if in_rounds c && !(c.current) <> 0 && deadline = None then
    c.deadline := Some (!(c.steps) + !(c.effort));
  let result =
    Fun.protect
      ~finally:(fun () ->
        c.deadline := deadline;
        (* Tables that an early answer, or giving up, left part filled. *)
        forget c (function
          | { status = Filling k; _ } -> k > before
          | _ -> false))
      (fun () -> try Some (fn ()) with Out_of_effort -> None)
  in
  (* What this one read part filled may now be complete. *)
  if !(c.completions) > completions then c.changed := true;
  result

(** The first answer to a goal of its own, or how the search for it ended. *)
and first c kind =
  let current = !(c.current) in
  c.current := 0;
  Fun.protect
    ~finally:(fun () -> c.current := current)
    (fun () ->
      let root = goal c 0 kind in
      let one =
        {
          c with
          strategy =
            {
              c.strategy with
              limits = { c.strategy.limits with answers = Some 1 };
            };
        }
      in
      match stream one [ start root ] () with
      | S_answer (st, _) -> Ok (answer_of st root [])
      | S_end (e, used, disputes) -> Error (e, used, disputes))

(** Whether a closed formula is true, false, both or not known, by a search of
    its own. *)
and settle_by_search c f ~explicit : decision =
  if List.exists (equal f) !(c.negating) then Undecided [ O.Circular f ]
  else (
    c.negating := f :: !(c.negating);
    Fun.protect
      ~finally:(fun () -> c.negating := List.tl !(c.negating))
      (fun () ->
        let fact =
          match f with
          | Atom (Holds fa) when List.for_all ground fa.args -> Some fa
          | _ -> None
        in
        let disputed =
          match fact with
          | Some fa when (not c.telling) && List.mem fa.pred c.disputable -> (
              match told c fa ~positive:true with
              | Told yes -> (
                  match told c fa ~positive:false with
                  | Told no -> Some (Both (yes, no))
                  | Gave_up why -> Some (Undecided (why @ [ O.Not_checked f ]))
                  | Not_yet -> Some Later
                  | Not_told _ | In_circle -> None)
              | Gave_up why -> (
                  match told c fa ~positive:false with
                  | Told _ -> Some (Undecided (why @ [ O.Not_checked f ]))
                  | Not_yet -> Some Later
                  | Not_told _ | In_circle | Gave_up _ -> None)
              | Not_yet -> Some Later
              | Not_told _ | In_circle -> None)
          | _ -> None
        in
        match disputed with
        | Some d -> d
        | None -> (
            match first c (Form f) with
            | Ok a -> Yes a
            | Error (ending, used, _) -> (
                let explicit =
                  match fact with
                  | Some fa when explicit ->
                      Result.to_option (first c (Negated fa))
                  | _ -> None
                in
                match (explicit, ending) with
                | Some a, _ -> No a
                | None, Stopped l ->
                    Undecided
                      (O.Search_stopped l
                      :: List.map
                           (fun f -> O.Not_checked f)
                           (if c.telling then [] else !(c.unchecked)))
                | None, Unsettled why -> Undecided why
                | None, Contradicted (yes, no) -> Both (yes, no)
                | None, Searched_everything -> (
                    match f with
                    | Atom (Equal _ | Less _ | At_most _) ->
                        No
                          {
                            bindings = [];
                            derivation =
                              { claim = f; holds = false; because = Computed };
                            rests_on = [];
                          }
                    | _ ->
                        No
                          {
                            bindings = [];
                            derivation =
                              {
                                claim = f;
                                holds = false;
                                because = Not_derivable;
                              };
                            rests_on = used;
                          })))))

(** {1 The strategies} *)

and stream c (init : state list) : unit -> sstep =
  let lim = c.strategy.limits in
  let given = ref 0 in
  let full () =
    match lim.answers with Some n -> !given >= n | None -> false
  in
  match c.strategy.order with
  | Breadth_first when c.strategy.remember -> by_rounds c init full given
  | (Depth_first | Breadth_first) as order ->
      let run, next =
        explore c ~breadth:(order = Breadth_first) ~cap:lim.depth init
      in
      let rec step () =
        if full () then S_end (O.Stopped Answers, run.used, run.disputes)
        else
          match next () with
          | exception Out_of_steps ->
              S_end (O.Stopped Steps, run.used, run.disputes)
          | Some { over = Some dispute; _ } ->
              lean run dispute;
              step ()
          | Some st ->
              incr given;
              S_answer (st, step)
          | None -> S_end (ending run, run.used, run.disputes)
      in
      step
  | Iterative_deepening { first; step = inc } ->
      let rec iteration prev bound () =
        let cap =
          match lim.depth with Some d -> min bound d | None -> bound
        in
        let run, next = explore c ~breadth:false ~cap:(Some cap) init in
        let rec go () =
          if full () then S_end (O.Stopped Answers, run.used, run.disputes)
          else
            match next () with
            | exception Out_of_steps ->
                S_end (O.Stopped Steps, run.used, run.disputes)
            | Some { over = Some dispute; _ } ->
                lean run dispute;
                go ()
            | Some st when st.depth <= prev -> go ()
            | Some st ->
                incr given;
                S_answer (st, go)
            | None ->
                if not run.cut then S_end (ending run, run.used, run.disputes)
                else if
                  match lim.depth with Some d -> cap >= d | None -> false
                then S_end (O.Stopped Depth, run.used, run.disputes)
                else iteration cap (cap + max 1 inc) ()
        in
        go ()
      in
      iteration (-1) first

(** Breadth first, remembering goals (L13). Each round reads the goal from the
    tables as they stand, gives what answers are new, then applies every rule
    once to every goal met so far. It is over when a round changes nothing. *)
and by_rounds c init full given =
  incr c.fixpoints;
  let k = !(c.fixpoints) in
  let seen = U.Keyed.create 16 in
  let used = ref [] and disputes = ref [] in
  let effort = ref 100 in
  let answer_key st =
    let start = List.hd init in
    let claims =
      List.concat_map
        (fun g -> terms_of (U.apply_formula st.s (fst (claim_of g.kind))))
        start.goals
    in
    variant { pred = ""; args = claims }
  in
  (* The new answers of a round, and how it ended if it was the last. *)
  let round () =
    let outer = !(c.effort) in
    Fun.protect
      ~finally:(fun () -> c.effort := outer)
      (fun () ->
        within_fixpoint c k (fun () ->
            c.effort := !effort;
            let run, next = explore c ~breadth:false ~cap:None init in
            let rec drain acc =
              match next () with
              | None -> List.rev acc
              | Some { over = Some dispute; _ } ->
                  lean run dispute;
                  drain acc
              | Some st ->
                  let key = answer_key st in
                  if U.Keyed.mem seen key then drain acc
                  else (
                    U.Keyed.replace seen key ();
                    drain (st :: acc))
            in
            let fresh = drain [] in
            used := run.used;
            disputes := run.disputes;
            (* Answers in hand come before more work. *)
            let made = !(c.changed) in
            if fresh <> [] then (fresh, None)
            else
              let filled = fill_round c k in
              if made || filled then (
                (* A "not" that needs more gets a little more each round, so that
                   it neither starves the rest nor is starved. *)
                if !(c.pending) then effort := !effort + 100;
                (fresh, None))
              else if !(c.pending) then (
                effort := 2 * !effort;
                (fresh, None))
              else (
                completed c k;
                (fresh, Some (ending run)))))
  in
  let rec give states () =
    if full () then S_end (O.Stopped Answers, !used, !disputes)
    else
      match states with
      | st :: rest ->
          incr given;
          S_answer (st, give rest)
      | [] -> (
          match round () with
          | exception Out_of_steps -> S_end (O.Stopped Steps, !used, !disputes)
          | [], Some e -> S_end (e, !used, !disputes)
          | fresh, _ -> give fresh ())
  in
  give []

and ending run =
  if run.cut then O.Stopped Depth
  else if run.unsettled <> [] then Unsettled run.unsettled
  else if run.disputes <> [] then
    Contradicted (fst (List.hd run.disputes), snd (List.hd run.disputes))
  else Searched_everything

(** {1 Saying why not (L12)}

    A search that finds nothing says only that. Why is worked out once the
    answer is settled, by a search of its own from what is not so: each rule is
    ruled out as evaluation does it ({!Ruling_out}), reading the tables in place
    of the facts derived. It decides nothing. Where it cannot say, or would take
    too long, "not derivable" stays, and rests on all that the search read. *)

(** Steps that explaining one answer may take. *)
let most_explaining = 10_000

type explainer = {
  c : t;
  source : Ruling_out.source;
  mutable partial : bool;  (** something was left unexplained *)
  mutable within : fact list;
      (** facts shown false by a rule, being explained *)
}

exception Unexplained

(** [f] with its own [partial], and what it rests on: also [rests], all that was
    read, if something in it is left unexplained. *)
let apart e rests f =
  let outer = e.partial in
  e.partial <- false;
  Fun.protect
    ~finally:(fun () -> e.partial <- outer)
    (fun () ->
      let d, r = f () in
      (d, if e.partial then union rests r else r))

(** What [fn] explains stands by itself: it may not refer back to a fact being
    ruled out outside it. That is sound only through the parts of a condition
    shown false, where more facts could only help it. *)
let by_itself e fn =
  let st = e.source.state in
  let path = st.path and assumed = st.assumed in
  st.path <- [];
  Fun.protect
    ~finally:(fun () ->
      st.path <- path;
      st.assumed <- assumed)
    fn

(** A fact with the values of its functions in place of them, as rules and facts
    are matched against it; [None] where one has none that is known. *)
let with_values e (fa : fact) =
  let value t =
    if not (has_function e.c t) then t
    else if ground t then Model.norm e.c.m t
    else raise Exit
  in
  match List.map value fa.args with
  | args -> Some { fa with args }
  | exception (Exit | Model.Unresolved _) -> None

let rec explain_answer e (a : O.answer) =
  apart e a.rests_on (fun () -> explain e a.derivation)

(** A derivation with each "not derivable" in it explained. *)
and explain e (d : O.derivation) : O.derivation * O.assumption list =
  let all ds =
    let ds = List.map (explain e) ds in
    (List.map fst ds, List.fold_left (fun a (_, r) -> union a r) [] ds)
  in
  let as_it_is () =
    e.partial <- true;
    (d, [])
  in
  match (d.because, d.claim) with
  | (Stated _ | Computed), _ -> (d, [])
  | By_rule _, Atom (Holds fa)
    when (not d.holds)
         && List.exists
              (fun fa -> List.mem fa e.within)
              (Option.to_list (with_values e fa)) -> (
      (* Met again inside its own explanation: only that nothing shows it true
         will do. *)
      try by_itself e (fun () -> why_false e d.claim)
      with Unexplained -> as_it_is ())
  | By_rule r, claim ->
      let within = e.within in
      (match claim with
      | Atom (Holds fa) when not d.holds ->
          e.within <- Option.to_list (with_values e fa) @ within
      | _ -> ());
      let conditions, rests =
        Fun.protect
          ~finally:(fun () -> e.within <- within)
          (fun () -> by_itself e (fun () -> all r.conditions))
      in
      ({ d with because = By_rule { r with conditions } }, rests)
  | From_parts [ { because = Not_derivable; _ } ], Forall (b, body) when d.holds
    -> (
      try every_instance e d.claim b body ~holds:true
      with Unexplained -> as_it_is ())
  | From_parts ds, _ ->
      let ds, rests =
        match d.claim with
        | Iff _ -> by_itself e (fun () -> all ds)
        | _ -> all ds
      in
      ({ d with because = From_parts ds }, rests)
  | Instance (x, d'), _ ->
      let d', rests = explain e d' in
      ({ d with because = Instance (x, d') }, rests)
  | Not_derivable, f -> ( try why_false e f with Unexplained -> as_it_is ())
  | Every_instance xs, _ ->
      let ds, rests = all (List.map snd xs) in
      ( { d with because = Every_instance (List.combine (List.map fst xs) ds) },
        rests )
  | Ruled_out _, _ -> as_it_is ()

(** The truth of a part, and why. *)
and value e f =
  let shown (a : O.answer) =
    let d, rests = explain_answer e a in
    (a.derivation.holds, d, rests)
  in
  match decide e.c f with
  | Yes a -> shown a
  | No a ->
      (* Explained as a part of its own, or not at all. *)
      shown a
  | Both _ | Undecided _ | Later -> raise Unexplained

and valued e f holds =
  let h, d, rests = value e f in
  if h = holds then (d, rests) else raise Unexplained

(** Why a closed formula is false that nothing shows true. *)
and why_false e f : O.derivation * O.assumption list =
  let because reason rests =
    ({ O.claim = f; holds = false; because = reason }, rests)
  in
  let every parts =
    because
      (From_parts (List.map fst parts))
      (List.fold_left (fun a (_, r) -> union a r) [] parts)
  in
  match f with
  | Atom (Holds fa) -> (
      match with_values e fa with
      | None -> raise Unexplained
      | Some fa -> (
          if e.source.instances fa <> Some [] then raise Unexplained;
          match Ruling_out.absent e.source fa with
          | Some (a, rests) -> because (Ruled_out a) rests
          | None -> raise Unexplained))
  | Atom _ -> because Computed []
  | Not g -> every [ valued e g true ]
  | And gs -> (
      let fails g =
        match decide e.c g with No a -> Some (explain_answer e a) | _ -> None
      in
      match List.find_map fails gs with
      | Some part -> every [ part ]
      | None -> raise Unexplained)
  | Or gs -> every (List.map (fun g -> valued e g false) gs)
  | Implies (a, b) -> every [ valued e a true; valued e b false ]
  | Iff (a, b) ->
      let ha, da, ra = by_itself e (fun () -> value e a) in
      let hb, db, rb = by_itself e (fun () -> value e b) in
      if ha = hb then raise Unexplained else every [ (da, ra); (db, rb) ]
  | Exists (b, body) -> every_instance e f b body ~holds:false
  | Forall (b, body) -> (
      (* The counterexample, and why the body is false of it. *)
      match decide e.c (Exists (b, Not body)) with
      | Yes { derivation = { because = Instance (x, _); _ }; _ } ->
          (* A variable left in it stands for anything. *)
          let any (v : var) =
            match Model.some_thing e.c.m v.sort with
            | Some t -> (v, t)
            | None -> raise Unexplained
          in
          let x = substitute_term (List.map any (term_vars [] x)) x in
          let d, rests = valued e (instantiate x body) false in
          because (Instance (x, d)) rests
      | _ -> raise Unexplained)

(** "For every" true, or "for some" false: gone through, over the things listed,
    or those that could make it otherwise (L11). *)
and every_instance e claim b body ~holds =
  let xs, rests =
    match (e.source.listed b.ranges_over, b.ranges_over) with
    | Some xs, Named s -> (xs, [ O.Complete_sort s ])
    | _ when Model.is_closed body -> (
        match Model.some_thing e.c.m b.ranges_over with
        | Some x -> ([ x ], [])
        | None -> raise Unexplained)
    | _, Named s when List.mem_assoc s e.c.m.known.things -> raise Unexplained
    | _ -> (
        let v = fresh b.hint b.ranges_over in
        match could_be e v (instantiate (Var v) body) (not holds) with
        | Some (xs, rests) -> (List.sort_uniq compare xs, rests)
        | None -> raise Unexplained)
  in
  let cases =
    List.map
      (fun x ->
        let d, r = valued e (instantiate x body) holds in
        (x, d, r))
      xs
  in
  ( {
      O.claim;
      holds;
      because = Every_instance (List.map (fun (x, d, _) -> (x, d)) cases);
    },
    List.fold_left (fun a (_, _, r) -> union a r) rests cases )

(** The only things [v] could be for [f] to be [truth], if something in [f]
    bounds it, and what that rests on. *)
and could_be e v f truth =
  let one_of fs truth = List.find_map (fun g -> could_be e v g truth) fs in
  let any_of parts =
    List.fold_left
      (fun acc part ->
        match (acc, part) with
        | Some (xs, r), Some (ys, r') -> Some (xs @ ys, union r r')
        | _ -> None)
      (Some ([], []))
      parts
  in
  let open_up b g = instantiate (Var (fresh b.hint b.ranges_over)) g in
  match (f, truth) with
  | Atom (Holds fa), true
    when List.exists
           (fun (w : var) -> w.id = v.id)
           (List.fold_left term_vars [] fa.args) -> (
      let fa = with_values e fa in
      let ask of_it = Option.bind fa of_it in
      match (ask e.source.instances, ask (Ruling_out.absent e.source), fa) with
      | Some known, Some (_, rests), Some fa ->
          let of_one (k : fact) =
            match U.unify_all e.c.sg U.empty fa.args k.args with
            | Ok s -> U.apply s (Var v)
            | Error _ -> raise Unexplained
          in
          let xs = List.map of_one known in
          if List.for_all ground xs then Some (xs, rests) else None
      | _ -> None)
  | Atom (Equal (a, b)), true -> (
      match with_values e { pred = "="; args = [ a; b ] } with
      | Some { args = [ a; b ]; _ } -> (
          match U.unify e.c.sg U.empty a b with
          | Ok s ->
              let x = U.apply s (Var v) in
              if ground x then Some ([ x ], []) else None
          | Error _ -> Some ([], []))
      | _ -> None)
  | Atom _, _ -> None
  | Not g, _ -> could_be e v g (not truth)
  | And gs, true | Or gs, false -> one_of gs truth
  | And gs, false | Or gs, true ->
      any_of (List.map (fun g -> could_be e v g truth) gs)
  | Implies (a, b), true -> any_of [ could_be e v a false; could_be e v b true ]
  | Implies (a, b), false -> (
      match could_be e v a true with
      | None -> could_be e v b false
      | found -> found)
  | Iff (a, b), true ->
      could_be e v (Or [ And [ a; b ]; And [ Not a; Not b ] ]) true
  | Iff (a, b), false ->
      could_be e v (Or [ And [ a; Not b ]; And [ Not a; b ] ]) true
  | (Exists (b, g) | Forall (b, g)), _ -> could_be e v (open_up b g) truth

let explainer c : explainer =
  let rec e =
    lazy { c; source = Lazy.force source; partial = false; within = [] }
  and source =
    lazy
      (let model = Model.source c.m in
       {
         model with
         readable = (fun p -> not (open_pred c p));
         state = Ruling_out.fresh_state ();
         instances =
           (fun fa ->
             let t = complete c fa ~positive:true in
             let known =
               List.map (fun (f : found) -> f.inst) t.found
               |> List.sort_uniq compare
             in
             if
               t.t_unsettled <> []
               || List.exists
                    (fun (f : fact) -> not (List.for_all ground f.args))
                    known
             then None
             else Some known);
         why_false = (fun f -> condition_false (Lazy.force e) f);
       })
  and condition_false e f =
    tick c;
    let absent fa =
      if e.source.instances fa <> Some [] then None
      else
        Option.map
          (fun (a, rests) ->
            ({ O.claim = f; holds = false; because = O.Ruled_out a }, rests))
          (Ruling_out.absent e.source fa)
    in
    let shown_false fa =
      match told c fa ~positive:false with
      | Told a when c.telling -> Some a
      | Told _ -> (
          match decide c f with
          | No ({ derivation = { because = By_rule _ | Stated _; _ }; _ } as a)
            ->
              Some a
          | _ -> None)
      | _ -> None
    in
    match f with
    | Atom (Holds fa) -> (
        match with_values e fa with
        | None -> None
        | Some fa when List.mem fa.pred c.deniable && not (List.mem fa e.within)
          -> (
            match by_itself e (fun () -> shown_false fa) with
            | Some a -> Some (by_itself e (fun () -> explain_answer e a))
            | None -> absent fa)
        | Some fa -> absent fa)
    | _ -> (
        match by_itself e (fun () -> decide c f) with
        | No a -> Some (explain_answer e a)
        | _ -> None)
  in
  Lazy.force e

(** Explains the answers of one question, as they come. *)
let explaining (m : Model.t) =
  let fresh_ones () =
    let limits = { Strategy.no_limits with steps = Some most_explaining } in
    let c = make ~strategy:{ order = Depth_first; remember = true; limits } m in
    (explainer c, lazy (explainer (finding_told c)))
  in
  let ready = lazy (fresh_ones ()) and given_up = ref false in
  let rec unexplained (d : O.derivation) =
    match d.because with
    | Not_derivable -> true
    | By_rule { conditions = ds; _ } | From_parts ds ->
        List.exists unexplained ds
    | Instance (_, d) -> unexplained d
    | Every_instance xs -> List.exists (fun (_, d) -> unexplained d) xs
    | _ -> false
  in
  let explained told (a : O.answer) =
    if !given_up || not (unexplained a.derivation) then a
    else
      let clean, telling = Lazy.force ready in
      let e = if told then Lazy.force telling else clean in
      e.c.steps := 0;
      match explain_answer e a with
      | derivation, rests_on -> { a with derivation; rests_on }
      | exception (Out_of_steps | Stack_overflow) ->
          given_up := true;
          a
  in
  fun ?(told = false) a ->
    let a = explained told a in
    { a with rests_on = Model.assumed m a.rests_on }

(** {1 Asking} *)

let rec answers explained root find next () =
  match next () with
  | S_answer (st, k) ->
      O.Answer
        (explained (answer_of st root find), answers explained root find k)
  | S_end (e, _, _) -> O.End e

(** The answers to a query, as asked for (R7). *)
let solve ?strategy m (q : query) =
  match Check.query m.Model.theory.signature q with
  | _ :: _ as faults -> Error faults
  | [] ->
      let c = make ?strategy m in
      let root = goal c 0 (Form (facts_counted q.such_that)) in
      let init = start root in
      let explained = explaining m in
      Ok (answers (fun a -> explained a) root q.find (stream c [ init ]))

(** The truth of a closed formula, by search. True with an answer; false only
    where the search covered everything and knowledge is complete (R9). A
    contradiction where it is both, or cannot be reached without a fact that is
    (L15). *)
let verdict ?strategy m f =
  match Check.closed m.Model.theory.signature ~at:"the formula" f with
  | _ :: _ as faults -> Error faults
  | [] -> (
      let c = make ?strategy m in
      let explained = explaining m in
      match decide c (facts_counted f) with
      | Yes a -> Ok (O.True (explained a))
      | Both (yes, no) ->
          Ok
            (O.Contradiction (explained ~told:true yes, explained ~told:true no))
      | No a -> Ok (O.False (explained a))
      | Undecided why -> Ok (O.Unknown why)
      (* Only a "not" inside a search in rounds is given a limited effort. *)
      | Later -> Ok (O.Unknown [ Search_stopped Steps ]))
