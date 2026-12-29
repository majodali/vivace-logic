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

type state = {
  goals : goal list;
  s : U.subst;
  nodes : node Ids.t;
  rests : O.assumption list;
  depth : int;  (** rules applied one inside another, at the deepest *)
}

(** {1 Tables} *)

type status = Complete | Filling of int  (** in the fixpoint numbered *)

type table = {
  call : fact;
  mutable found : (fact * O.derivation * O.assumption list) list;
  index : unit U.Keyed.t;  (** the facts of [found] *)
  mutable status : status;
  mutable t_unsettled : O.unknown list;
  mutable t_used : O.assumption list;
}

type decision =
  | Yes of O.answer
  | No of O.answer  (** its derivation shows the formula false *)
  | Undecided of O.unknown list
  | Later  (** the effort allowed for now was not enough *)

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
}

exception Out_of_steps
exception Out_of_effort

type run = {
  mutable cut : bool;  (** a branch was cut at the depth limit *)
  mutable unsettled : O.unknown list;
  mutable used : O.assumption list;  (** sorts gone through thing by thing *)
}

let new_run () = { cut = false; unsettled = []; used = [] }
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
  | w -> w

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
  }

(** Whether tables are filled a round at a time, answers coming out between. *)
let in_rounds c = c.strategy.remember && c.strategy.order = Breadth_first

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

let rec map_derivation fn (d : O.derivation) : O.derivation =
  {
    claim = map_terms (fun _ -> fn) d.claim;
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
  | J_given d -> map_derivation f d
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
  (List.map (fun (v, t) -> (v, fn t)) bindings, map_derivation fn derivation)

let answer_of st (root : goal) find : O.answer =
  let bindings, derivation =
    named_apart find (U.bindings st.s find) (build st root.gid)
  in
  { bindings; derivation; rests_on = st.rests }

(** {1 Terms} *)

let rec has_function c = function
  | Apply (f, ts) -> U.is_function c.sg f || List.exists (has_function c) ts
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
  | S_end of O.ending * O.assumption list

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
          let ren = rename_apart (Model.rule_vars r) in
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
                    (fun (k : condition) ->
                      let f =
                        if k.wanted then Atom k.atom else Not (Atom k.atom)
                      in
                      goal c deeper (Form (substitute ren f)))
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
and from_table c run st g (fa : fact) =
  let t = complete c (U.apply_fact st.s fa) in
  unsettle run t.t_unsettled;
  run.used <- union run.used t.t_used;

  List.filter_map
    (fun ((inst : fact), d, rests) ->
      tick c;
      let ren = rename_apart (List.fold_left term_vars [] inst.args) in
      let args = List.map (substitute_term ren) inst.args in
      match U.unify_all c.sg st.s fa.args args with
      | Error _ -> None
      | Ok s ->
          Some
            (settle
               { st with s; rests = union st.rests rests }
               g
               (J_given
                  (if ren = [] then d
                   else map_derivation (substitute_term ren) d))
               []))
    t.found

(** The table of [fa], complete unless this fixpoint is filling it. *)
and complete c (fa : fact) =
  let key = variant fa in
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
      let key = variant t.call in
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
    !(c.negating) <> []
    && List.exists (function O.Circular _ -> true | _ -> false) t.t_unsettled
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
  let root = goal c 0 (Form (Atom (Holds t.call))) in
  let st0 =
    { goals = [ root ]; s = U.empty; nodes = Ids.empty; rests = []; depth = 0 }
  in
  let run = new_run () in
  let children = resolve c run ~cap:None st0 root t.call ~positive:true in
  let run', next = explore c ~breadth:false ~cap:None children in
  let rec drain () =
    match next () with
    | None -> ()
    | Some st ->
        let inst = U.apply_fact st.s t.call in
        let key = variant inst in
        if not (U.Keyed.mem t.index key) then (
          U.Keyed.replace t.index key ();
          t.found <- t.found @ [ (inst, build st root.gid, st.rests) ];
          c.changed := true);
        drain ()
  in
  drain ();
  let why = union run.unsettled run'.unsettled in
  if List.exists (fun w -> not (List.mem w t.t_unsettled)) why then (
    t.t_unsettled <- union t.t_unsettled why;
    c.changed := true);
  let used = union (O.Complete_pred t.call.pred :: run.used) run'.used in
  if List.exists (fun w -> not (List.mem w t.t_used)) used then (
    t.t_used <- union t.t_used used;
    c.changed := true)

(** The states that follow from the first goal that is ready. *)
and expand c run ~cap st : state list =
  (* An open predicate is read last: where another condition fails, what is not
     known of it cannot matter (L12). *)
  let is_open g =
    match g.kind with
    | Form (Atom (Holds f)) -> List.mem f.pred c.m.known.open_preds
    | _ -> false
  in
  let can = List.filter (ready c st) st.goals in
  let first =
    match List.find_opt (fun g -> not (is_open g)) can with
    | Some g -> Some g
    | None -> List.nth_opt can 0
  in
  match first with
  | None -> enumerate c run st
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
          run.used <- union run.used [ O.Complete_pred fa.pred ];
          if c.strategy.remember then from_table c run st g fa
          else resolve c run ~cap st g fa ~positive:true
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
      | Form (Not f) -> (
          let f = U.apply_formula st.s f in
          match decide c f with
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
          | Undecided why ->
              unsettle run why;
              []
          | Later ->
              c.pending := true;
              [])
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
          | Undecided why ->
              unsettle run why;
              []
          | Later ->
              c.pending := true;
              [])
      | Form (And fs) ->
          let news = List.map (fun f -> goal c g.depth (Form f)) fs in
          [ settle st g (J_parts (List.map (fun x -> x.gid) news)) news ]
      | Form (Or fs) -> List.map (branch c st g) fs
      | Form (Implies (a, b)) ->
          List.map (branch c st g) [ Not a; And [ a; b ] ]
      | Form (Iff (a, b)) ->
          List.map (branch c st g) [ And [ a; b ]; And [ Not a; Not b ] ]
      | Form (Exists (b, body)) ->
          let x = Var (fresh b.hint b.ranges_over) in
          let child = goal c g.depth (Form (instantiate x body)) in
          [ settle st g (J_instance (x, child.gid)) [ child ] ]
      | Negated fa -> resolve c run ~cap st g fa ~positive:false)

and branch c st g f =
  let child = goal c g.depth (Form f) in
  settle st g (J_parts [ child.gid ]) [ child ]

(** No goal is ready: try a variable they wait on for every listed thing of its
    sort, or leave the branch unsettled. *)
and enumerate c run st =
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
  match List.find_opt listed vars with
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

(** The branches that end, one at a time. *)
and explore c ~breadth ~cap (init : state list) =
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
    | Some st when st.goals = [] -> Some st
    | Some st ->
        tick c;
        push (expand c run ~cap st);
        next ()
  in
  (run, next)

(** [settle_by_search], remembering what is settled for good, and within the
    effort allowed where this is part of a search in rounds. *)
and decide c f : decision =
  let key = ("", terms_of f) in
  let known = Option.value ~default:[] (U.Keyed.find_opt c.decisions key) in
  match List.find_opt (fun (g, _) -> equal f g) known with
  | Some (_, d) -> d
  | None ->
      let before = !(c.fixpoints) and deadline = !(c.deadline) in
      let completions = !(c.completions) in
      if in_rounds c && !(c.current) <> 0 && deadline = None then
        c.deadline := Some (!(c.steps) + !(c.effort));
      let d =
        Fun.protect
          ~finally:(fun () ->
            c.deadline := deadline;
            (* Tables that an early answer, or giving up, left part filled. *)
            forget c (function
              | { status = Filling k; _ } -> k > before
              | _ -> false))
          (fun () -> try settle_by_search c f with Out_of_effort -> Later)
      in
      (* What this one read part filled may now be complete. *)
      if !(c.completions) > completions then c.changed := true;
      (match d with
      | Yes _ | No _ -> U.Keyed.replace c.decisions key ((f, d) :: known)
      | Undecided _ | Later -> ());
      d

(** Whether a closed formula is true, false or neither, by a search of its own.
*)
and settle_by_search c f : decision =
  if List.exists (equal f) !(c.negating) then Undecided [ O.Circular f ]
  else
    let current = !(c.current) in
    c.current := 0;
    c.negating := f :: !(c.negating);
    Fun.protect
      ~finally:(fun () ->
        c.current := current;
        c.negating := List.tl !(c.negating))
      (fun () ->
        let first kind =
          let root = goal c 0 kind in
          let init =
            {
              goals = [ root ];
              s = U.empty;
              nodes = Ids.empty;
              rests = [];
              depth = 0;
            }
          in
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
          match stream one [ init ] () with
          | S_answer (st, _) -> Ok (answer_of st root [])
          | S_end (e, used) -> Error (e, used)
        in
        match first (Form f) with
        | Ok a -> Yes a
        | Error (ending, used) -> (
            let explicit =
              match f with
              | Atom (Holds fa) when ground_in U.empty (Apply ("", fa.args))
                -> (
                  match first (Negated fa) with
                  | Ok a -> Some a
                  | Error _ -> None)
              | _ -> None
            in
            match (explicit, ending, f) with
            | Some a, _, _ -> No a
            | None, Searched_everything, Atom (Equal _ | Less _ | At_most _) ->
                No
                  {
                    bindings = [];
                    derivation =
                      { claim = f; holds = false; because = Computed };
                    rests_on = [];
                  }
            | None, Searched_everything, _ -> (
                let read =
                  List.filter_map
                    (function O.Complete_pred p -> Some p | _ -> None)
                    used
                in
                match
                  List.find_opt (fun p -> List.mem p c.m.known.open_preds) read
                with
                | Some p -> Undecided [ O.Open_pred p ]
                | None ->
                    No
                      {
                        bindings = [];
                        derivation =
                          { claim = f; holds = false; because = Not_derivable };
                        rests_on = used;
                      })
            | None, Stopped l, _ -> Undecided [ O.Search_stopped l ]
            | None, Unsettled why, _ -> Undecided why))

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
        if full () then S_end (O.Stopped Answers, run.used)
        else
          match next () with
          | exception Out_of_steps -> S_end (O.Stopped Steps, run.used)
          | Some st ->
              incr given;
              S_answer (st, step)
          | None -> S_end (ending run, run.used)
      in
      step
  | Iterative_deepening { first; step = inc } ->
      let rec iteration prev bound () =
        let cap =
          match lim.depth with Some d -> min bound d | None -> bound
        in
        let run, next = explore c ~breadth:false ~cap:(Some cap) init in
        let rec go () =
          if full () then S_end (O.Stopped Answers, run.used)
          else
            match next () with
            | exception Out_of_steps -> S_end (O.Stopped Steps, run.used)
            | Some st when st.depth <= prev -> go ()
            | Some st ->
                incr given;
                S_answer (st, go)
            | None ->
                if not run.cut then S_end (ending run, run.used)
                else if
                  match lim.depth with Some d -> cap >= d | None -> false
                then S_end (O.Stopped Depth, run.used)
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
  let used = ref [] in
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
              | Some st ->
                  let key = answer_key st in
                  if U.Keyed.mem seen key then drain acc
                  else (
                    U.Keyed.replace seen key ();
                    drain (st :: acc))
            in
            let fresh = drain [] in
            used := run.used;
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
    if full () then S_end (O.Stopped Answers, !used)
    else
      match states with
      | st :: rest ->
          incr given;
          S_answer (st, give rest)
      | [] -> (
          match round () with
          | exception Out_of_steps -> S_end (O.Stopped Steps, !used)
          | [], Some e -> S_end (e, !used)
          | fresh, _ -> give fresh ())
  in
  give []

and ending run =
  if run.cut then O.Stopped Depth
  else if run.unsettled <> [] then Unsettled run.unsettled
  else Searched_everything

(** {1 Asking} *)

let rec answers root find next () =
  match next () with
  | S_answer (st, k) -> O.Answer (answer_of st root find, answers root find k)
  | S_end (e, _) -> O.End e

(** The answers to a query, as asked for (R7). *)
let solve ?strategy m (q : query) =
  match Check.query m.Model.theory.signature q with
  | _ :: _ as faults -> Error faults
  | [] ->
      let c = make ?strategy m in
      let root = goal c 0 (Form q.such_that) in
      let init =
        {
          goals = [ root ];
          s = U.empty;
          nodes = Ids.empty;
          rests = [];
          depth = 0;
        }
      in
      Ok (answers root q.find (stream c [ init ]))

(** The truth of a closed formula, by search. True with an answer; false only
    where the search covered everything and knowledge is complete (R9). A stated
    or derived fact that is also derived false is a contradiction. *)
let verdict ?strategy m f =
  match Check.closed m.Model.theory.signature ~at:"the formula" f with
  | _ :: _ as faults -> Error faults
  | [] -> (
      let c = make ?strategy m in
      match decide c f with
      | Yes a -> (
          match f with
          | Atom (Holds fa) -> (
              let root = goal c 0 (Negated fa) in
              let init =
                {
                  goals = [ root ];
                  s = U.empty;
                  nodes = Ids.empty;
                  rests = [];
                  depth = 0;
                }
              in
              match stream c [ init ] () with
              | S_answer (st, _) ->
                  Ok (O.Contradiction (a, answer_of st root []))
              | S_end _ -> Ok (O.True a))
          | _ -> Ok (O.True a))
      | No a -> Ok (O.False a)
      | Undecided why -> Ok (O.Unknown why)
      (* Only a "not" inside a search in rounds is given a limited effort. *)
      | Later -> Ok (O.Unknown [ Search_stopped Steps ]))
