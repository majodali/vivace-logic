(** Why something is not so (L12): nothing matching a pattern is true, but for
    the facts known, because each rule that could conclude another has a
    condition that fails. What that rests on is only what was used to show it.
    Going round a cycle of rules derives nothing, so a pattern met inside its
    own explanation is referred back to.

    Evaluation and search both explain a "no" with this, each from what it has
    worked out itself. The checker ({!Confirm}) shares none of it. *)

open Logic
module U = Unify
module O = Outcome

type key = string * term list

type state = {
  absences : (O.absence * O.assumption list) option U.Keyed.t;
      (** patterns already ruled out, or found not to be *)
  mutable path : key list;  (** patterns being ruled out, innermost first *)
  mutable assumed : key list;  (** those of [path] referred back to *)
  mutable steps : int;  (** taken in ruling out the outermost *)
}

let fresh_state () =
  { absences = U.Keyed.create 64; path = []; assumed = []; steps = 0 }

type source = {
  theory : theory;
  has_function : term -> bool;
  listed : sort -> term list option;  (** where every thing of it is listed *)
  readable : string -> bool;
      (** whether what is not found of a predicate is false *)
  instances : fact -> fact list option;
      (** the facts matching a pattern that are true or not known to be false,
          if that is worked out; always in the same order *)
  why_false : formula -> (O.derivation * O.assumption list) option;
      (** of a closed condition, and what that rests on, if it is false *)
  state : state;
}
(** What one that explains has to know. *)

exception Not_ruled_out
exception Too_many_steps

(** Steps taken to say why one fact is absent, before settling for saying only
    that it is. *)
let most_steps = 5_000

let union a b = List.sort_uniq compare (a @ b)

let positives (r : rule) =
  List.filter_map
    (fun (c : condition) ->
      match c with { wanted = true; atom = Holds f } -> Some f | _ -> None)
    r.given

let rule_vars (r : rule) =
  let fs =
    Atom (Holds r.conclude.about)
    :: List.map (fun (c : condition) -> Atom c.atom) r.given
  in
  List.fold_left (fun acc f -> List.fold_left term_vars acc (terms_of f)) [] fs

(** [None] where it cannot be ruled out, or took too many steps. *)
let rec absent src (fa : fact) =
  let st = src.state in
  if not (src.readable fa.pred) then None
  else if st.path <> [] then ruled_out src fa
  else (
    st.steps <- 0;
    st.assumed <- [];
    try ruled_out src fa
    with Too_many_steps ->
      st.path <- [];
      None)

and ruled_out src fa =
  let st = src.state in
  let key = U.variant fa in
  match U.Keyed.find_opt st.absences key with
  | Some found ->
      (* The same pattern, with the variables named as they are here. *)
      Option.map
        (fun ((a : O.absence), r) -> ({ a with pattern = fa }, r))
        found
  | None -> (
      match src.instances fa with
      | None -> None
      | Some but ->
          if List.mem key st.path then (
            st.assumed <- key :: st.assumed;
            Some ({ O.pattern = fa; but; ways = None }, []))
          else (
            st.steps <- st.steps + 1;
            if st.steps > most_steps then raise Too_many_steps;
            let outer = st.assumed and path = st.path in
            st.assumed <- [];
            st.path <- key :: path;
            let found =
              match each_rule_fails src fa but with
              | ways, rests ->
                  Some
                    ( { O.pattern = fa; but; ways = Some ways },
                      union [ O.Complete_pred fa.pred ] rests )
              | exception Not_ruled_out -> None
            in
            st.path <- path;
            (* What leans on a pattern still being ruled out holds only with it. *)
            let leans = List.filter (( <> ) key) st.assumed in
            if leans = [] || found = None then
              U.Keyed.replace st.absences key found;
            st.assumed <- List.sort_uniq compare (leans @ outer);
            found))

and each_rule_fails src fa but =
  let rests = ref [] in
  let ways =
    List.filter_map
      (fun (r : rule) ->
        if not (r.conclude.positive && r.conclude.about.pred = fa.pred) then
          None
        else if
          List.exists src.has_function
            (r.conclude.about.args
            @ List.concat_map (fun (f : fact) -> f.args) (positives r))
        then raise Not_ruled_out
        else
          let vars = rule_vars r in
          let ren = U.rename_apart vars in
          let head = List.map (substitute_term ren) r.conclude.about.args in
          match U.unify_all src.theory.signature U.empty fa.args head with
          | Error _ -> None
          | Ok s ->
              let conditions =
                List.mapi
                  (fun i (c : condition) ->
                    match substitute ren (Atom c.atom) with
                    | Atom a -> (i, c.wanted, a)
                    | _ -> assert false)
                  r.given
              in
              Some (r.rule_name, fails src but rests ren head conditions s))
      src.theory.rules
  in
  (ways, !rests)

(** How a rule fails, its variables standing as in [s]. The first condition that
    fails, in the rule's own order, is the one given. *)
and fails src but rests ren head conditions s =
  let use r = rests := union !rests r in
  let gives = List.map (U.apply s) head in
  if List.exists (fun (f : fact) -> f.args = gives) but then O.Already
  else
    (* Each condition: failing, bounded to some facts, or neither. *)
    let look (i, wanted, a) =
      let f = U.apply_formula s (Atom a) in
      let closed = free_vars f = [] in
      match (f, wanted) with
      | Atom (Holds fa), true when not closed -> (
          if
            (* Why there are no others is worked out only if this one is used. *)
            src.instances fa <> Some []
          then `Within (i, fa)
          else
            match absent src fa with
            | Some (a, r) -> `Fails (O.Matching (i, a, []), r)
            | None -> `Neither)
      | _ when not closed -> `Neither
      | _ -> (
          match src.why_false (if wanted then f else Not f) with
          | Some (d, r) -> `Fails (O.Fails (i, d), r)
          | None -> `Neither)
    in
    let rec first seen = function
      | [] -> Error (List.rev seen)
      | c :: cs -> (
          match look c with
          | `Fails (why, r) -> Ok (why, r)
          | `Within w -> first (w :: seen) cs
          | `Neither -> first seen cs)
    in
    let bounded = function
      | Ok _ as failed -> failed
      | Error within ->
          Error
            (List.find_map
               (fun (i, fa) ->
                 Option.map (fun (a, r) -> (i, a, r)) (absent src fa))
               within)
    in
    match bounded (first [] conditions) with
    | Ok (why, r) ->
        use r;
        why
    | Error (Some (i, a, r)) ->
        use r;
        let _, _, atom = List.find (fun (j, _, _) -> j = i) conditions in
        let args = match atom with Holds f -> f.args | _ -> assert false in
        let others = List.filter (fun (j, _, _) -> j <> i) conditions in
        Matching
          ( i,
            a,
            List.map
              (fun (f : fact) ->
                match U.unify_all src.theory.signature s args f.args with
                | Ok s -> fails src but rests ren head others s
                | Error _ -> assert false)
              a.but )
    | Error None -> (
        let free ((_, t) : var * term) =
          match U.apply s t with
          | Var v when src.listed v.sort <> None -> Some v
          | _ -> None
        in
        match
          List.find_map (fun b -> Option.map (fun v -> (fst b, v)) (free b)) ren
        with
        | Some (own, ({ sort = Named n as sort; _ } as v)) ->
            use [ O.Complete_sort n ];
            Each_of
              ( own,
                List.map
                  (fun x ->
                    ( x,
                      fails src but rests ren head conditions
                        (U.Ids.add v.id x s) ))
                  (Option.get (src.listed sort)) )
        | _ -> raise Not_ruled_out)
