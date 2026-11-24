let ( let* ) = Option.bind

module type NameType = Types.NameType
module type VersionType = Types.VersionType

let debug_enabled = ref false

let debug_printf fmt =
  if !debug_enabled then
    Format.kfprintf
      (fun _ -> Format.pp_print_flush Format.std_formatter ())
      Format.std_formatter fmt
  else Format.ifprintf Format.std_formatter fmt

let set_debug enabled = debug_enabled := enabled

module Make (N : NameType) (V : VersionType) = struct
  include Types.Make (N) (V)
  module PS = Partial_solution.Make (N) (V)
  module Incomp = Incompatibilities.Make (N) (V)
  module NameMap = Map.Make (N)

  module PQ = Priority_queue.Make (struct
    type t = name

    let compare a b =
      match (a, b) with
      | Root, Root -> 0
      | Root, _ -> -1
      | _, Root -> 1
      | Name (_, a), Name (_, b) -> N.compare a b

    let pp = pp_name
  end)

  (* A candidate's priority is its tier, then its count of versions. *)
  let count_bits = 40
  let priority tier count = (tier lsl count_bits) lor count
  let count_of priority = priority land ((1 lsl count_bits) - 1)

  (* uv's CONFLICT_THRESHOLD *)
  let conflict_threshold = 5

  (* What the solver keeps for one name. *)
  type known = {
    name : name;
    (* how many conflicts undid its decision, and how many conflicts its
       decision took part in, as uv's ConflictTracker counts *)
    mutable affected : int;
    mutable culprit : int;
    (* its priority among the candidates, or -1 *)
    mutable queued : int;
    (* whether that priority is out of date *)
    mutable stale : bool;
    (* the versions whose dependencies have been asked *)
    mutable asked : Ranges.t;
  }

  (* by the numbers of depender and dependency *)
  module Pairs = Hashtbl.Make (struct
    type t = int

    let equal = Int.equal
    let hash i = i land max_int
  end)

  let pair i j = (i lsl 31) lor j

  (* the dependency incompatibilities in the pool for one depender and
     dependency *)
  type dependency = { mutable held : (incompatibility * Incomp.handle) list }

  (* The state changes in place. Only the partial solution is ever undone. *)
  type state = {
    incomps : Incomp.t;
    dependencies : dependency Pairs.t;
    mutable decision_level : decision_level;
    (* A stamp for each decision level, new each time the level is entered, so
       that what was learnt at a level can be told from what was learnt at an
       earlier visit to it, which a backtrack undid. *)
    mutable stamps : int array;
    mutable stamped : int;
    partial_solution : PS.t;
    (* Candidates for the next decision, prioritised by the number of
       available versions remaining under the current constraints. They are
       brought up to date only when a decision is due: [refresh]. *)
    candidates : PQ.t;
    mutable outdated : known list;
    (* whether conflicts reorder decisions, which they do where no [next] hook
       orders them *)
    bump : bool;
    mutable numbers : known NameMap.t;
    mutable known : known array; (* by number; nothing at 0 *)
    mutable recent : known array;
    (* for the version whose dependencies are being added, the ranges it has
       joined and what they became, so that dependencies shared by the same
       versions share one range *)
    mutable joined : (Ranges.t * Ranges.t) list;
    mutable count : int;
  }

  (* [n] with its number, which is a new one where [n] is new. [recent]
     saves most of the searches: a hash picks the cell [n] would be in, and
     [N.compare] says whether it is, so that a hash at odds with [N.compare]
     costs only the search. *)
  let intern state n =
    let cell = Hashtbl.hash n land (Array.length state.recent - 1) in
    match state.recent.(cell) with
    | { name = Name (_, m) as name; _ } when N.compare m n = 0 -> name
    | _ ->
        let k =
          match NameMap.find_opt n state.numbers with
          | Some k -> k
          | None ->
              let i = state.count + 1 in
              let k =
                {
                  name = Name (i, n);
                  affected = 0;
                  culprit = 0;
                  queued = -1;
                  stale = false;
                  asked = Ranges.empty;
                }
              in
              let held = Array.length state.known in
              if i >= held then begin
                let known = Array.make (max 16 (2 * held)) k in
                Array.blit state.known 0 known 0 held;
                state.known <- known
              end;
              state.known.(i) <- k;
              state.count <- i;
              state.numbers <- NameMap.add n k state.numbers;
              (* room for the names to fall mostly in cells of their own *)
              if 4 * i > Array.length state.recent then
                state.recent <-
                  Array.make (4 * Array.length state.recent) state.recent.(cell);
              k
        in
        state.recent.(Hashtbl.hash n land (Array.length state.recent - 1)) <- k;
        k.name

  let add_incomp state incomp = ignore (Incomp.add state.incomps incomp : Incomp.handle)

  (* As uv does, a name conflicts have often undone is decided before the
     rest, so that its next conflict undoes fewer decisions, and then one
     that has often caused conflicts. *)
  let tier state k =
    if not state.bump then 2
    else if k.affected >= conflict_threshold then 0
    else if k.culprit >= conflict_threshold then 1
    else 2

  (* [k]'s priority: its tier, then its count of available versions in the
     current partial solution. *)
  let priority_of ~vers state k =
    match k.name with
    | Root -> priority (tier state k) 0
    | Name (_, n) ->
        priority (tier state k)
          (Ranges.count (vers n) (PS.range state.partial_solution k.name))

  (* [name]'s place among the candidates may have changed. *)
  let touch state = function
    | Root -> ()
    | Name (i, _) ->
        let k = state.known.(i) in
        if not k.stale then begin
          k.stale <- true;
          state.outdated <- k :: state.outdated
        end

  (* Bring the candidates up to date with the partial solution. *)
  let rec refresh ~vers state =
    match state.outdated with
    | [] -> ()
    | k :: outdated ->
        state.outdated <- outdated;
        k.stale <- false;
        let now =
          if PS.is_pending state.partial_solution k.name then priority_of ~vers state k
          else -1
        in
        if now <> k.queued then begin
          if now >= 0 then PQ.set state.candidates (number k.name) k.name now
          else PQ.remove state.candidates (number k.name);
          k.queued <- now
        end;
        refresh ~vers state

  (* A conflict that undid [affected]'s decision, recorded against it and
     against every other name in [incomp]. A candidate that reaches the
     threshold takes its new tier. *)
  let record_conflict state affected incomp =
    let others =
      List.filter_map
        (function
          | _, (Name _ as m), _ when not (same_name m affected) -> Some m | _ -> None)
        incomp.terms
    in
    if state.bump && others <> [] then begin
      let crossed what name k =
        if k = conflict_threshold then begin
          if !debug_enabled then debug_printf "%a %s %d conflicts\n" pp_name name what k;
          touch state name
        end
      in
      List.iter
        (fun name ->
          let k = state.known.(number name) in
          k.culprit <- k.culprit + 1;
          crossed "has taken part in" name k.culprit)
        others;
      let k = state.known.(number affected) in
      k.affected <- k.affected + 1;
      crossed "has been undone by" affected k.affected
    end

  let enter_level state level =
    if level >= Array.length state.stamps then begin
      let stamps = Array.make (2 * level) 0 in
      Array.blit state.stamps 0 stamps 0 (Array.length state.stamps);
      state.stamps <- stamps
    end;
    state.stamped <- state.stamped + 1;
    state.stamps.(level) <- state.stamped;
    state.decision_level <- level

  (* A contradicted term stays so until a backtrack undoes the level it was
     found at, so its incompatibility need not be looked at again till then,
     as pubgrub-rs's contradicted_incompatibilities has it. *)
  let contradicted state incomp =
    incomp.contradicted_at >= 0
    && incomp.contradicted_at <= state.decision_level
    && state.stamps.(incomp.contradicted_at) = incomp.contradicted_stamp

  let set_contradicted state incomp =
    incomp.contradicted_at <- state.decision_level;
    incomp.contradicted_stamp <- state.stamps.(state.decision_level)

  (* Push an assignment onto the partial solution at the current decision
     level. *)
  let add_assignment state assignment =
    PS.add state.partial_solution state.decision_level assignment;
    touch state (PS.assignment_name assignment)

  let rec conflict_resolution state original_incomp incomp :
      (incompatibility * term, incompatibility) Result.t =
    if !debug_enabled then
      debug_printf "conflict resolution on: %a\n" pp_incompatibility incomp;
    match incomp.terms with
    | [] -> Error incomp
    | [ (Pos, Root, _) ] -> Error incomp
    | _ -> (
        match PS.find_satisfier state.partial_solution incomp with
        | None -> failwith "Incompatibility not satisfied"
        | Some ((satisfier, satisfier_decision_level), previous_satisfier_level) -> (
            if !debug_enabled then
              debug_printf "satisfiying assignment on level %d: %a\n"
                satisfier_decision_level PS.pp_assignment satisfier;
            let name = PS.assignment_name satisfier in
            let term = List.find (fun t -> same_name (term_name t) name) incomp.terms in
            let record incomp =
              match name with Name _ -> record_conflict state name incomp | Root -> ()
            in
            match (satisfier, satisfier_decision_level != previous_satisfier_level) with
            | PS.Decision _, _ | PS.RootDecision, _ | _, true ->
                record incomp;
                if !debug_enabled then
                  debug_printf "backtracking to level %d\n" previous_satisfier_level;
                let touched =
                  PS.backtrack state.partial_solution previous_satisfier_level
                in
                if !debug_enabled then
                  debug_printf "solution: %a\n" PS.pp_assignments
                    (PS.assignments state.partial_solution);
                state.decision_level <- previous_satisfier_level;
                List.iter (touch state) touched;
                if incomp != original_incomp then begin
                  if !debug_enabled then
                    debug_printf "new incompatibility %a\n" pp_incompatibility incomp;
                  add_incomp state incomp
                end;
                Ok (incomp, term)
            | PS.Derivation (satisfier_term, cause), _ ->
                let base_terms =
                  incomp.terms @ cause.terms
                  |> List.filter (fun t -> not (same_name (term_name t) (term_name term)))
                in
                let partial_satisfier_term =
                  if term_satisfies satisfier_term term then []
                  else [ term_not_difference satisfier_term term ]
                in
                let prior_cause =
                  incompatibility
                    (normalise_terms (base_terms @ partial_satisfier_term))
                    (Derived (incomp, cause))
                in
                if !debug_enabled then
                  debug_printf "prior cause %a\n" pp_incompatibility prior_cause;
                record prior_cause;
                conflict_resolution state original_incomp prior_cause))

  let rec unit_propagation state changed : (unit, incompatibility) Result.t =
    match changed with
    | [] -> Ok ()
    | name :: changed ->
        if !debug_enabled then debug_printf "unit propagation on: %a\n" pp_name name;
        incompat_propagation state changed (Incomp.find_for_name name state.incomps)

  and incompat_propagation state changed = function
    | Incomp.End -> unit_propagation state changed
    | Link { incomp; older = incomps; _ } when contradicted state incomp ->
        incompat_propagation state changed incomps
    | Link { incomp; older = incomps; _ } -> (
        match PS.incompatibility_status state.partial_solution incomp with
        | All_satisfied -> (
            match conflict_resolution state incomp incomp with
            | Ok (incomp, term) ->
                let assignment = PS.Derivation (negate_term term, incomp) in
                let _, name, _ = term in
                if !debug_enabled then
                  debug_printf "new assignment on level %d: %a\n" state.decision_level
                    PS.pp_assignment assignment;
                add_assignment state assignment;
                unit_propagation state [ name ]
            | Error incomp -> Error incomp)
        | Almost_satisfied term ->
            let assignment = PS.Derivation (negate_term term, incomp) in
            if !debug_enabled then
              debug_printf "new assignment on level %d: %a\n" state.decision_level
                PS.pp_assignment assignment;
            add_assignment state assignment;
            (* which contradicts [term] *)
            set_contradicted state incomp;
            let _, name, _ = term in
            incompat_propagation state (name :: changed) incomps
        | Some_contradicted ->
            set_contradicted state incomp;
            incompat_propagation state changed incomps
        | Incomp_undetermined -> incompat_propagation state changed incomps)

  (* a negative term over the empty range can never be violated: drop it *)
  let drop_tautologies =
    List.filter (function Neg, _, r -> not (Ranges.is_empty r) | _ -> true)

  (* A dependency incompatibility names only versions whose dependencies were
     asked, as a version listed later need not share the dependency. A version
     with the same dependency range as others joins their incompatibility, as
     pubgrub-rs's merge_dependents does, and replaces it in the pool; [dense]
     then lets the union span, or run up to, versions nothing can be listed
     between. [None] when the incompatibility already names [version]. *)
  let add_dependency ?dense ~vers state name n version (dep_name, dep_range) =
    let dep_name = intern state dep_name in
    let key = pair (number name) (number dep_name) in
    let d =
      match Pairs.find_opt state.dependencies key with
      | Some d -> d
      | None ->
          let d = { held = [] } in
          Pairs.add state.dependencies key d;
          d
    in
    let old, old_range =
      match
        List.find_map
          (fun ((i, _) as h) ->
            match i.cause with
            | Dependency ((_, r), (_, dr)) when Ranges.equal dr dep_range -> Some (h, r)
            | _ -> None)
          d.held
      with
      | Some (h, r) -> (Some h, r)
      | None -> (None, Ranges.empty)
    in
    if Ranges.contains version old_range then None
    else
      let range =
        match dense with
        | None -> (
            match List.assq_opt old_range state.joined with
            | Some range -> range
            | None ->
                let range = Ranges.add version old_range in
                state.joined <- (old_range, range) :: state.joined;
                range)
        | Some dense ->
            let named v = V.compare v version = 0 || Ranges.contains v old_range in
            Ranges.union old_range
              (Ranges.contiguous ~dense:(dense n) version (vers n) named)
      in
      let incomp =
        incompatibility
          (if
             (* a negative term over the empty range can never be violated *)
             Ranges.is_empty dep_range
           then [ (Pos, name, range) ]
           else [ (Pos, name, range); (Neg, dep_name, dep_range) ])
          (Dependency ((n, range), (dep_name, dep_range)))
      in
      let held =
        match old with
        | None -> d.held
        | Some ((_, handle) as o) ->
            Incomp.remove handle;
            List.filter (fun h -> h != o) d.held
      in
      d.held <- (incomp, Incomp.add state.incomps incomp) :: held;
      Some incomp

  let greatest vs = List.hd (List.sort (fun a b -> V.compare b a) vs)

  (* The name decided, if any was left to decide. *)
  let make_decision ?dense ~vers ~deps ?next ?choose state =
    refresh ~vers state;
    let assigned n =
      match NameMap.find_opt n state.numbers with
      | Some k -> PS.selection state.partial_solution k.name
      | None -> Unselected
    in
    let unnumbered = function Name (_, n) -> n | Root -> assert false in
    if PQ.is_empty state.candidates then None
    else
      let dflt = PQ.min_elt state.candidates in
      let name =
        match next with
        | None -> dflt
        | Some pick ->
            (* which undecided name is decided first is a heuristic, so any
             name still in the queue is a sound answer; one outside it is
             not, and leaves the queue's own choice standing *)
            let open_names =
              List.map (fun (p, name) -> (name, count_of p)) (PQ.to_list state.candidates)
            in
            let n =
              pick ~assigned (List.map (fun (m, c) -> (unnumbered m, c)) open_names)
            in
            let matches (m, _) =
              let m = unnumbered m in
              m == n || N.compare m n = 0
            in
            Option.fold ~none:dflt ~some:fst (List.find_opt matches open_names)
      in
      let n = unnumbered name in
      let sr = PS.range state.partial_solution name in
      let real_vs = Ranges.filter (vers n) sr in
      if !debug_enabled then debug_printf "deciding on %a: %a\n" N.pp n Ranges.pp sr;
      (match real_vs with
      | [] ->
          let incomp = incompatibility [ (Pos, name, sr) ] NoVersions in
          if !debug_enabled then
            debug_printf "no versions found, adding incompatiblity %a\n"
              pp_incompatibility incomp;
          add_incomp state incomp
      | _ -> (
          let version =
            match choose with
            | None -> greatest real_vs
            | Some pick ->
                (* a pick from outside [real_vs] would decide a version the
                 current constraints exclude, so it is discarded *)
                let v = pick ~assigned n real_vs in
                let matches c = c == v || V.compare c v = 0 in
                Option.value (List.find_opt matches real_vs) ~default:(greatest real_vs)
          in
          if !debug_enabled then debug_printf "trying version %a\n" V.pp version;
          let k = state.known.(number name) in
          let dep_incomps =
            (* asked again, a version's dependencies would add nothing *)
            if Ranges.contains version k.asked then []
            else begin
              k.asked <- Ranges.add version k.asked;
              state.joined <- [];
              List.filter_map
                (add_dependency ?dense ~vers state name n version)
                (deps n version)
            end
          in
          if List.length dep_incomps > 0 then
            if !debug_enabled then
              debug_printf "dependency incompatibilities\n\t%a\n" pp_incompatibilities
                dep_incomps;
          let level = state.decision_level in
          enter_level state (level + 1);
          add_assignment state (PS.Decision (name, version));
          let conflict =
            List.find_opt
              (fun i ->
                match PS.incompatibility_status state.partial_solution i with
                | All_satisfied -> true
                | _ -> false)
              dep_incomps
          in
          match conflict with
          | Some i ->
              if !debug_enabled then debug_printf "not adding decision due to conflict\n";
              List.iter (touch state) (PS.backtrack state.partial_solution level);
              state.decision_level <- level;
              record_conflict state name i
          | None ->
              if !debug_enabled then
                debug_printf "assignment on level %d: %a\n" state.decision_level
                  PS.pp_assignment
                  (PS.Decision (name, version))));
      Some name

  let extract_resolution state =
    List.filter_map
      (function PS.Decision (Name (_, n), v), _ -> Some (n, v) | _ -> None)
      (PS.assignments state.partial_solution)

  let init_incomps query =
    List.map
      (fun ((dep_name, dep_range) as dep) ->
        incompatibility
          (drop_tautologies [ (Pos, Root, Ranges.full); (Neg, dep_name, dep_range) ])
          (RootDependency dep))
      query

  type query = (N.t * Ranges.t) list

  let solve ?next ?choose ?dense ~vers ~deps (query : query) :
      ((N.t * V.t) list, incompatibility) Result.t =
    let state =
      {
        incomps = Incomp.create ();
        dependencies = Pairs.create 64;
        decision_level = 0;
        stamps = Array.make 64 0;
        stamped = 0;
        partial_solution = PS.create ();
        candidates = PQ.create ();
        outdated = [];
        bump = Option.is_none next;
        numbers = NameMap.empty;
        known = [||];
        recent =
          Array.make 1024
            {
              name = Root;
              affected = 0;
              culprit = 0;
              queued = -1;
              stale = false;
              asked = Ranges.empty;
            };
        joined = [];
        count = 0;
      }
    in
    let rec solve_loop decided =
      match unit_propagation state [ decided ] with
      | Error incomp -> Error incomp
      | Ok () -> (
          match make_decision ?dense ~vers ~deps ?next ?choose state with
          | None -> Ok (extract_resolution state)
          | Some decided -> solve_loop decided)
    in
    let incomps =
      init_incomps (List.map (fun (name, range) -> (intern state name, range)) query)
    in
    debug_printf "initial incompatibilities\n\t%a\n" pp_incompatibilities incomps;
    PS.add state.partial_solution 0 PS.RootDecision;
    List.iter (add_incomp state) incomps;
    solve_loop Root

  let explain_terms fmt = function
    | [ (Pos, n, vs); (Neg, m, us) ] | [ (Neg, m, us); (Pos, n, vs) ] ->
        Format.fprintf fmt "%a %a requires %a %a" pp_name n Ranges.pp vs pp_name m
          Ranges.pp us
    | [] | [ (Pos, Root, _) ] -> Format.fprintf fmt "version solving failed"
    | terms ->
        Format.fprintf fmt "%a is forbidden"
          Format.(
            pp_print_list
              ~pp_sep:(fun fmt () -> Format.pp_print_string fmt " or ")
              (fun fmt t -> fprintf fmt "%a" pp_term t))
          terms

  let explain_incompatibility fmt root =
    let line_numbers = Hashtbl.create 16 in
    let line_number = ref 0 in
    let set_line_number cause =
      incr line_number;
      Hashtbl.add line_numbers cause !line_number;
      !line_number
    in
    let is_external incomp = match incomp.cause with Derived _ -> false | _ -> true in
    let rec count_caused incomp = function
      | Derived (c1, c2) ->
          (if c1 == incomp then 1 else 0)
          + (if c2 == incomp then 1 else 0)
          + count_caused incomp c1.cause + count_caused incomp c2.cause
      | _ -> 0
    in
    let rec explain_incomp fmt incomp =
      match incomp.cause with
      | NoVersions -> (
          match incomp.terms with
          | [ (Pos, n, vs) ] ->
              Format.fprintf fmt "no versions of %a match %a" pp_name n Ranges.pp vs
          | terms -> explain_terms fmt terms)
      | Dependency ((d, dr), (n, r)) ->
          Format.fprintf fmt "%a %a -> %a %a" N.pp d Ranges.pp dr pp_name n Ranges.pp r
      | RootDependency (n, r) -> Format.fprintf fmt "root -> %a %a" pp_name n Ranges.pp r
      | Derived (cause1, cause2) ->
          (match (is_external cause1, is_external cause2) with
          | false, false -> (
              match
                ( Hashtbl.find_opt line_numbers cause1,
                  Hashtbl.find_opt line_numbers cause2 )
              with
              | Some line1, Some line2 ->
                  Format.fprintf fmt "Because %a (%d) and %a (%d), %a." explain_terms
                    cause1.terms line1 explain_terms cause2.terms line2 explain_terms
                    incomp.terms
              | Some line1, None ->
                  Format.fprintf fmt "%a\nAnd because %a (%d), %a." explain_incomp cause2
                    explain_terms cause1.terms line1 explain_terms incomp.terms
              | None, Some line2 ->
                  Format.fprintf fmt "%a\nAnd because %a (%d), %a." explain_incomp cause1
                    explain_terms cause2.terms line2 explain_terms incomp.terms
              | None, None -> (
                  let is_simple incomp =
                    match incomp.cause with
                    | Derived (c1, c2) -> is_external c1 && is_external c2
                    | _ -> true
                  in
                  match
                    match (is_simple cause1, is_simple cause2) with
                    | true, _ -> Some (cause1, cause2)
                    | false, true -> Some (cause2, cause1)
                    | false, false -> None
                  with
                  | Some (simple, complex) ->
                      Format.fprintf fmt "%a\n%a\nThus, %a." explain_incomp complex
                        explain_incomp simple explain_terms incomp.terms
                  | None ->
                      let line1 = set_line_number cause1 in
                      let line2 = set_line_number cause2 in
                      Format.fprintf fmt "%a (%d)\n\n%a (%d)\nThus, %a." explain_incomp
                        cause1 line1 explain_incomp cause2 line2 explain_terms
                        incomp.terms))
          | false, _ | _, false -> (
              let derived, ext =
                if is_external cause1 then (cause2, cause1) else (cause1, cause2)
              in
              match Hashtbl.find_opt line_numbers derived with
              | Some line ->
                  Format.fprintf fmt "Because %a and %a (%d), %a." explain_incomp ext
                    explain_terms derived.terms line explain_terms incomp.terms
              | None -> (
                  match
                    match derived.cause with
                    | Derived (c1, c2) -> (
                        let* derived, ext =
                          match (is_external c1, is_external c2) with
                          | true, false -> Some (c2, c1)
                          | false, true -> Some (c1, c2)
                          | _ -> None
                        in
                        match Hashtbl.find_opt line_numbers derived with
                        | None -> Some (derived, ext)
                        | _ -> None)
                    | _ -> None
                  with
                  | Some (prior_derived, prior_external) ->
                      Format.fprintf fmt "%a\nAnd because %a and %a, %a." explain_incomp
                        prior_derived explain_incomp prior_external explain_incomp ext
                        explain_terms incomp.terms
                  | _ ->
                      Format.fprintf fmt "%a\nAnd because %a, %a." explain_incomp derived
                        explain_incomp ext explain_terms incomp.terms))
          | true, true ->
              Format.fprintf fmt "Because %a and %a, %a." explain_incomp cause1
                explain_incomp cause2 explain_terms incomp.terms);
          if count_caused incomp root.cause > 1 then
            Format.fprintf fmt " (%d)" (set_line_number incomp)
          else ()
    in
    explain_incomp fmt root
end
