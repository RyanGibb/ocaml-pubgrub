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
  module Store = PS.Store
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

  (* For each depender and dependency, by their numbers, the newest dependency
     incompatibility in the pool, which the rest follow by the store's
     [right]. *)
  module Pairs = struct
    type t = { mutable keys : int array; mutable heads : int array; mutable used : int }

    let create () = { keys = Array.make 64 (-1); heads = Array.make 64 (-1); used = 0 }

    let clear p =
      Array.fill p.keys 0 (Array.length p.keys) (-1);
      p.used <- 0

    let key i j = (i lsl 31) lor j

    (* where [key] is, or would go *)
    let probe keys key =
      let mask = Array.length keys - 1 in
      let h = key * 0x9E3779B97F4A7C1 in
      let rec go i =
        let k = Array.unsafe_get keys i in
        if k = key || k < 0 then i else go ((i + 1) land mask)
      in
      go (h lxor (h lsr 29) land mask)

    (* the cell of [key], a new one with no head where it had none *)
    let rec cell p key =
      let i = probe p.keys key in
      if p.keys.(i) = key then i
      else if 2 * (p.used + 1) > Array.length p.keys then begin
        let keys = Array.make (2 * Array.length p.keys) (-1) in
        let heads = Array.make (2 * Array.length p.keys) (-1) in
        Array.iteri
          (fun i k ->
            if k >= 0 then begin
              let j = probe keys k in
              keys.(j) <- k;
              heads.(j) <- p.heads.(i)
            end)
          p.keys;
        p.keys <- keys;
        p.heads <- heads;
        cell p key
      end
      else begin
        p.keys.(i) <- key;
        p.heads.(i) <- -1;
        p.used <- p.used + 1;
        i
      end
  end

  (* The state changes in place. Only the partial solution is ever undone. *)
  type state = {
    store : Store.t;
    dependencies : Pairs.t;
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
    (* the numbers of the names whose priority is out of date, in the first
       [outdated_count] cells *)
    mutable outdated : int array;
    mutable outdated_count : int;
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
    | { name = Name (i, m); _ } as k
      when i <= state.count && state.known.(i) == k && N.compare m n = 0 ->
        i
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
              Store.name state.store i k.name;
              PS.room state.partial_solution i;
              (* room for the names to fall mostly in cells of their own *)
              if 4 * i > Array.length state.recent then
                state.recent <-
                  Array.make (4 * Array.length state.recent) state.recent.(cell);
              k
        in
        state.recent.(Hashtbl.hash n land (Array.length state.recent - 1)) <- k;
        number k.name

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
    | Name (i, n) ->
        priority (tier state k)
          (Ranges.count (vers n) (PS.range state.partial_solution i))

  (* The place among the candidates of the name numbered [i] may have
     changed. *)
  let touch state i =
    if i > 0 then begin
      let k = state.known.(i) in
      if not k.stale then begin
        k.stale <- true;
        let held = Array.length state.outdated in
        if state.outdated_count = held then begin
          state.outdated <- Ints.grown state.outdated (2 * held) 0
        end;
        state.outdated.(state.outdated_count) <- i;
        state.outdated_count <- state.outdated_count + 1
      end
    end

  (* Bring the candidates up to date with the partial solution. *)
  let rec refresh ~vers state =
    if state.outdated_count > 0 then begin
      state.outdated_count <- state.outdated_count - 1;
      let k = state.known.(state.outdated.(state.outdated_count)) in
      k.stale <- false;
      let now =
        if PS.is_pending state.partial_solution (number k.name) then
          priority_of ~vers state k
        else -1
      in
      if now <> k.queued then begin
        if now >= 0 then PQ.set state.candidates (number k.name) k.name now
        else PQ.remove state.candidates (number k.name);
        k.queued <- now
      end;
      refresh ~vers state
    end

  let export state = Store.export state.store

  (* A conflict that undid the decision of the name numbered [affected],
     recorded against it and against every other name in [incomp]. A
     candidate that reaches the threshold takes its new tier. *)
  let record_conflict state affected incomp =
    let s = state.store in
    let start = Store.start s incomp and stop = Store.stop s incomp in
    let other t =
      let n = s.signed.(t) lsr 1 in
      n > 0 && n <> affected
    in
    let rec any t = t < stop && (other t || any (t + 1)) in
    if state.bump && any start then begin
      let crossed what n k =
        if k = conflict_threshold then begin
          if !debug_enabled then
            debug_printf "%a %s %d conflicts\n" pp_name s.names.(n) what k;
          touch state n
        end
      in
      for t = start to stop - 1 do
        if other t then begin
          let n = s.signed.(t) lsr 1 in
          let k = state.known.(n) in
          k.culprit <- k.culprit + 1;
          crossed "has taken part in" n k.culprit
        end
      done;
      let k = state.known.(affected) in
      k.affected <- k.affected + 1;
      crossed "has been undone by" affected k.affected
    end

  let enter_level state level =
    if level >= Array.length state.stamps then begin
      state.stamps <- Ints.grown state.stamps (2 * level) 0
    end;
    state.stamped <- state.stamped + 1;
    state.stamps.(level) <- state.stamped;
    state.decision_level <- level

  (* A contradicted term stays so until a backtrack undoes the level it was
     found at, so its incompatibility need not be looked at again till then,
     as pubgrub-rs's contradicted_incompatibilities has it. *)
  let contradicted state incomp =
    let at = state.store.contradicted_at.(incomp) in
    at >= 0 && at <= state.decision_level
    && state.stamps.(at) = state.store.contradicted_stamp.(incomp)

  let set_contradicted state incomp =
    state.store.contradicted_at.(incomp) <- state.decision_level;
    state.store.contradicted_stamp.(incomp) <- state.stamps.(state.decision_level)

  (* Push the derivation of the negation of term [t] onto the partial
     solution at the current decision level. *)
  let derive state t =
    PS.derive state.partial_solution state.store state.decision_level t;
    if !debug_enabled then
      debug_printf "new assignment on level %d: %a\n" state.decision_level
        (PS.pp_assignment state.partial_solution state.store)
        (state.partial_solution.length - 1);
    touch state (state.store.signed.(t) lsr 1)

  (* Drop every assignment above [level], which becomes the current one. *)
  let backtrack state level =
    let ps = state.partial_solution in
    let top = ps.length in
    PS.backtrack ps level;
    for k = ps.length to top - 1 do
      touch state ps.name.(k)
    done

  (* The incompatibility to learn and the term of it to derive from, or the
     one that shows there is no solution. *)
  let rec conflict_resolution state original incomp : (int * int, int) Result.t =
    let s = state.store and ps = state.partial_solution in
    if !debug_enabled then
      debug_printf "conflict resolution on: %a\n" pp_incompatibility (export state incomp);
    let start = Store.start s incomp in
    let size = Store.stop s incomp - start in
    (* no terms, or the root alone *)
    if size = 0 || (size = 1 && s.signed.(start) = 0) then Error incomp
    else
      let k = PS.find_satisfier ps s incomp in
      if k < 0 then failwith "Incompatibility not satisfied"
      else begin
        let level = ps.level.(k) and previous = ps.previous in
        if !debug_enabled then
          debug_printf "satisfiying assignment on level %d: %a\n" level
            (PS.pp_assignment ps s) k;
        let n = ps.name.(k) in
        let t = Store.term_of s incomp n in
        let from = ps.from.(k) in
        if from < 0 || level <> previous then begin
          if n > 0 then record_conflict state n incomp;
          if !debug_enabled then debug_printf "backtracking to level %d\n" previous;
          let top = ps.length in
          PS.backtrack ps previous;
          if !debug_enabled then debug_printf "solution: %a\n" (PS.pp_assignments ps s) ();
          state.decision_level <- previous;
          for j = ps.length to top - 1 do
            touch state ps.name.(j)
          done;
          if incomp <> original then begin
            if !debug_enabled then
              debug_printf "new incompatibility %a\n" pp_incompatibility
                (export state incomp);
            Store.link s incomp
          end;
          Ok (incomp, t)
        end
        else begin
          let term = Store.term s t in
          let satisfier_term = negate_term (Store.term s from) in
          let cause = s.owner.(from) in
          let base_terms =
            Store.term_list s incomp @ Store.term_list s cause
            |> List.filter (fun u -> not (same_name (term_name u) (term_name term)))
          in
          let partial_satisfier_term =
            if term_satisfies satisfier_term term then []
            else [ term_not_difference satisfier_term term ]
          in
          let prior_cause =
            Store.make s
              (normalise_terms (base_terms @ partial_satisfier_term))
              (`Derived (incomp, cause))
          in
          if !debug_enabled then
            debug_printf "prior cause %a\n" pp_incompatibility (export state prior_cause);
          if n > 0 then record_conflict state n prior_cause;
          conflict_resolution state original prior_cause
        end
      end

  let rec unit_propagation state changed : (unit, int) Result.t =
    match changed with
    | [] -> Ok ()
    | n :: changed ->
        if !debug_enabled then
          debug_printf "unit propagation on: %a\n" pp_name state.store.names.(n);
        incompat_propagation state changed state.store.newest.(n)

  (* from term [t], which mentions the name being propagated, on to the older
     ones that do *)
  and incompat_propagation state changed t =
    if t < 0 then unit_propagation state changed
    else
      let s = state.store in
      let incomp = s.owner.(t) and older = s.older.(t) in
      if contradicted state incomp then incompat_propagation state changed older
      else
        let status = PS.status state.partial_solution s incomp in
        if status = PS.all_satisfied then
          match conflict_resolution state incomp incomp with
          | Ok (_, term) ->
              derive state term;
              unit_propagation state [ state.store.signed.(term) lsr 1 ]
          | Error incomp -> Error incomp
        else if status >= 0 then begin
          derive state status;
          (* which contradicts the term *)
          set_contradicted state incomp;
          incompat_propagation state ((s.signed.(status) lsr 1) :: changed) older
        end
        else begin
          if status = PS.some_contradicted then set_contradicted state incomp;
          incompat_propagation state changed older
        end

  (* a negative term over the empty range can never be violated: drop it *)
  let drop_tautologies =
    List.filter (function Neg, _, r -> not (Ranges.is_empty r) | _ -> true)

  (* A dependency incompatibility names only versions whose dependencies were
     asked, as a version listed later need not share the dependency. A version
     with the same dependency range as others joins their incompatibility, as
     pubgrub-rs's merge_dependents does, and replaces it in the pool; [dense]
     then lets the union span, or run up to, versions nothing can be listed
     between. -1 when the incompatibility already names [version], or when
     [version] is of its own name and in the range it depends on. *)
  let add_dependency ?dense ~vers state name n version (dep_name, dep_range) =
    let s = state.store in
    let dep = intern state dep_name in
    let cell = Pairs.cell state.dependencies (Pairs.key name dep) in
    let heads = state.dependencies.heads in
    (* the one held for the same range, and the one before it *)
    let before = ref (-1) and old = ref heads.(cell) in
    while !old >= 0 && not (Ranges.equal (Store.dep_range s !old) dep_range) do
      before := !old;
      old := s.right.(!old)
    done;
    let before = !before and old = !old in
    let old_range = if old >= 0 then s.ranges.(Store.start s old) else Ranges.empty in
    if
      Ranges.contains version old_range
      || (dep = name && Ranges.contains version dep_range)
    then -1
    else begin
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
      if old >= 0 then begin
        Store.unlink s old;
        if before >= 0 then s.right.(before) <- s.right.(old)
        else heads.(cell) <- s.right.(old)
      end;
      let incomp = Store.depend s name range dep dep_range in
      s.right.(incomp) <- heads.(cell);
      heads.(cell) <- incomp;
      Store.link s incomp;
      incomp
    end

  let greatest vs = List.hd (List.sort (fun a b -> V.compare b a) vs)

  (* The number of the name decided, or -1 if none was left to decide. *)
  let make_decision ?dense ~vers ~deps ?next ?choose state =
    refresh ~vers state;
    let s = state.store and ps = state.partial_solution in
    let assigned n =
      match NameMap.find_opt n state.numbers with
      | Some k -> PS.selection ps (number k.name)
      | None -> Unselected
    in
    let unnumbered = function Name (_, n) -> n | Root -> assert false in
    if PQ.is_empty state.candidates then -1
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
      let n = unnumbered name and i = number name in
      let sr = PS.range ps i in
      let real_vs = Ranges.filter (vers n) sr in
      if !debug_enabled then debug_printf "deciding on %a: %a\n" N.pp n Ranges.pp sr;
      (match real_vs with
      | [] ->
          let incomp = Store.make s [ (Pos, name, sr) ] `No_versions in
          if !debug_enabled then
            debug_printf "no versions found, adding incompatiblity %a\n"
              pp_incompatibility (export state incomp);
          Store.link s incomp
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
          let k = state.known.(i) in
          let rec added = function
            | [] -> []
            | dep :: deps ->
                let incomp = add_dependency ?dense ~vers state i n version dep in
                let rest = added deps in
                if incomp < 0 then rest else incomp :: rest
          in
          let dep_incomps =
            (* asked again, a version's dependencies would add nothing *)
            if Ranges.contains version k.asked then []
            else begin
              k.asked <- Ranges.add version k.asked;
              state.joined <- [];
              added (deps n version)
            end
          in
          if dep_incomps <> [] then
            if !debug_enabled then
              debug_printf "dependency incompatibilities\n\t%a\n" pp_incompatibilities
                (List.map (export state) dep_incomps);
          let level = state.decision_level in
          enter_level state (level + 1);
          PS.decide ps (level + 1) i version;
          touch state i;
          let conflict =
            List.find_opt (fun c -> PS.status ps s c = PS.all_satisfied) dep_incomps
          in
          match conflict with
          | Some c ->
              if !debug_enabled then debug_printf "not adding decision due to conflict\n";
              backtrack state level;
              state.decision_level <- level;
              record_conflict state i c
          | None ->
              if !debug_enabled then
                debug_printf "assignment on level %d: %a\n" state.decision_level
                  (PS.pp_assignment ps s) (ps.length - 1)));
      i

  type query = (N.t * Ranges.t) list

  (* What the last solve to end left, whose arrays the next takes over as
     they are: a solve that starts with small ones spends much of a short
     run growing them. *)
  let spare : state option Atomic.t = Atomic.make None

  (* A solve that needed more terms or assignments than this leaves nothing,
     so that one great solve does not hold its arrays for good. *)
  let spare_limit = 1 lsl 18

  let solve ?next ?choose ?dense ~vers ~deps (query : query) :
      ((N.t * V.t) list, incompatibility) Result.t =
    let state =
      match Atomic.exchange spare None with
      | Some state ->
          Store.clear state.store;
          Pairs.clear state.dependencies;
          PS.clear state.partial_solution;
          PQ.clear state.candidates;
          {
            state with
            decision_level = 0;
            outdated_count = 0;
            bump = Option.is_none next;
            numbers = NameMap.empty;
            joined = [];
            count = 0;
          }
      | None ->
          {
            store = Store.create ();
            dependencies = Pairs.create ();
            decision_level = 0;
            stamps = Array.make 64 0;
            stamped = 0;
            partial_solution = PS.create ();
            candidates = PQ.create ();
            outdated = Array.make 64 0;
            outdated_count = 0;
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
    let s = state.store and ps = state.partial_solution in
    let rec solve_loop decided =
      match unit_propagation state [ decided ] with
      | Error incomp -> Error (export state incomp)
      | Ok () ->
          let decided = make_decision ?dense ~vers ~deps ?next ?choose state in
          if decided < 0 then
            Ok
              (List.map
                 (fun (i, v) ->
                   match s.names.(i) with Name (_, n) -> (n, v) | Root -> assert false)
                 (PS.decisions ps))
          else solve_loop decided
    in
    let query = List.map (fun (name, range) -> (intern state name, range)) query in
    let incomps =
      List.map
        (fun (dep, range) ->
          Store.make s
            (drop_tautologies [ (Pos, Root, Ranges.full); (Neg, s.names.(dep), range) ])
            (`Root_dependency dep))
        query
    in
    debug_printf "initial incompatibilities\n\t%a\n" pp_incompatibilities
      (List.map (export state) incomps);
    PS.add_root ps;
    List.iter (Store.link s) incomps;
    let result = solve_loop 0 in
    if
      Array.length state.store.signed <= spare_limit
      && Array.length state.partial_solution.name <= spare_limit
    then Atomic.set spare (Some state);
    result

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
