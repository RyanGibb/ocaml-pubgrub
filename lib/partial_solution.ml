module Make (N : Types.NameType) (V : Types.VersionType) = struct
  include Types.Make (N) (V)

  type assignment =
    | Decision of name * V.t
    | RootDecision
    | Derivation of term * incompatibility

  (* One assignment touching a name, with the cumulative constraint state for
     that name after applying it. *)
  type entry = {
    index : int; (* global chronological sequence number *)
    level : decision_level;
    assignment : assignment;
    (* after this assignment: whether the name is selected, and the versions
       still open to it *)
    has_pos : bool;
    range : Ranges.t;
    (* the range last set against [range], and how the two stood, or -1: a
       name's incompatibilities often share a range, and are looked at one
       after another *)
    mutable against : Ranges.t;
    mutable stood : int;
    decided : V.t option; (* the version the Decision up to this one chose *)
  }

  (* The assignments touching one name, oldest first, in the first [length]
     cells. *)
  type history = { mutable entries : entry array; mutable length : int }

  (* Assignment levels are non-decreasing in chronological order (backtracking
     truncates to a prefix and resumes at the target level), so dropping
     assignments above a level always removes a newest-first prefix. *)
  type t = {
    mutable assignments : (assignment * decision_level) list; (* newest first *)
    mutable by_name : history array; (* by the name's number *)
    mutable root : (int * decision_level) option;
    mutable next_index : int;
  }

  let create () = { assignments = []; by_name = [||]; root = None; next_index = 0 }

  let assignment_name = function
    | Decision (name, _) -> name
    | RootDecision -> Root
    | Derivation ((_, name, _), _) -> name

  (* What an assignment leaves of the versions [sr] open to its name, and
     whether the name is then selected. *)
  let narrow sr = function
    | Decision (_, v) -> Ranges.singleton v
    | Derivation ((Pos, _, r), _) -> Ranges.intersection r sr
    | Derivation ((Neg, _, r), _) -> Ranges.difference sr r
    | RootDecision -> sr

  let selects has_pos = function
    | Decision _ | Derivation ((Pos, _, _), _) -> true
    | Derivation ((Neg, _, _), _) | RootDecision -> has_pos

  let no_history = { entries = [||]; length = 0 }

  let history ps name =
    let i = number name in
    if i < Array.length ps.by_name then ps.by_name.(i) else no_history

  let add ps lvl a =
    let index = ps.next_index in
    ps.assignments <- (a, lvl) :: ps.assignments;
    ps.next_index <- index + 1;
    match a with
    | RootDecision -> ps.root <- Some (index, lvl)
    | Derivation ((_, Root, _), _) | Decision (Root, _) -> ()
    | Decision (Name (i, _), _) | Derivation ((_, Name (i, _), _), _) ->
        let held = Array.length ps.by_name in
        if i >= held then
          ps.by_name <-
            Array.init
              (max (i + 1) (2 * held))
              (fun k ->
                if k < held then ps.by_name.(k) else { entries = [||]; length = 0 });
        let h = ps.by_name.(i) in
        let entry =
          if h.length > 0 then
            let e = h.entries.(h.length - 1) in
            {
              index;
              level = lvl;
              assignment = a;
              has_pos = selects e.has_pos a;
              range = narrow e.range a;
              against = Ranges.empty;
              stood = -1;
              decided = (match a with Decision (_, v) -> Some v | _ -> e.decided);
            }
          else
            {
              index;
              level = lvl;
              assignment = a;
              has_pos = selects false a;
              range = narrow Ranges.full a;
              against = Ranges.empty;
              stood = -1;
              decided = (match a with Decision (_, v) -> Some v | _ -> None);
            }
        in
        if h.length = Array.length h.entries then begin
          let entries = Array.make (max 4 (2 * h.length)) entry in
          Array.blit h.entries 0 entries 0 h.length;
          h.entries <- entries
        end;
        h.entries.(h.length) <- entry;
        h.length <- h.length + 1

  let backtrack ps level =
    (* each assignment is the newest entry of its name *)
    let rec undo touched = function
      | (a, lvl) :: rest when lvl > level -> (
          match assignment_name a with
          | Root -> undo touched rest
          | Name _ as name ->
              let h = ps.by_name.(number name) in
              h.length <- h.length - 1;
              undo (name :: touched) rest)
      | assignments ->
          ps.assignments <- assignments;
          touched
    in
    undo [] ps.assignments

  let assignments ps = ps.assignments

  let range ps name =
    let h = history ps name in
    if h.length > 0 then h.entries.(h.length - 1).range else Ranges.full

  let selection ps name =
    let h = history ps name in
    if h.length = 0 then Unselected
    else
      let e = h.entries.(h.length - 1) in
      if not e.has_pos then Unselected
      else match e.decided with Some v -> Decided v | None -> Entailed e.range

  let is_decided ps name =
    let h = history ps name in
    h.length > 0 && Option.is_some h.entries.(h.length - 1).decided

  let is_pending ps name =
    let h = history ps name in
    h.length > 0
    &&
    let e = h.entries.(h.length - 1) in
    e.has_pos && Option.is_none e.decided

  let root_selected ps = ps.root <> None

  let relation e vs : Ranges.relation =
    if e.stood >= 0 && e.against == vs then
      match e.stood with 0 -> Subset | 1 -> Disjoint | _ -> Overlaps
    else begin
      let r = Ranges.relation e.range vs in
      e.against <- vs;
      e.stood <- (match r with Subset -> 0 | Disjoint -> 1 | Overlaps -> 2);
      r
    end

  let term_status ps (pol, name, vs) =
    match name with
    | Root -> (
        match (root_selected ps, pol) with
        | true, Pos -> Satisfied
        | true, Neg -> Contradicted
        | false, Pos -> Undetermined
        | false, Neg -> Satisfied)
    | Name _ -> (
        let h = history ps name in
        if h.length = 0 then
          (* nothing is known of [name] *)
          match pol with
          | Pos -> if Ranges.is_empty vs then Contradicted else Undetermined
          | Neg -> if Ranges.is_empty vs then Satisfied else Undetermined
        else
          let e = h.entries.(h.length - 1) in
          let within = match pol with Pos -> Satisfied | Neg -> Contradicted
          and without = match pol with Pos -> Contradicted | Neg -> Satisfied in
          match e.decided with
          | Some v -> if Ranges.contains v vs then within else without
          | None -> (
              match relation e vs with
              | Disjoint -> without
              | Subset ->
                  (* Nothing forces an unselected name into [vs], but what has
                     been ruled out for it may keep it out. *)
                  if e.has_pos then within
                  else if Ranges.is_empty e.range then without
                  else Undetermined
              | Overlaps -> Undetermined))

  let rec status ps s = function
    | [] -> s
    | t :: ts -> (
        match (s, term_status ps t) with
        | All_satisfied, Satisfied -> status ps All_satisfied ts
        | All_satisfied, Undetermined -> status ps (Almost_satisfied t) ts
        | Almost_satisfied _, Satisfied -> status ps s ts
        | Almost_satisfied _, Undetermined -> status ps Incomp_undetermined ts
        | Some_contradicted, _ -> Some_contradicted
        | _, Contradicted -> Some_contradicted
        | Incomp_undetermined, _ -> status ps Incomp_undetermined ts)

  let incompatibility_status ps incomp : incomp_status =
    status ps All_satisfied incomp.terms

  (* Term satisfaction is monotone: constraint states only narrow as
     assignments accumulate, so once a term is satisfied it stays satisfied.
     An incompatibility thus becomes All_satisfied exactly when its last term
     does, letting us search per term instead of replaying all assignments. *)
  let satisfies (pol, _, vs) has_pos sr =
    match pol with
    | Pos -> has_pos && Ranges.subset_of sr vs
    | Neg -> Ranges.is_disjoint sr vs

  (* Earliest chronological point at which [term] becomes satisfied:
     (index, level, satisfying assignment), with index -1 when no assignment
     is needed. None if it never becomes satisfied. *)
  let term_satisfaction ps ((pol, name, _) as term) =
    match name with
    | Root -> (
        match (ps.root, pol) with
        | Some (index, level), Pos -> Some (index, level, RootDecision)
        | Some _, Neg -> None
        | None, Pos -> None
        | None, Neg -> Some (-1, 0, RootDecision))
    | Name _ ->
        if satisfies term false Ranges.full then Some (-1, 0, RootDecision)
        else
          let h = history ps name in
          let rec first k =
            if k >= h.length then None
            else
              let e = h.entries.(k) in
              if satisfies term e.has_pos e.range then
                Some (e.index, e.level, e.assignment)
              else first (k + 1)
          in
          first 0

  let find_satisfier ps incomp =
    let rec satisfactions acc = function
      | [] -> Some (List.rev acc)
      | t :: ts -> (
          match term_satisfaction ps t with
          | None -> None
          | Some s -> satisfactions ((t, s) :: acc) ts)
    in
    match satisfactions [] incomp.terms with
    | None | Some [] -> None
    | Some (first :: rest) ->
        let sat_term, (sat_index, sat_level, sat_assignment) =
          List.fold_left
            (fun ((_, (best_index, _, _)) as best) ((_, (index, _, _)) as cur) ->
              if index > best_index then cur else best)
            first rest
        in
        if sat_index < 0 then
          (* Degenerate: satisfied with no assignments at all; mirror the
             replay-based behavior of reporting the oldest assignment. *)
          match List.rev ps.assignments with
          | [] -> None
          | (a, lvl) :: _ -> Some ((a, lvl), lvl)
        else
          (* The previous satisfier: the latest point at which every term
             except the satisfier's own contribution is satisfied, i.e. the
             level [incomp] would still be satisfied at were the satisfier
             the only assignment above it. *)
          let others_prev =
            List.fold_left
              (fun (best_index, best_level) (t, (index, level, _)) ->
                if t == sat_term || index <= best_index then (best_index, best_level)
                else (index, level))
              (-1, 0) (first :: rest)
          in
          let own_prev =
            match sat_term with
            | _, Root, _ -> (-1, 0)
            | _, (Name _ as name), _ ->
                let satisfied_with has_pos sr =
                  satisfies sat_term
                    (selects has_pos sat_assignment)
                    (narrow sr sat_assignment)
                in
                if satisfied_with false Ranges.full then (-1, 0)
                else
                  let h = history ps name in
                  let rec walk k =
                    if k >= h.length then (-1, 0)
                    else
                      let e = h.entries.(k) in
                      if e.index >= sat_index then (-1, 0)
                      else if satisfied_with e.has_pos e.range then (e.index, e.level)
                      else walk (k + 1)
                  in
                  walk 0
          in
          let prev_index, prev_level =
            if fst own_prev > fst others_prev then own_prev else others_prev
          in
          let previous_level = if prev_index >= 0 then prev_level else 0 in
          Some ((sat_assignment, sat_level), previous_level)

  let pp_assignment fmt = function
    | Decision (name, v) -> Format.fprintf fmt "Decision %a %a" pp_name name V.pp v
    | RootDecision -> Format.fprintf fmt "Decision root"
    | Derivation (term, cause) ->
        Format.fprintf fmt "Derivation %a due to incompatibility %a" pp_term term
          pp_incompatibility cause

  let pp_assignments fmt =
    Format.(
      pp_print_list
        ~pp_sep:(fun fmt () -> Format.pp_print_string fmt ", ")
        (fun fmt (a, d) -> fprintf fmt "(%d: %a)" d pp_assignment a))
      fmt
end
