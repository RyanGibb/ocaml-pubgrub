module Make (N : Types.NameType) (V : Types.VersionType) = struct
  module Store = Store.Make (N) (V)
  include Types.Make (N) (V)

  type t = {
    mutable name : int array;
    mutable level : int array;
    mutable from : int array;
    mutable has_pos : bool array;
    mutable range : Ranges.t array;
    mutable decided : int array;
    mutable prev : int array;
    mutable against : int array;
    mutable stood : int array;
    mutable version : V.t array;
    mutable length : int;
    mutable last : int array;
    mutable root : int;
    mutable previous : int;
    mutable found : int array;
  }

  let decision = -1
  let root_decision = -2

  let create () =
    {
      name = Array.make 64 0;
      level = Array.make 64 0;
      from = Array.make 64 0;
      has_pos = Array.make 64 false;
      range = Array.make 64 Ranges.empty;
      decided = Array.make 64 (-1);
      prev = Array.make 64 (-1);
      against = Array.make 64 0;
      stood = Array.make 64 (-1);
      version = [||];
      length = 0;
      last = Array.make 64 (-1);
      root = -1;
      previous = 0;
      found = Array.make 16 0;
    }

  let grown a fill =
    let b = Array.make (2 * Array.length a) fill in
    Array.blit a 0 b 0 (Array.length a);
    b

  let rec room ps n =
    if n >= Array.length ps.last then begin
      ps.last <- Ints.grown ps.last (2 * Array.length ps.last) (-1);
      room ps n
    end
    else ps.last.(n) <- -1

  let clear ps =
    ps.length <- 0;
    ps.root <- -1

  let push ps n level from =
    let k = ps.length in
    if k = Array.length ps.name then begin
      ps.name <- Ints.grown ps.name (2 * Array.length ps.name) 0;
      ps.level <- Ints.grown ps.level (2 * Array.length ps.level) 0;
      ps.from <- Ints.grown ps.from (2 * Array.length ps.from) 0;
      ps.has_pos <- grown ps.has_pos false;
      ps.range <- grown ps.range Ranges.empty;
      ps.decided <- Ints.grown ps.decided (2 * Array.length ps.decided) (-1);
      ps.prev <- Ints.grown ps.prev (2 * Array.length ps.prev) (-1);
      ps.against <- Ints.grown ps.against (2 * Array.length ps.against) 0;
      ps.stood <- Ints.grown ps.stood (2 * Array.length ps.stood) (-1)
    end;
    ps.name.(k) <- n;
    ps.level.(k) <- level;
    ps.from.(k) <- from;
    ps.length <- k + 1;
    k

  (* [k] is now the newest assignment to touch [n]. *)
  let attach ps k n has_pos range decided =
    ps.prev.(k) <- ps.last.(n);
    ps.has_pos.(k) <- has_pos;
    ps.range.(k) <- range;
    ps.decided.(k) <- decided;
    ps.stood.(k) <- -1;
    ps.last.(n) <- k

  let add_root ps = ps.root <- push ps 0 0 root_decision

  let decide ps level n v =
    let k = push ps n level decision in
    if Array.length ps.version <= k then begin
      let version = Array.make (Array.length ps.name) v in
      Array.blit ps.version 0 version 0 (Array.length ps.version);
      ps.version <- version
    end;
    ps.version.(k) <- v;
    attach ps k n true (Ranges.singleton v) k

  let derive ps (s : Store.t) level t =
    let signed = s.signed.(t) in
    let n = signed lsr 1 in
    let k = push ps n level t in
    if n > 0 then begin
      (* what is derived is the term's negation *)
      let pos = signed land 1 = 1 and r = s.ranges.(t) in
      let p = ps.last.(n) in
      let sr = if p >= 0 then ps.range.(p) else Ranges.full in
      attach ps k n
        (pos || (p >= 0 && ps.has_pos.(p)))
        (if pos then Ranges.intersection r sr else Ranges.difference sr r)
        (if p >= 0 then ps.decided.(p) else -1)
    end

  let backtrack ps level =
    let k = ref ps.length in
    while !k > 0 && ps.level.(!k - 1) > level do
      decr k;
      let n = ps.name.(!k) in
      (* each assignment is the newest to touch its name *)
      if n > 0 then ps.last.(n) <- ps.prev.(!k)
    done;
    ps.length <- !k

  let range ps n =
    let k = ps.last.(n) in
    if k >= 0 then ps.range.(k) else Ranges.full

  let selection ps n =
    let k = ps.last.(n) in
    if k < 0 || not ps.has_pos.(k) then Unselected
    else if ps.decided.(k) >= 0 then Decided ps.version.(ps.decided.(k))
    else Entailed ps.range.(k)

  let is_pending ps n =
    let k = ps.last.(n) in
    k >= 0 && ps.has_pos.(k) && ps.decided.(k) < 0

  let decisions ps =
    let rec from k acc =
      if k = ps.length then acc
      else if ps.from.(k) = decision then
        from (k + 1) ((ps.name.(k), ps.version.(k)) :: acc)
      else from (k + 1) acc
    in
    from 0 []

  let satisfied = 0
  let contradicted = 1
  let undetermined = 2

  let relation ps (s : Store.t) k t vs : Ranges.relation =
    if ps.stood.(k) >= 0 && s.ranges.(ps.against.(k)) == vs then
      match ps.stood.(k) with 0 -> Subset | 1 -> Disjoint | _ -> Overlaps
    else begin
      let r = Ranges.relation ps.range.(k) vs in
      ps.against.(k) <- t;
      ps.stood.(k) <- (match r with Subset -> 0 | Disjoint -> 1 | Overlaps -> 2);
      r
    end

  let term_status ps (s : Store.t) t =
    let signed = s.signed.(t) in
    let n = signed lsr 1 and neg = signed land 1 in
    if n = 0 then
      if ps.root >= 0 then neg else if neg = 1 then satisfied else undetermined
    else
      let vs = s.ranges.(t) in
      let k = ps.last.(n) in
      if k < 0 then
        (* nothing is known of the name *)
        if Ranges.is_empty vs then 1 - neg else undetermined
      else
        let d = ps.decided.(k) in
        if d >= 0 then if Ranges.contains ps.version.(d) vs then neg else 1 - neg
        else
          match relation ps s k t vs with
          | Disjoint -> 1 - neg
          | Subset ->
              (* Nothing forces an unselected name into [vs], but what has
                 been ruled out for it may keep it out. *)
              if ps.has_pos.(k) then neg
              else if Ranges.is_empty ps.range.(k) then 1 - neg
              else undetermined
          | Overlaps -> undetermined

  let all_satisfied = -1
  let some_contradicted = -2
  let incomp_undetermined = -3

  let status ps (s : Store.t) i =
    let stop = s.first.(i + 1) in
    let rec go t acc =
      if t = stop then acc
      else
        let st = term_status ps s t in
        if st = satisfied then go (t + 1) acc
        else if st = contradicted then some_contradicted
        else if acc = all_satisfied then go (t + 1) t
        else go (t + 1) incomp_undetermined
    in
    go s.first.(i) all_satisfied

  (* Term satisfaction is monotone: constraint states only narrow as
     assignments accumulate, so once a term is satisfied it stays satisfied.
     An incompatibility thus becomes All_satisfied exactly when its last term
     does, letting us search per term instead of replaying all assignments. *)
  let satisfies neg vs has_pos sr =
    if neg then Ranges.is_disjoint sr vs else has_pos && Ranges.subset_of sr vs

  (* The earliest of [k] and the assignments before it to touch the same name
     that [holds] of, or [none] if it does not hold of [k]. *)
  let rec earliest ps holds k none =
    if k < 0 || not (holds ps.has_pos.(k) ps.range.(k)) then none
    else earliest ps holds ps.prev.(k) k

  (* The assignment after which term [t] is first satisfied: -1 when none is
     needed, -2 if it never is. *)
  let satisfaction ps (s : Store.t) t =
    let signed = s.signed.(t) in
    let n = signed lsr 1 and neg = signed land 1 = 1 in
    if n = 0 then
      if ps.root >= 0 then if neg then -2 else ps.root else if neg then -1 else -2
    else
      let vs = s.ranges.(t) in
      if satisfies neg vs false Ranges.full then -1
      else earliest ps (satisfies neg vs) ps.last.(n) (-2)

  let find_satisfier ps (s : Store.t) i =
    let start = s.first.(i) and stop = s.first.(i + 1) in
    if stop - start > Array.length ps.found then
      ps.found <- Array.make (2 * (stop - start)) 0;
    let found = ps.found in
    let rec all t =
      t = stop
      ||
      let k = satisfaction ps s t in
      found.(t - start) <- k;
      k > -2 && all (t + 1)
    in
    if start = stop || not (all start) then -1
    else begin
      let best = ref start in
      for t = start + 1 to stop - 1 do
        if found.(t - start) > found.(!best - start) then best := t
      done;
      let best = !best in
      let k = found.(best - start) in
      if k < 0 then
        (* Degenerate: satisfied with no assignments at all; mirror the
           replay-based behavior of reporting the oldest assignment. *)
        if ps.length = 0 then -1
        else begin
          ps.previous <- ps.level.(0);
          0
        end
      else begin
        (* The previous satisfier: the latest point at which every term
           except the satisfier's own contribution is satisfied, i.e. the
           level [i] would still be satisfied at were the satisfier the only
           assignment above it. *)
        let others = ref (-1) in
        for t = start to stop - 1 do
          if t <> best && found.(t - start) > !others then others := found.(t - start)
        done;
        let signed = s.signed.(best) in
        let n = signed lsr 1 and neg = signed land 1 = 1 in
        let own =
          if n = 0 then -1
          else
            let vs = s.ranges.(best) in
            let from = ps.from.(k) in
            let satisfied_with has_pos sr =
              if from < 0 then satisfies neg vs true ps.range.(k)
              else
                let r = s.ranges.(from) in
                if s.signed.(from) land 1 = 1 then
                  satisfies neg vs true (Ranges.intersection r sr)
                else satisfies neg vs has_pos (Ranges.difference sr r)
            in
            if satisfied_with false Ranges.full then -1
            else earliest ps satisfied_with ps.prev.(k) (-1)
        in
        let prev = if own > !others then own else !others in
        ps.previous <- (if prev >= 0 then ps.level.(prev) else 0);
        k
      end
    end

  let pp_assignment ps (s : Store.t) fmt k =
    let from = ps.from.(k) in
    if from = decision then
      Format.fprintf fmt "Decision %a %a" pp_name
        s.names.(ps.name.(k))
        V.pp ps.version.(k)
    else if from = root_decision then Format.fprintf fmt "Decision root"
    else
      Format.fprintf fmt "Derivation %a due to incompatibility %a" pp_term
        (negate_term (Store.term s from))
        pp_incompatibility
        (Store.export s s.owner.(from))

  let pp_assignments ps s fmt () =
    for k = ps.length - 1 downto 0 do
      Format.fprintf fmt "(%d: %a)" ps.level.(k) (pp_assignment ps s) k;
      if k > 0 then Format.pp_print_string fmt ", "
    done
end
