module type OrderedType = sig
  type t

  val compare : t -> t -> int
  val pp : Format.formatter -> t -> unit
end

module Make (V : OrderedType) = struct
  type bound = Unbounded | Included of V.t | Excluded of V.t

  (* A set of versions is told by where it starts and stops, in ascending
     order: a cut falls just before a version or just after it, and each one
     crosses from outside the set to inside or back. [low] says whether
     everything below the first cut is inside. The [i]th cut falls beside
     [at.(i)], after it where [after.[i]] is ['a']. No two cuts fall in the
     same place, so equal sets are told the same way, and the complement of a
     set shares its cuts. *)
  type t = { low : bool; at : V.t array; after : string }

  let after a i = String.unsafe_get a.after i = 'a'
  let empty = { low = false; at = [||]; after = "" }
  let full = { low = true; at = [||]; after = "" }
  let is_empty a = (not a.low) && Array.length a.at = 0

  let equal a b =
    a == b
    || a.low = b.low
       && Array.length a.at = Array.length b.at
       &&
       let rec same i =
         i < 0
         || (after a i = after b i && V.compare a.at.(i) b.at.(i) = 0 && same (i - 1))
       in
       same (Array.length a.at - 1)

  let singleton v = { low = false; at = [| v; v |]; after = "ba" }
  let higher_than v = { low = false; at = [| v |]; after = "b" }
  let strictly_higher_than v = { low = false; at = [| v |]; after = "a" }
  let lower_than v = { low = true; at = [| v |]; after = "a" }
  let strictly_lower_than v = { low = true; at = [| v |]; after = "b" }

  (* Sorted segments with a gap between each and the next. *)
  let of_segments l =
    let low = match l with (Unbounded, _) :: _ -> true | _ -> false in
    let cuts =
      List.concat_map
        (fun (lo, hi) ->
          (match lo with
            | Unbounded -> []
            | Included v -> [ (v, false) ]
            | Excluded v -> [ (v, true) ])
          @
          match hi with
          | Unbounded -> []
          | Included v -> [ (v, true) ]
          | Excluded v -> [ (v, false) ])
        l
    in
    {
      low;
      at = Array.of_list (List.map fst cuts);
      after = String.concat "" (List.map (fun (_, a) -> if a then "a" else "b") cuts);
    }

  let segments a =
    let n = Array.length a.at in
    let lower i = if after a i then Excluded a.at.(i) else Included a.at.(i) in
    let upper i = if after a i then Included a.at.(i) else Excluded a.at.(i) in
    (* from the [i]th cut, which is where a segment starts *)
    let rec from i =
      if i >= n then []
      else if i + 1 >= n then [ (lower i, Unbounded) ]
      else (lower i, upper (i + 1)) :: from (i + 2)
    in
    if a.low then
      if n = 0 then [ (Unbounded, Unbounded) ] else (Unbounded, upper 0) :: from 1
    else from 0

  let between lo hi =
    if V.compare lo hi >= 0 then empty
    else { low = false; at = [| lo; hi |]; after = "bb" }

  (* The block of [pred]-satisfying versions of [sorted] around [current]
     names no version outside [sorted]: one listed later need not satisfy
     [pred], and an incompatibility recorded over it would outlive the list.
     [dense a b] says nothing can ever be listed strictly between the adjacent
     [a] and [b], so the block may span them with one interval, and its top
     may run up to, excluding, the listed version above it, which lets the
     ranges of neighbouring blocks merge.
     Precondition: pred current = true. *)
  let contiguous ?(dense = fun _ _ -> false) current sorted pred =
    let sorted = List.sort_uniq V.compare sorted in
    let below = List.rev (List.filter (fun v -> V.compare v current < 0) sorted) in
    let above = List.filter (fun v -> V.compare v current > 0) sorted in
    let rec take = function
      | v :: rest when pred v ->
          let block, after = take rest in
          (v :: block, after)
      | rest -> ([], rest)
    in
    let lower, _ = take below in
    let upper, after = take above in
    let top hi =
      match after with next :: _ when dense hi next -> Excluded next | _ -> Included hi
    in
    let rec runs = function
      | [] -> []
      | lo :: rest -> (
          let rec extend hi = function
            | v :: rest when dense hi v -> extend v rest
            | rest -> (hi, rest)
          in
          match extend lo rest with
          | hi, [] -> [ (Included lo, top hi) ]
          | hi, rest -> (Included lo, Included hi) :: runs rest)
    in
    of_segments (runs (List.rev_append lower (current :: upper)))

  let rec ascending = function
    | a :: (b :: _ as rest) -> V.compare a b < 0 && ascending rest
    | _ -> true

  let of_list vs =
    let vs = Array.of_list (if ascending vs then vs else List.sort_uniq V.compare vs) in
    let n = Array.length vs in
    {
      low = false;
      at = Array.init (2 * n) (fun i -> vs.(i / 2));
      after = String.init (2 * n) (fun i -> if i land 1 = 1 then 'a' else 'b');
    }

  let complement a = { a with low = not a.low }

  (* Whether [a]'s [i]th cut falls below [b]'s [j]th, in the same place, or
     above it. *)
  let compare_cuts a i b j =
    let c = V.compare (Array.unsafe_get a.at i) (Array.unsafe_get b.at j) in
    if c <> 0 then c else Bool.compare (after a i) (after b j)

  (* Every operation on two sets walks their cuts in order, keeping whether
     it is inside each, and asks of a table whether that is inside the result:
     bit [2 * in_a + in_b] of the table says. *)
  let inside table in_a in_b =
    (table lsr ((2 * Bool.to_int in_a) + Bool.to_int in_b)) land 1 = 1

  let union_table = 0b1110
  let intersection_table = 0b1000
  let difference_table = 0b0100

  let combine table a b =
    let na = Array.length a.at and nb = Array.length b.at in
    let low = inside table a.low b.low in
    if na + nb = 0 then if low then full else empty
    else begin
      let at = Array.make (na + nb) (if na > 0 then a.at.(0) else b.at.(0)) in
      let flags = Bytes.create (na + nb) in
      let rec walk i j in_a in_b now n =
        if i >= na && j >= nb then n
        else
          let c = if i >= na then 1 else if j >= nb then -1 else compare_cuts a i b j in
          let in_a = if c <= 0 then not in_a else in_a
          and in_b = if c >= 0 then not in_b else in_b in
          let next = inside table in_a in_b in
          if next <> now then begin
            if c <= 0 then begin
              at.(n) <- a.at.(i);
              Bytes.unsafe_set flags n (String.unsafe_get a.after i)
            end
            else begin
              at.(n) <- b.at.(j);
              Bytes.unsafe_set flags n (String.unsafe_get b.after j)
            end
          end;
          walk
            (if c <= 0 then i + 1 else i)
            (if c >= 0 then j + 1 else j)
            in_a in_b next
            (if next <> now then n + 1 else n)
      in
      let n = walk 0 0 a.low b.low low 0 in
      {
        low;
        at = (if n = na + nb then at else Array.sub at 0 n);
        after = Bytes.sub_string flags 0 n;
      }
    end

  (* Whether [combine table a b] would hold anything, from the [i]th cut of
     [a] and the [j]th of [b] on. Nothing here allocates. *)
  let rec any table a b i j in_a in_b =
    inside table in_a in_b
    || (i < Array.length a.at || j < Array.length b.at)
       &&
       let c =
         if i >= Array.length a.at then 1
         else if j >= Array.length b.at then -1
         else compare_cuts a i b j
       in
       any table a b
         (if c <= 0 then i + 1 else i)
         (if c >= 0 then j + 1 else j)
         (if c <= 0 then not in_a else in_a)
         (if c >= 0 then not in_b else in_b)

  let any table a b = any table a b 0 0 a.low b.low

  type relation = Subset | Disjoint | Overlaps

  (* [inner] is whether anything of [a] has been seen inside [b], and [outer]
     whether anything of it has outside. *)
  let rec relate a b i j in_a in_b inner outer =
    let inner = inner || (in_a && in_b) and outer = outer || (in_a && not in_b) in
    if inner && outer then Overlaps
    else if i >= Array.length a.at && ((not in_a) || j >= Array.length b.at) then
      if outer then Disjoint else Subset
    else
      let c =
        if i >= Array.length a.at then 1
        else if j >= Array.length b.at then -1
        else compare_cuts a i b j
      in
      relate a b
        (if c <= 0 then i + 1 else i)
        (if c >= 0 then j + 1 else j)
        (if c <= 0 then not in_a else in_a)
        (if c >= 0 then not in_b else in_b)
        inner outer

  let relation a b = relate a b 0 0 a.low b.low false false
  let is_full a = a.low && Array.length a.at = 0

  (* the cases that need no walk hand back one of the sets as it is *)
  let union a b =
    if is_empty b || is_full a then a
    else if is_empty a || is_full b then b
    else combine union_table a b

  let intersection a b =
    if is_full b || is_empty a then a
    else if is_full a || is_empty b then b
    else combine intersection_table a b

  let difference a b =
    if is_empty b || is_empty a then a
    else if is_full b then empty
    else combine difference_table a b

  let is_disjoint a b = not (any intersection_table a b)
  let subset_of a b = not (any difference_table a b)

  (* The first cut of [a] in [lo, hi) that is not below [v]. *)
  let rec search v a lo hi =
    if lo >= hi then lo
    else
      let mid = (lo + hi) / 2 in
      let c = V.compare (Array.unsafe_get a.at mid) v in
      if c < 0 || (c = 0 && not (after a mid)) then search v a (mid + 1) hi
      else search v a lo mid

  (* The cuts below [v] are a prefix, and [v] is inside if crossing them from
     [low] leaves it so. *)
  let contains v a = a.low <> (search v a 0 (Array.length a.at) land 1 = 1)

  let below a i v =
    let c = V.compare (Array.unsafe_get a.at i) v in
    c < 0 || (c = 0 && not (after a i))

  (* [search v a 0 n] for one who knows where it came out for a version
     listed just before [v]: at [i]. Lists mostly run in order, which puts
     the answer a step or two away; [steps] bounds the walk. *)
  let rec seek v a i steps =
    if i < Array.length a.at && below a i v then
      if steps = 0 then search v a (i + 1) (Array.length a.at)
      else seek v a (i + 1) (steps - 1)
    else if i > 0 && not (below a (i - 1) v) then
      if steps = 0 then search v a 0 (i - 1) else seek v a (i - 1) (steps - 1)
    else i

  let rec count a i c = function
    | [] -> c
    | v :: vs ->
        let i = seek v a i 4 in
        count a i (if a.low <> (i land 1 = 1) then c + 1 else c) vs

  let count vs a = count a 0 0 vs

  let rec filter a i kept = function
    | [] -> List.rev kept
    | v :: vs ->
        let i = seek v a i 4 in
        filter a i (if a.low <> (i land 1 = 1) then v :: kept else kept) vs

  let filter vs a = filter a 0 [] vs

  (* The first cut of [a] in [lo, hi) that is at or above [v]. *)
  let rec first_at v a lo hi =
    if lo >= hi then lo
    else
      let mid = (lo + hi) / 2 in
      if V.compare (Array.unsafe_get a.at mid) v < 0 then first_at v a (mid + 1) hi
      else first_at v a lo mid

  (* A set without [v] gains it by crossing in just before [v] and out just
     after it, or, where it has a cut in either place already, by losing that
     cut. *)
  let add v a =
    if contains v a then a
    else begin
      let n = Array.length a.at in
      let i = first_at v a 0 n in
      let beside k flag = k < n && V.compare a.at.(k) v = 0 && after a k = flag in
      let before = beside i false in
      let k = if before then i + 1 else i in
      let rest = if beside k true then k + 1 else k in
      let fresh = (if before then 0 else 1) + if rest > k then 0 else 1 in
      let m = i + fresh + (n - rest) in
      if m = 0 then if a.low then full else empty
      else begin
        let at = Array.make m v in
        Array.blit a.at 0 at 0 i;
        Array.blit a.at rest at (i + fresh) (n - rest);
        let flags = Bytes.create m in
        Bytes.blit_string a.after 0 flags 0 i;
        if not before then Bytes.set flags i 'b';
        if rest = k then Bytes.set flags (i + fresh - 1) 'a';
        Bytes.blit_string a.after rest flags (i + fresh) (n - rest);
        { low = a.low; at; after = Bytes.unsafe_to_string flags }
      end
    end

  let pp fmt a =
    match segments a with
    | [] -> Format.pp_print_string fmt "∅"
    | [ (Unbounded, Unbounded) ] -> Format.pp_print_string fmt "*"
    | segments ->
        Format.pp_print_list
          ~pp_sep:(fun fmt () -> Format.pp_print_string fmt " ∪ ")
          (fun fmt (lo, hi) ->
            match (lo, hi) with
            | Included a, Included b when V.compare a b = 0 ->
                Format.fprintf fmt "%a" V.pp a
            | _ -> (
                (match lo with
                | Unbounded -> Format.pp_print_string fmt "(-∞"
                | Included v -> Format.fprintf fmt "[%a" V.pp v
                | Excluded v -> Format.fprintf fmt "(%a" V.pp v);
                Format.pp_print_string fmt ", ";
                match hi with
                | Unbounded -> Format.pp_print_string fmt "+∞)"
                | Included v -> Format.fprintf fmt "%a]" V.pp v
                | Excluded v -> Format.fprintf fmt "%a)" V.pp v))
          fmt segments
end
