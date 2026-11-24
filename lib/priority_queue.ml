module Make (N : Types.NameType) = struct
  (* A binary heap of names' numbers in the first [size] cells of [heap].
     By number: the name, its priority, and the cell its number is in, or -1. *)
  type t = {
    mutable size : int;
    mutable heap : int array;
    mutable names : N.t array;
    mutable priority : int array;
    mutable cell : int array;
  }

  let create () = { size = 0; heap = [||]; names = [||]; priority = [||]; cell = [||] }

  let clear pq =
    pq.size <- 0;
    Array.fill pq.cell 0 (Array.length pq.cell) (-1)

  let before pq a b =
    let p = pq.priority.(a) and q = pq.priority.(b) in
    p < q || (p = q && N.compare pq.names.(a) pq.names.(b) < 0)

  let place pq i a =
    pq.heap.(i) <- a;
    pq.cell.(a) <- i

  (* Put [a] in cell [i], which is free, or above it. *)
  let rec up pq i a =
    let parent = (i - 1) / 2 in
    if i > 0 && before pq a pq.heap.(parent) then begin
      place pq i pq.heap.(parent);
      up pq parent a
    end
    else place pq i a

  (* Put [a] in cell [i], which is free, or below it. *)
  let rec down pq i a =
    let left = (2 * i) + 1 in
    if left >= pq.size then place pq i a
    else
      let right = left + 1 in
      let child =
        if right < pq.size && before pq pq.heap.(right) pq.heap.(left) then right
        else left
      in
      if before pq pq.heap.(child) a then begin
        place pq i pq.heap.(child);
        down pq child a
      end
      else place pq i a

  let grow a n fill =
    let b = Array.make n fill in
    Array.blit a 0 b 0 (Array.length a);
    b

  let set pq a n p =
    if a >= Array.length pq.cell then begin
      let room = max (a + 1) (max 16 (2 * Array.length pq.cell)) in
      pq.names <- grow pq.names room n;
      pq.priority <- Ints.grown pq.priority room 0;
      pq.cell <- Ints.grown pq.cell room (-1)
    end;
    if pq.names.(a) != n then pq.names.(a) <- n;
    pq.priority.(a) <- p;
    let i = pq.cell.(a) in
    if i >= 0 then begin
      (* one of these leaves it where it is *)
      up pq i a;
      down pq pq.cell.(a) a
    end
    else begin
      if pq.size = Array.length pq.heap then
        pq.heap <- Ints.grown pq.heap (max 16 (2 * pq.size)) 0;
      pq.size <- pq.size + 1;
      up pq (pq.size - 1) a
    end

  let remove pq a =
    let i = if a < Array.length pq.cell then pq.cell.(a) else -1 in
    if i >= 0 then begin
      pq.cell.(a) <- -1;
      pq.size <- pq.size - 1;
      if i < pq.size then begin
        let last = pq.heap.(pq.size) in
        up pq i last;
        down pq pq.cell.(last) last
      end
    end

  let is_empty pq = pq.size = 0
  let min_elt pq = pq.names.(pq.heap.(0))

  let to_list pq =
    List.sort
      (fun (p, n) (p', n') ->
        let c = Int.compare p p' in
        if c <> 0 then c else N.compare n n')
      (List.init pq.size (fun i -> (pq.priority.(pq.heap.(i)), pq.names.(pq.heap.(i)))))
end
