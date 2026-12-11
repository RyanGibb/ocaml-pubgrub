module Make (N : Types.NameType) (V : Types.VersionType) = struct
  include Types.Make (N) (V)

  type t = {
    mutable names : name array;
    mutable newest : int array;
    mutable signed : int array;
    mutable ranges : Ranges.t array;
    mutable owner : int array;
    mutable older : int array;
    mutable newer : int array;
    mutable first : int array;
    mutable kind : int array;
    mutable left : int array;
    mutable right : int array;
    mutable contradicted_at : int array;
    mutable contradicted_stamp : int array;
    mutable count : int;
    mutable terms : int;
    own : (int, Ranges.t) Hashtbl.t;
  }

  let no_versions = 0
  let dependency = 1
  let root_dependency = 2
  let derived = 3
  let unlinked = -2

  let create () =
    {
      names = [| Root |];
      newest = [| -1 |];
      signed = Array.make 64 0;
      ranges = Array.make 64 Ranges.empty;
      owner = Array.make 64 0;
      older = Array.make 64 unlinked;
      newer = Array.make 64 unlinked;
      first = Array.make 32 0;
      kind = Array.make 32 0;
      left = Array.make 32 0;
      right = Array.make 32 0;
      contradicted_at = Array.make 32 (-1);
      contradicted_stamp = Array.make 32 (-1);
      count = 0;
      terms = 0;
      own = Hashtbl.create 1;
    }

  let grown a fill =
    let b = Array.make (2 * Array.length a) fill in
    Array.blit a 0 b 0 (Array.length a);
    b

  let name s i name =
    if i >= Array.length s.names then begin
      s.names <- grown s.names Root;
      s.newest <- Ints.grown s.newest (2 * Array.length s.newest) (-1)
    end;
    s.names.(i) <- name;
    s.newest.(i) <- -1

  let clear s =
    s.count <- 0;
    s.terms <- 0;
    s.newest.(0) <- -1;
    Hashtbl.reset s.own

  let start s i = s.first.(i)
  let stop s i = s.first.(i + 1)
  let signed_term neg n = (n lsl 1) lor if neg then 1 else 0

  (* One more term for the incompatibility being written, which [close]
     ends. *)
  let push s signed range =
    let t = s.terms in
    if t = Array.length s.signed then begin
      s.signed <- Ints.grown s.signed (2 * Array.length s.signed) 0;
      s.ranges <- grown s.ranges Ranges.empty;
      s.owner <- Ints.grown s.owner (2 * Array.length s.owner) 0;
      s.older <- Ints.grown s.older (2 * Array.length s.older) unlinked;
      s.newer <- Ints.grown s.newer (2 * Array.length s.newer) unlinked
    end;
    s.signed.(t) <- signed;
    s.ranges.(t) <- range;
    s.owner.(t) <- s.count;
    s.older.(t) <- unlinked;
    s.terms <- t + 1

  let close s kind left right =
    let i = s.count in
    (* [first] is read one past the newest *)
    if i + 2 >= Array.length s.first then begin
      s.first <- Ints.grown s.first (2 * Array.length s.first) 0;
      s.kind <- Ints.grown s.kind (2 * Array.length s.kind) 0;
      s.left <- Ints.grown s.left (2 * Array.length s.left) 0;
      s.right <- Ints.grown s.right (2 * Array.length s.right) 0;
      s.contradicted_at <-
        Ints.grown s.contradicted_at (2 * Array.length s.contradicted_at) (-1);
      s.contradicted_stamp <-
        Ints.grown s.contradicted_stamp (2 * Array.length s.contradicted_stamp) (-1)
    end;
    s.kind.(i) <- kind;
    s.left.(i) <- left;
    s.right.(i) <- right;
    s.contradicted_at.(i) <- -1;
    s.count <- i + 1;
    s.first.(i + 1) <- s.terms;
    i

  let polarity signed = if signed land 1 = 1 then Neg else Pos
  let term s t = (polarity s.signed.(t), s.names.(s.signed.(t) lsr 1), s.ranges.(t))

  let term_list s i =
    let rec from t = if t = stop s i then [] else term s t :: from (t + 1) in
    from (start s i)

  let write s terms =
    List.iter
      (fun (pol, name, range) -> push s (signed_term (pol = Neg) (number name)) range)
      terms

  let make s terms cause =
    write s terms;
    match cause with
    | `No_versions -> close s no_versions 0 0
    | `Root_dependency n -> close s root_dependency n 0
    | `Derived (a, b) -> close s derived a b

  let depend s depender range dep dep_range =
    if dep = depender then begin
      (* one term per name, or conflict resolution finds the satisfier its
         own previous satisfier and backtracks to the level it is at *)
      push s (signed_term false depender) (Ranges.difference range dep_range);
      Hashtbl.replace s.own s.count dep_range
    end
    else begin
      push s (signed_term false depender) range;
      (* a negative term over the empty range can never be violated *)
      if not (Ranges.is_empty dep_range) then push s (signed_term true dep) dep_range
    end;
    close s dependency dep (-1)

  (* what a dependency is on, which is empty where no term says *)
  let dep_range s i =
    if stop s i - start s i = 2 then s.ranges.(start s i + 1)
    else Option.value (Hashtbl.find_opt s.own i) ~default:Ranges.empty

  let link_term s t =
    let n = s.signed.(t) lsr 1 in
    let o = s.newest.(n) in
    s.older.(t) <- o;
    s.newer.(t) <- -1;
    if o >= 0 then s.newer.(o) <- t;
    s.newest.(n) <- t

  let link s i =
    for t = stop s i - 1 downto start s i do
      link_term s t
    done

  let unlink s i =
    for t = start s i to stop s i - 1 do
      let o = s.older.(t) in
      if o <> unlinked then begin
        let w = s.newer.(t) in
        if o >= 0 then s.newer.(o) <- w;
        if w >= 0 then s.older.(w) <- o else s.newest.(s.signed.(t) lsr 1) <- o
      end
    done

  let term_of s i n =
    let rec from t =
      if t = stop s i then raise Not_found
      else if s.signed.(t) lsr 1 = n then t
      else from (t + 1)
    in
    from (start s i)

  let export s =
    let seen = Hashtbl.create 16 in
    let rec export i =
      match Hashtbl.find_opt seen i with
      | Some incomp -> incomp
      | None ->
          let cause =
            if s.kind.(i) = no_versions then NoVersions
            else if s.kind.(i) = dependency then
              match s.names.(s.signed.(start s i) lsr 1) with
              | Name (_, n) ->
                  Dependency
                    ((n, s.ranges.(start s i)), (s.names.(s.left.(i)), dep_range s i))
              | Root -> assert false
            else if s.kind.(i) = root_dependency then
              RootDependency (s.names.(s.left.(i)), dep_range s i)
            else Derived (export s.left.(i), export s.right.(i))
          in
          let incomp = { terms = term_list s i; cause } in
          Hashtbl.add seen i incomp;
          incomp
    in
    export
end
