(** The incompatibilities and their terms, told in arrays of integers: an incompatibility
    is its number, counted from 0 as they are made, and a term is its place among all the
    terms, where those of one incompatibility lie side by side. Nothing made is ever
    dropped: backtracking leaves the store alone. *)

module Make (N : Types.NameType) (V : Types.VersionType) : sig
  include module type of Types.Make (N) (V)

  type t = {
    mutable names : name array;  (** by the name's number *)
    mutable newest : int array;
        (** by the name's number: the newest linked term that mentions it, or -1 *)
    mutable signed : int array;
        (** by term: twice its name's number, and one more where it is negative *)
    mutable ranges : Ranges.t array;  (** by term *)
    mutable owner : int array;  (** by term: its incompatibility *)
    mutable older : int array;
        (** by term: the next older linked term that mentions the same name, or -1 *)
    mutable newer : int array;
    mutable first : int array;
        (** by incompatibility: its first term, the next one's being one past its last *)
    mutable kind : int array;  (** by incompatibility: what caused it *)
    mutable left : int array;
        (** the first of the two a derived one came of, or the name depended on *)
    mutable right : int array;
        (** the second of the two a derived one came of, or the next dependency
            incompatibility of the same depender and dependency, or -1 *)
    mutable contradicted_at : int array;
        (** the decision level at which a term was last found contradicted, -1 before any
            was *)
    mutable contradicted_stamp : int array;  (** that level's stamp at the time *)
    mutable count : int;
    mutable terms : int;
    own : (int, Ranges.t) Hashtbl.t;
        (** by dependency incompatibility of a name on itself: what it is on *)
  }

  val create : unit -> t

  val clear : t -> unit
  (** Forget everything, keeping the room made. *)

  val name : t -> int -> name -> unit
  (** [name s i n]: [n] is the name numbered [i]. Every name must be told before a term
      mentions it. *)

  val start : t -> int -> int
  val stop : t -> int -> int

  val make :
    t ->
    term list ->
    [ `No_versions | `Root_dependency of int | `Derived of int * int ] ->
    int
  (** A new incompatibility, not yet linked. [`Root_dependency n] is the root's dependency
      on the name numbered [n]. *)

  val depend : t -> int -> Ranges.t -> int -> Ranges.t -> int
  (** [depend s depender range dep dep_range]: a new incompatibility, not yet linked, for
      the dependency of [range] of the name numbered [depender] on [dep_range] of the name
      numbered [dep]. Where [dep] is [depender], its one term is [range] less
      [dep_range]. *)

  val dep_range : t -> int -> Ranges.t
  (** What a dependency incompatibility's dependency is on. *)

  val link : t -> int -> unit
  (** [link s i]: from now on [i] is found from each name it mentions, newest first, by
      [newest] and [older]. *)

  val unlink : t -> int -> unit
  (** [unlink s i]: undo [link s i]. Once only. The terms of [i] still lead to those that
      were older. *)

  val term : t -> int -> term
  val term_list : t -> int -> term list

  val term_of : t -> int -> int -> int
  (** [term_of s i n]: the first term of [i] that mentions the name numbered [n]. *)

  val export : t -> int -> incompatibility
  (** [export s] gives each incompatibility as a value, with what it came of, the same
      value each time it is asked for the same one. *)
end
