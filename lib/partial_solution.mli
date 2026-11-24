(** The partial solution: the assignments the solver has accumulated so far, oldest first,
    told in arrays of integers. An assignment is its place among them. It changes in
    place. *)

module Make (N : Types.NameType) (V : Types.VersionType) : sig
  module Store : module type of Store.Make (N) (V)
  include module type of Types.Make (N) (V)

  type t = {
    mutable name : int array;  (** by assignment: the number of the name it touches *)
    mutable level : int array;  (** by assignment: its decision level *)
    mutable from : int array;
        (** by assignment: the term whose negation a derivation derived, of the
            incompatibility that was its cause, or [decision], or [root_decision] *)
    mutable has_pos : bool array;
        (** by assignment: whether its name is selected after it *)
    mutable range : Ranges.t array;
        (** by assignment: the versions still open to its name after it *)
    mutable decided : int array;
        (** by assignment: the decision that gave its name a version, or -1 *)
    mutable prev : int array;
        (** by assignment: the one before it to touch the same name, or -1 *)
    mutable against : int array;
        (** by assignment: the term whose range was last set against [range], a name's
            incompatibilities often sharing one and being looked at one after another *)
    mutable stood : int array;  (** how the two stood, or -1 *)
    mutable version : V.t array;  (** by assignment: what a decision chose *)
    mutable length : int;
    mutable last : int array;
        (** by the name's number: the newest assignment to touch it, or -1 *)
    mutable root : int;  (** the root's decision, or -1 *)
    mutable previous : int;  (** the previous satisfier level [find_satisfier] found *)
    mutable found : int array;
  }

  val decision : int
  val root_decision : int
  val create : unit -> t

  val clear : t -> unit
  (** Forget everything, keeping the room made. *)

  val room : t -> int -> unit
  (** [room ps n]: [n] is a name's number. Every name must be told before anything asks of
      it. *)

  val add_root : t -> unit
  (** Push the root's decision, at level 0. *)

  val decide : t -> decision_level -> int -> V.t -> unit
  (** [decide ps lvl n v]: push the decision of [v] for the name numbered [n]. *)

  val derive : t -> Store.t -> decision_level -> int -> unit
  (** [derive ps s lvl t]: push the derivation of the negation of term [t]. *)

  val backtrack : t -> decision_level -> unit
  (** [backtrack ps level]: drop every assignment whose decision level exceeds [level].
      Those dropped can still be read past [length] until the next is pushed. *)

  val range : t -> int -> Ranges.t
  (** [range ps n]: the intersection of all constraints on the name numbered [n]. *)

  val selection : t -> int -> selection

  val is_pending : t -> int -> bool
  (** Whether a name has a Pos derivation but no Decision yet, which makes it a candidate
      for the next decision. *)

  val decisions : t -> (int * V.t) list
  (** Each name decided, by number, with its version, newest first. *)

  val all_satisfied : int
  val some_contradicted : int
  val incomp_undetermined : int

  val status : t -> Store.t -> int -> int
  (** How an incompatibility stands: one of the three above, or its one undetermined term
      where the rest are satisfied. *)

  val find_satisfier : t -> Store.t -> int -> int
  (** The earliest assignment whose inclusion first makes an incompatibility all
      satisfied, leaving in [previous] the previous satisfier level: the decision level at
      which some prefix of the earlier assignments plus the satisfier first satisfies it
      (0 if the satisfier needs no prefix). -1 if it is not satisfied. *)

  val pp_assignment : t -> Store.t -> Format.formatter -> int -> unit

  val pp_assignments : t -> Store.t -> Format.formatter -> unit -> unit
  (** The assignments, newest first. *)
end
