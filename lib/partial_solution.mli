(** The partial solution: the assignments the solver has accumulated so far. It changes in
    place. *)

module Make (N : Types.NameType) (V : Types.VersionType) : sig
  include module type of Types.Make (N) (V)

  type assignment =
    | Decision of name * V.t
    | RootDecision
    | Derivation of term * incompatibility

  type t

  val create : unit -> t

  val add : t -> decision_level -> assignment -> unit
  (** [add ps lvl a]: push [a] at decision level [lvl] onto [ps]. *)

  val backtrack : t -> decision_level -> name list
  (** [backtrack ps level]: drop every assignment whose decision level exceeds [level].
      Returns the names whose constraints changed, once for each assignment dropped; all
      other names are unaffected. *)

  val assignments : t -> (assignment * decision_level) list
  (** The assignments, newest first. *)

  val range : t -> name -> Ranges.t
  (** [range ps n]: the intersection of all constraints on [n]. *)

  val selection : t -> name -> selection
  val is_decided : t -> name -> bool
  val root_selected : t -> bool

  val is_pending : t -> name -> bool
  (** Whether a name has a Pos derivation but no Decision yet, which makes it a candidate
      for the next decision. *)

  val incompatibility_status : t -> incompatibility -> incomp_status

  val find_satisfier :
    t -> incompatibility -> ((assignment * decision_level) * decision_level) option
  (** The earliest assignment whose inclusion first makes [incomp] All_satisfied, together
      with the previous satisfier level: the decision level at which some prefix of the
      earlier assignments plus the satisfier first satisfies [incomp] (0 if the satisfier
      needs no prefix). [None] if [incomp] is not satisfied. *)

  val pp_assignment : Format.formatter -> assignment -> unit
  val pp_assignments : Format.formatter -> (assignment * decision_level) list -> unit
  val assignment_name : assignment -> name
end
