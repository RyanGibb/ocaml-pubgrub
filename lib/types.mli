(** Shared types and basic operations used by the PubGrub solver. *)

module type NameType = sig
  type t

  val compare : t -> t -> int
  val pp : Format.formatter -> t -> unit
end

module type VersionType = sig
  type t

  val compare : t -> t -> int
  val pp : Format.formatter -> t -> unit
end

module Make (N : NameType) (V : VersionType) : sig
  module Ranges : module type of Ranges.Make (V)

  (** A name carries its number: the solver numbers names from 1 as it meets them, one
      number to all that compare equal, and the root is 0. *)
  type name = Root | Name of int * N.t

  type package = N.t * V.t
  type polarity = Pos | Neg
  type term = polarity * name * Ranges.t

  (** What the partial solution says about a name: [Entailed r] is forced into the
      solution with [r] the versions still open to it, [Decided v] has its version. *)
  type selection = Unselected | Entailed of Ranges.t | Decided of V.t

  type cause =
    | NoVersions
    | Dependency of (N.t * Ranges.t) * (name * Ranges.t)
    | RootDependency of (name * Ranges.t)
    | Derived of incompatibility * incompatibility

  and incompatibility = {
    terms : term list;
    cause : cause;
    mutable contradicted_at : int;
        (** the decision level at which a term was last found contradicted, -1 before any
            was *)
    mutable contradicted_stamp : int;  (** that level's stamp at the time *)
  }

  val incompatibility : term list -> cause -> incompatibility

  type decision_level = int
  type term_status = Satisfied | Contradicted | Undetermined

  type incomp_status =
    | All_satisfied
    | Some_contradicted
    | Almost_satisfied of term
    | Incomp_undetermined

  val number : name -> int
  val same_name : name -> name -> bool
  val pp_name : Format.formatter -> name -> unit
  val pp_package : Format.formatter -> package -> unit
  val pp_polarity : Format.formatter -> polarity -> unit
  val pp_term : Format.formatter -> term -> unit
  val pp_terms : Format.formatter -> term list -> unit
  val pp_cause : Format.formatter -> cause -> unit
  val pp_incompatibility : Format.formatter -> incompatibility -> unit
  val pp_incompatibilities : Format.formatter -> incompatibility list -> unit
  val term_name : term -> name
  val equal_term : term -> term -> bool
  val equal_terms : term list -> term list -> bool

  val negate_term : term -> term
  (** Flip the polarity of a term. *)

  val term_satisfies : term -> term -> bool
  (** [term_satisfies s t]: does the assignment described by [s] force [t]? *)

  val term_not_difference : term -> term -> term
  (** [term_not_difference s t]: the negation of [s] restricted to outside [t]. Used
      during conflict resolution to build prior causes. *)

  val normalise_terms : term list -> term list
  (** Combine terms in a list that refer to the same name. Positive terms with the same
      name intersect, negative terms with the same name union, and mixed-polarity
      collisions take the difference. *)
end
