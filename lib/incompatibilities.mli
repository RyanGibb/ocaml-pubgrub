(** Pool of incompatibilities accumulated during version solving. It only ever changes in
    place: backtracking leaves it alone. *)

module Make (N : Types.NameType) (V : Types.VersionType) : sig
  include module type of Types.Make (N) (V)

  type t

  val create : unit -> t

  type handle
  (** Where an incompatibility sits in the pool. *)

  val add : t -> incompatibility -> handle
  (** [add t i]: register [i] in the pool. *)

  val remove : handle -> unit
  (** [remove h]: drop the incompatibility whose [add] gave [h]. Once only. *)

  (** Incompatibilities that mention one name, newest first. *)
  type chain = private
    | End
    | Link of {
        incomp : incompatibility;
        mutable older : chain;
        mutable newer : chain;
        home : mentions;
      }

  and mentions

  val find_for_name : name -> t -> chain
  (** [find_for_name n t]: incompatibilities that mention [n]. A link [remove] dropped
      still leads to the links that were older than it. *)
end
