module type OrderedType = sig
  type t

  val compare : t -> t -> int
  val pp : Format.formatter -> t -> unit
end

module Make (V : OrderedType) : sig
  type t

  val empty : t
  val full : t
  val singleton : V.t -> t
  val of_list : V.t list -> t
  val higher_than : V.t -> t
  val strictly_higher_than : V.t -> t
  val lower_than : V.t -> t
  val strictly_lower_than : V.t -> t
  val between : V.t -> V.t -> t
  val contiguous : ?dense:(V.t -> V.t -> bool) -> V.t -> V.t list -> (V.t -> bool) -> t
  val union : t -> t -> t
  val intersection : t -> t -> t
  val complement : t -> t
  val difference : t -> t -> t
  val equal : t -> t -> bool
  val is_empty : t -> bool
  val contains : V.t -> t -> bool

  val add : V.t -> t -> t
  (** [add v a]: [union (singleton v) a]. *)

  val count : V.t list -> t -> int
  (** [count vs a]: how many of [vs] [a] contains. Quickest for [vs] in order. *)

  val filter : V.t list -> t -> V.t list
  (** [filter vs a]: those of [vs] that [a] contains, in the order they are in. *)

  val subset_of : t -> t -> bool
  val is_disjoint : t -> t -> bool

  type relation = Subset | Disjoint | Overlaps

  val relation : t -> t -> relation
  (** [relation a b]: [Subset] where [subset_of a b], which the empty [a] is of any [b];
      otherwise [Disjoint] where [is_disjoint a b]. *)

  val pp : Format.formatter -> t -> unit
end
