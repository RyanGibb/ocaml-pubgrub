(** Min priority queue of names, each with an integer priority. Ties broken by the name's
    own [compare]. It changes in place, and tells names apart by number. Inserting and
    removing are O(log n). *)

module Make (N : Types.NameType) : sig
  type t

  val create : unit -> t

  val clear : t -> unit
  (** Empty the queue, keeping the room made. *)

  val set : t -> int -> N.t -> int -> unit
  (** [set pq number n p]: put name [n], numbered [number], in the queue with priority
      [p], or change its priority to [p] if it is there. *)

  val remove : t -> int -> unit
  (** [remove pq number]: drop the name numbered [number] from the queue if present. *)

  val is_empty : t -> bool

  val min_elt : t -> N.t
  (** [min_elt pq]: the name with the smallest priority in a queue that is not empty. *)

  val to_list : t -> (int * N.t) list
  (** [to_list pq]: every [(priority, name)] pair in priority order. O(n log n). *)
end
