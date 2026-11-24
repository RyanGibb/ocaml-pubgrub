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

module Make (N : NameType) (V : VersionType) = struct
  module Ranges = Ranges.Make (V)

  (* A name carries its number: the solver numbers names from 1 as it meets
     them, one number to all that compare equal, and the root is 0. *)
  type name = Root | Name of int * N.t
  type package = N.t * V.t

  let number = function Root -> 0 | Name (i, _) -> i
  let same_name a b = number a = number b

  let pp_name fmt = function
    | Root -> Format.pp_print_string fmt "Root"
    | Name (_, n) -> N.pp fmt n

  let pp_package fmt (n, v) = Format.fprintf fmt "%a %a" N.pp n V.pp v

  type polarity = Pos | Neg
  type term = polarity * name * Ranges.t

  (* [Entailed] is forced into the solution but not yet given a version. *)
  type selection = Unselected | Entailed of Ranges.t | Decided of V.t

  type cause =
    | NoVersions
    | Dependency of (N.t * Ranges.t) * (name * Ranges.t)
    | RootDependency of (name * Ranges.t)
    | Derived of incompatibility * incompatibility

  and incompatibility = {
    terms : term list;
    cause : cause;
    (* the decision level at which a term was last found contradicted, and
       that level's stamp at the time; -1 before any was *)
    mutable contradicted_at : int;
    mutable contradicted_stamp : int;
  }

  let incompatibility terms cause =
    { terms; cause; contradicted_at = -1; contradicted_stamp = -1 }

  type decision_level = int
  type term_status = Satisfied | Contradicted | Undetermined

  type incomp_status =
    | All_satisfied
    | Some_contradicted
    | Almost_satisfied of term
    | Incomp_undetermined

  let pp_polarity fmt = function Pos -> () | Neg -> Format.pp_print_string fmt "not "

  let pp_term fmt (p, n, vs) =
    Format.fprintf fmt "%a%a %a" pp_polarity p pp_name n Ranges.pp vs

  let pp_terms fmt terms =
    Format.fprintf fmt "{%a}"
      Format.(
        pp_print_list
          ~pp_sep:(fun fmt () -> Format.pp_print_string fmt ", ")
          (fun fmt t -> fprintf fmt "%a" pp_term t))
      terms

  let rec pp_cause fmt = function
    | NoVersions -> Format.pp_print_string fmt "no versions"
    | Dependency ((d, dr), (n, r)) ->
        Format.fprintf fmt "dependency %a %a -> %a %a" N.pp d Ranges.pp dr pp_name n
          Ranges.pp r
    | RootDependency (n, r) ->
        Format.fprintf fmt "dependency root -> %a %a" pp_name n Ranges.pp r
    | Derived (i1, i2) ->
        Format.fprintf fmt "(%a and %a)" pp_incompatibility i1 pp_incompatibility i2

  and pp_incompatibility fmt { terms; cause; _ } =
    Format.fprintf fmt "(terms: %a, cause: %a)" pp_terms terms pp_cause cause

  let pp_incompatibilities fmt incomps =
    Format.fprintf fmt "%a"
      Format.(
        pp_print_list
          ~pp_sep:(fun fmt () -> Format.pp_print_string fmt "\n\t")
          (fun fmt i -> fprintf fmt "%a" pp_incompatibility i))
      incomps

  let term_name = function _, name, _ -> name

  let equal_term (p1, n1, r1) (p2, n2, r2) =
    p1 = p2 && same_name n1 n2 && Ranges.equal r1 r2

  let equal_terms a b = List.length a = List.length b && List.for_all2 equal_term a b

  let negate_term = function
    | Pos, name, r -> (Neg, name, r)
    | Neg, name, r -> (Pos, name, r)

  let term_satisfies (sp, _, sr) (tp, _, tr) =
    match (sp, tp) with
    | Pos, Pos -> Ranges.subset_of sr tr
    | Neg, Neg -> Ranges.subset_of tr sr
    | Pos, Neg -> Ranges.is_disjoint sr tr
    (* a negative term never implies selection, so it cannot satisfy a
       positive term -- it only narrows it (partial satisfaction) *)
    | Neg, Pos -> false

  let term_not_difference (sp, sn, sr) (tp, _, tr) =
    match (sp, tp) with
    | Pos, Pos -> (Neg, sn, Ranges.difference sr tr)
    | Neg, Pos -> (Pos, sn, Ranges.union sr tr)
    | Pos, Neg -> (Neg, sn, Ranges.intersection sr tr)
    | Neg, Neg -> (Neg, sn, Ranges.difference tr sr)

  let normalise_terms terms =
    let tbl = Hashtbl.create (List.length terms) in
    List.iter
      (fun (pol, name, r) ->
        (* the number plays no part in the order the terms come out in *)
        let key = match name with Root -> None | Name (_, n) -> Some n in
        let replace pol r = Hashtbl.replace tbl key (pol, name, r) in
        match Hashtbl.find_opt tbl key with
        | None -> replace pol r
        | Some (pol', _, r') -> (
            match (pol, pol') with
            | Pos, Pos -> replace Pos (Ranges.intersection r r')
            | Neg, Neg -> replace Neg (Ranges.union r r')
            | Pos, Neg -> replace Pos (Ranges.difference r r')
            | Neg, Pos -> replace Pos (Ranges.difference r' r)))
      terms;
    let result = Hashtbl.fold (fun _ term acc -> term :: acc) tbl [] in
    (* a negative term over the empty range is a tautology: drop it *)
    let result =
      List.filter (function Neg, _, r -> not (Ranges.is_empty r) | _ -> true) result
    in
    match result with
    | _ :: _ :: _ -> List.filter (function Pos, Root, _ -> false | _ -> true) result
    | _ -> result
end
