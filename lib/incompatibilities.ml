module Make (N : Types.NameType) (V : Types.VersionType) = struct
  include Types.Make (N) (V)

  (* The incompatibilities that mention one name, as a chain linked both ways
     so that any link can be dropped where it stands. *)
  type chain =
    | End
    | Link of {
        incomp : incompatibility;
        mutable older : chain;
        mutable newer : chain;
        home : mentions;
      }

  and mentions = { mutable newest : chain }

  (* by the name's number *)
  type t = { mutable by_name : mentions array }
  type handle = chain list

  let create () = { by_name = [||] }

  (* Unique names mentioned by an incompatibility's terms. *)
  let incomp_names incomp =
    List.fold_left
      (fun acc t ->
        let n = term_name t in
        if List.exists (same_name n) acc then acc else n :: acc)
      [] incomp.terms

  let link t incomp n =
    let i = number n in
    let held = Array.length t.by_name in
    if i >= held then
      t.by_name <-
        Array.init
          (max (i + 1) (2 * held))
          (fun k -> if k < held then t.by_name.(k) else { newest = End });
    let home = t.by_name.(i) in
    let link = Link { incomp; older = home.newest; newer = End; home } in
    (match home.newest with End -> () | Link l -> l.newer <- link);
    home.newest <- link;
    link

  let add t incomp =
    match incomp.terms with
    | [ (_, a, _) ] -> [ link t incomp a ]
    | [ (_, a, _); (_, b, _) ] when not (same_name a b) ->
        let second = link t incomp b in
        [ link t incomp a; second ]
    | _ -> List.map (link t incomp) (incomp_names incomp)

  let find_for_name n t =
    let i = number n in
    if i < Array.length t.by_name then t.by_name.(i).newest else End

  let remove handle =
    List.iter
      (function
        | End -> ()
        | Link { older; newer; home; _ } -> (
            (match older with End -> () | Link o -> o.newer <- newer);
            match newer with End -> home.newest <- older | Link n -> n.older <- older))
      handle
end
