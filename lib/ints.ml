let grown (a : int array) n fill =
  let b = Array.make n fill in
  (* one at a time, as a blit would take them for what the collector must
     follow *)
  for i = 0 to Array.length a - 1 do
    Array.unsafe_set b i (Array.unsafe_get a i)
  done;
  b
