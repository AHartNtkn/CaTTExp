let ic = open_in_bin Sys.argv.(1)
let ints s = List.map int_of_string (List.filter ((<>) "") (String.split_on_char ' ' s))
let u = Uint63.of_int
let lst s = List.map u (ints s)
let chunks () = let n = int_of_string (input_line ic) in
  List.init n (fun _ -> match Pstring.of_string (input_line ic) with Some s -> s | None -> failwith "string")
let () = match ints (input_line ic) with
  | [sz; qn; g; n; qg] ->
    let a = lst (input_line ic) in let qa = lst (input_line ic) in
    let i = chunks () in let j = chunks () in let f = chunks () in let q = chunks () in
    print_endline (if Dag.runCertQ (u sz) i j f (u qn) q (u g) (u n) a (u qg) qa then "accepted" else "REJECTED")
  | _ -> failwith "header"
