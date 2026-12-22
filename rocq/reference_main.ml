open Reference_checker

exception Input_error of string

(* IDs are zero based in the stream and positive in the extracted checker. *)
let rec positive_of_int n =
  if n = 1 then XH
  else if n land 1 = 0 then XO (positive_of_int (n lsr 1))
  else XI (positive_of_int (n lsr 1))

let reference n =
  if n = max_int then raise (Input_error "reference exceeds supported file range");
  positive_of_int (n + 1)

let natural n =
  let rec loop remaining acc =
    if remaining = 0 then acc else loop (remaining - 1) (S acc)
  in
  loop n O

let words line =
  line |> String.split_on_char ' ' |> List.filter (fun word -> word <> "")

let numbers line =
  let convert word =
    if word = "" || not (String.for_all (function '0' .. '9' -> true | _ -> false) word)
    then raise (Input_error ("invalid natural number: " ^ word));
    match int_of_string_opt word with
    | Some n when n >= 0 -> n
    | _ -> raise (Input_error ("natural number outside file range: " ^ word))
  in
  List.map convert (words line)

let rty levels =
  let rec loop ty = function
    | [] -> ty
    | source :: target :: rest -> loop (Rarr (ty, reference source, reference target)) rest
    | _ -> raise (Input_error "incomplete source/target pair")
  in
  loop Rstar levels

let parse_item = function
  | [0; i] -> Item_var (natural i)
  | 1 :: h :: args -> Item_coh (reference h, List.map reference args)
  | [2] -> Item_empty
  | 3 :: c :: ty -> Item_extend (reference c, rty ty)
  | 4 :: c :: ty -> Item_head (reference c, rty ty)
  | _ -> raise (Input_error "invalid item")

let parse_action = function
  | [0; c] -> Check_context (reference c)
  | [1; h] -> Check_coherence_head (reference h)
  | 2 :: c :: t :: ty -> Check_term_claim (reference c, reference t, rty ty)
  | _ -> raise (Input_error "invalid verification action")

let read input =
  let query =
    match numbers (input_line input) with
    | ctx :: term :: ty ->
        { query_ctx = reference ctx; query_term = reference term; query_ty = rty ty }
    | _ -> raise (Input_error "missing query")
  in
  let rec alignment acc =
    match input_line input with
    | line ->
        (match numbers line with
         | [q; r] -> alignment ((reference q, reference r) :: acc)
         | _ -> raise (Input_error "invalid table alignment"))
    | exception End_of_file -> List.rev acc
  in
  let rec target_items acc =
    match input_line input with
    | "alignment" -> (List.rev acc, alignment [])
    | line -> target_items (parse_item (numbers line) :: acc)
    | exception End_of_file -> raise (Input_error "missing query alignment")
  in
  let target () =
    match numbers (input_line input) with
    | ctx :: ty ->
        let entries, pairs = target_items [] in
        { external_items = entries; external_ctx = reference ctx;
          external_ty = rty ty; external_alignment = pairs }
    | [] -> raise (Input_error "missing independent query")
  in
  let rec actions acc =
    match input_line input with
    | "query" -> (List.rev acc, Some (target ()))
    | line -> actions (parse_action (numbers line) :: acc)
    | exception End_of_file -> (List.rev acc, None)
  in
  let rec items acc =
    match input_line input with
    | "actions" -> (List.rev acc, Some (actions []))
    | line -> items (parse_item (numbers line) :: acc)
    | exception End_of_file -> (List.rev acc, None)
  in
  let entries, schedule = items [] in
  (entries, schedule, query)

let read_marks input =
  let flag = function
    | 0 -> false
    | 1 -> true
    | _ -> raise (Input_error "mark verdict must contain Boolean flags")
  in
  let verdict i p = { jinv = flag i; jps = flag p } in
  let expected =
    match numbers (input_line input) with
    | [i; p] -> verdict i p
    | _ -> raise (Input_error "invalid root mark verdict")
  in
  let rec annotations n acc =
    if n = 0 then List.rev acc
    else
      let level, atom =
        match numbers (input_line input) with
        | [i; 0; 0] -> i, Inv
        | [i; 1; 0] -> i, Ps_mark
        | [i; 2; k] -> i, Grpd (natural k)
        | [i; 3; k] -> i, Trunc (natural k)
        | _ -> raise (Input_error "invalid mark annotation")
      in
      annotations (n - 1) ((natural level, atom) :: acc)
  in
  let marks =
    match numbers (input_line input) with
    | [count] -> annotations count []
    | _ -> raise (Input_error "missing mark annotation count")
  in
  let rec claims acc =
    match input_line input with
    | line ->
        (match numbers line with
         | [id; i; p] -> claims ((reference id, verdict i p) :: acc)
         | _ -> raise (Input_error "invalid mark claim"))
    | exception End_of_file -> List.rev acc
  in
  (marks, claims [], expected)

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let args, reference_checker, scheduled_checker, query_checker =
    match args with
    | "--catt" :: rest -> rest, check_reference_catt, check_claims_catt, check_against_catt
    | "--symbolic" :: rest ->
        rest, check_reference_symbolic, check_claims_symbolic, check_against_symbolic
    | _ -> args, check_reference, check_claims_gray, check_against_gray
  in
  let path, marks_path =
    match args with
    | [path] -> path, None
    | ["--marks"; marks; path] -> path, Some marks
    | _ ->
        prerr_endline "usage: cattexp-reference [--catt | --symbolic] [--marks MARKS] FILE";
        exit 2
  in
  try
    let items, schedule, query = In_channel.with_open_text path read in
    let accepted =
      match schedule with
      | None -> reference_checker items query
      | Some (actions, None) -> scheduled_checker items actions query
      | Some (actions, Some expected) -> query_checker items actions query expected
    in
    let accepted =
      accepted &&
      match marks_path with
      | None -> true
      | Some marks_file ->
          let ms, claims, expected = In_channel.with_open_text marks_file read_marks in
          check_marks items query ms claims expected
    in
    print_endline (if accepted then "accepted" else "rejected");
    exit (if accepted then 0 else 1)
  with
  | Input_error message | Sys_error message -> prerr_endline message; exit 2
  | End_of_file -> prerr_endline "certificate file is empty"; exit 2
