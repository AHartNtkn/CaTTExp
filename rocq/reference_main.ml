open Reference_checker

exception Input_error of string

(* IDs are zero based in the stream. Intern their positive representations
   and share their binary prefixes. Sparse IDs still take the ordinary path. *)
let reference =
  let cache = ref (Array.make 1024 XH) in
  let rec intern n =
    if n = 1 then XH
    else
      let table = !cache in
      let length = Array.length table in
      if n < length then
        match table.(n) with
        | XH ->
            let id = construct n in
            table.(n) <- id;
            id
        | id -> id
      else if n < 2 * length && length < (1 lsl 24) then
        let extended = Array.make (2 * length) XH in
        Array.blit table 0 extended 0 length;
        cache := extended;
        intern n
      else construct n
  and construct n =
    let prefix = intern (n lsr 1) in
    if n land 1 = 0 then XO prefix else XI prefix
  in
  fun n ->
    if n = max_int then raise (Input_error "reference exceeds supported file range");
    intern (n + 1)

let natural n =
  let rec loop remaining acc =
    if remaining = 0 then acc else loop (remaining - 1) (S acc)
  in
  loop n O

let numbers line =
  let size = String.length line in
  let max_prefix = max_int / 10 and max_digit = max_int mod 10 in
  let rec scan i acc =
    if i = size then List.rev acc
    else if line.[i] = ' ' then scan (i + 1) acc
    else scan_number i 0 acc
  and scan_number i value acc =
    if i = size || line.[i] = ' ' then scan i (value :: acc)
    else
      let digit = Char.code line.[i] - Char.code '0' in
      if digit < 0 || digit > 9 then
        raise (Input_error "invalid natural number in certificate");
      if value > max_prefix || (value = max_prefix && digit > max_digit) then
        raise (Input_error "natural number outside file range");
      scan_number (i + 1) (10 * value + digit) acc
  in
  scan 0 []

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

let read_query input =
  match numbers (input_line input) with
  | ctx :: term :: ty ->
      { query_ctx = reference ctx; query_term = reference term; query_ty = rty ty }
  | _ -> raise (Input_error "missing query")

let read input =
  let query = read_query input in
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

let flag = function
  | 0 -> false
  | 1 -> true
  | _ -> raise (Input_error "mark verdict must contain Boolean flags")

let verdict i p = { jinv = flag i; jps = flag p }

let annotation level kind grade =
  let atom =
    match kind, grade with
    | 0, 0 -> Inv
    | 1, 0 -> Ps_mark
    | 2, n -> Grpd (natural n)
    | _ -> raise (Input_error "invalid mark annotation")
  in
  (natural level, atom)

let read_annotations input =
  let rec loop n acc =
    if n = 0 then List.rev acc
    else
      match numbers (input_line input) with
      | [i; kind; grade] -> loop (n - 1) (annotation i kind grade :: acc)
      | _ -> raise (Input_error "invalid mark annotation")
  in
  match numbers (input_line input) with
  | [count] -> loop count []
  | _ -> raise (Input_error "missing mark annotation count")

let read_marks input =
  let expected =
    match numbers (input_line input) with
    | [i; p] -> verdict i p
    | _ -> raise (Input_error "invalid root mark verdict")
  in
  let marks = read_annotations input in
  let rec claims acc =
    match input_line input with
    | line ->
        (match numbers line with
         | [id; i; p] -> claims ((reference id, verdict i p) :: acc)
         | _ -> raise (Input_error "invalid mark claim"))
    | exception End_of_file -> List.rev acc
  in
  (marks, claims [], expected)

let parse_kernel_name kind value =
  let primitive name = Primitive { des_operation = name; des_dimension = natural value } in
  match kind with
  | 0 -> primitive Left_inverse
  | 1 -> primitive Right_inverse
  | 2 -> primitive Left_cancel
  | 3 -> primitive Right_cancel
  | 4 -> Opaque (reference value)
  | _ -> raise (Input_error "invalid operation name")

let parse_kernel_row = function
  | 5 :: kind :: value :: arguments ->
      Former_row (parse_kernel_name kind value, List.map reference arguments)
  | 6 :: key :: head :: body :: inv :: ps :: params ->
      let rec read_params = function
        | [] -> []
        | i :: kind :: grade :: rest -> annotation i kind grade :: read_params rest
        | _ -> raise (Input_error "invalid definition parameter annotations")
      in
      Definition_row (reference key, reference head, reference body, read_params params, verdict inv ps)
  | words -> Ordinary_row (parse_item words)

let read_kernel input =
  let query = read_query input in
  let expected =
    match numbers (input_line input) with
    | [] -> None
    | [i; p] -> Some (verdict i p)
    | _ -> raise (Input_error "invalid kernel root mark verdict")
  in
  let marks = read_annotations input in
  let rec read_rows acc =
    match input_line input with
    | line -> read_rows (parse_kernel_row (numbers line) :: acc)
    | exception End_of_file -> List.rev acc
  in
  let rows = read_rows [] in
  check_kernel_table rows query marks expected

(* The same certificate with a schedule after the rows (Kernel/Shared.v) *)
let parse_shared_action = function
  | [0; b; n; c] -> Kcheck_context (flag b, natural n, reference c)
  | [1; h] -> Kcheck_head (reference h)
  | [2; kind; value] -> Kcheck_premises (parse_kernel_name kind value)
  | 3 :: b :: n :: c :: t :: ty -> Kcheck_claim (flag b, natural n, reference c, reference t, rty ty)
  | _ -> raise (Input_error "invalid shared schedule action")

let read_shared input =
  let query = read_query input in
  let expected =
    match numbers (input_line input) with
    | [] -> None
    | [i; p] -> Some (verdict i p)
    | _ -> raise (Input_error "invalid kernel root mark verdict")
  in
  let marks = read_annotations input in
  let rec read_actions acc =
    match input_line input with
    | line -> read_actions (parse_shared_action (numbers line) :: acc)
    | exception End_of_file -> List.rev acc
  in
  let rec read_rows acc =
    match input_line input with
    | "schedule" -> (List.rev acc, read_actions [])
    | line -> read_rows (parse_kernel_row (numbers line) :: acc)
    | exception End_of_file -> raise (Input_error "missing schedule")
  in
  let rows, actions = read_rows [] in
  (if Sys.getenv_opt "SHARED_TRACE" <> None then
     let rec int_of = function O -> 0 | S n -> 1 + int_of n in
     match shared_progress rows actions marks with
     | Some n -> Printf.eprintf "accepted %d of %d actions\n" (int_of n) (List.length actions)
     | None -> prerr_endline "rows not read");
  check_shared rows actions query marks expected

let report accepted =
  print_endline (if accepted then "accepted" else "rejected");
  exit (if accepted then 0 else 1)

let run_regular args =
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
        prerr_endline "usage: cattexp-reference [--catt | --symbolic | --operations | --shared] [--marks MARKS] FILE";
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
    report accepted
  with
  | Input_error message | Sys_error message -> prerr_endline message; exit 2
  | End_of_file -> prerr_endline "certificate file is empty"; exit 2

let () =
  match List.tl (Array.to_list Sys.argv) with
  | ["--operations"; path] ->
      (try report (In_channel.with_open_text path read_kernel) with
       | Input_error message | Sys_error message -> prerr_endline message; exit 2
       | End_of_file -> prerr_endline "incomplete operation certificate header"; exit 2)
  | ["--shared"; path] ->
      (try report (In_channel.with_open_text path read_shared) with
       | Input_error message | Sys_error message -> prerr_endline message; exit 2
       | End_of_file -> prerr_endline "incomplete shared certificate header"; exit 2)
  | args -> run_regular args
