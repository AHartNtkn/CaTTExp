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

let read input =
  let query =
    match numbers (input_line input) with
    | ctx :: term :: ty ->
        { query_ctx = reference ctx; query_term = reference term; query_ty = rty ty }
    | _ -> raise (Input_error "missing query")
  in
  let rec items acc =
    match input_line input with
    | line -> items (parse_item (numbers line) :: acc)
    | exception End_of_file -> List.rev acc
  in
  (items [], query)

let () =
  let checker, path =
    match Array.to_list Sys.argv with
    | [_; path] -> check_reference, path
    | [_; "--catt"; path] -> check_reference_catt, path
    | _ ->
        prerr_endline "usage: cattexp-reference [--catt] FILE";
        exit 2
  in
  try
    let items, query = In_channel.with_open_text path read in
    let accepted = checker items query in
    print_endline (if accepted then "accepted" else "rejected");
    exit (if accepted then 0 else 1)
  with
  | Input_error message | Sys_error message -> prerr_endline message; exit 2
  | End_of_file -> prerr_endline "certificate file is empty"; exit 2
