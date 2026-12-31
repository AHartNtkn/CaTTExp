(* Compare the shared corpus with the extracted verified checker. *)
open Kernel
open Diagnostics

let names = ["identities, composites, whiskerings and cells at the free arrow"; "(arrow), and (con) along it"; "residuals"; "(eqv)"; "objects named by the rules, and (prod)";
  "signatures over objects"; "entries over the sort"; "cones of families"; "a small universe"; "morphisms over the sort"; "notions that no rule mentions"; "side conditions that hold"; "side conditions that fail";
  "valid substitutions and relative arguments"; "invalid substitutions"; "coherence after contraction"; "inverse rules with the wrong gap"; "first parts of morphism signatures"; "invalid first parts of morphism signatures";
  "result types of (img) and (fill)"; "the image object and applications of operation symbols";
  "accepted targets of family cells"; "refused targets of family cells"; "nested Core lift types and slice formation"; "refused nested Core slice formation";
  "noninvertible family over-value at an arrow"; "noninvertible family over-value at an equality";
  "pointed-Core signature"; "refused pointed-Core contraction motives";
  "circle loop and constant over-value"; "refused circle over-value"]
let slow_names = ["(img) and (fill)"; "more morphisms over the sort"; "morphisms with an arrow over the sort"; "morphisms of the small universe";
  "Core slice over ⋆⁺ at ◁"; "Core slice over ⋆⁻ at ▷";
  "Core slice with the total-object source at ⋆⁺ ◁"; "Core slice with the total-object source at ⋆⁻ ▷";
  "fibrewise pointed-Core contractions"; "refused pointed-Core contractions"]

let describe = function
  | Test_verdict verdict -> show verdict
  | Refusal_verdict (expected, verdict) ->
      Printf.sprintf "got %s\n   expected %s" (show verdict) (show expected)
  | Inferred_checks (Fine, Fine) -> "ok"
  | Inferred_checks (Fine, failure) -> show failure
  | Inferred_checks (failure, _) -> show failure
  | Invalid_inference -> "inference returned an invalid result"

let verdict limit expected test =
  try
    let passed, observation = with_time_limit limit (fun () -> verified_test expected test) in
    (passed, fun () -> describe observation)
  with
  | Timeout -> (false, fun () -> "stopped at the time limit")
  | Stack_overflow -> (false, fun () -> "checker exhausted the stack")
  | Out_of_memory -> (false, fun () -> "checker exhausted memory")

let select what items index =
  match List.nth_opt items (nonnegative what index) with
  | Some item -> item
  | None -> invalid_arg ("no such " ^ what ^ " " ^ index)

let run_group limit index name (expected, tests) =
  let started = Unix.gettimeofday () in
  let tests = tests () in
  let wrong = ref 0 in
  List.iteri (fun index_in_group test ->
    let passed, message = verdict limit expected test in
    if not passed then begin
      incr wrong;
      let message = message () in
      let message = if message = "ok" then "accepted, and it must be refused" else message in
      Printf.printf "  %d, test %d: %s\n%!" index index_in_group
        (String.sub message 0 (min 300 (String.length message)))
    end) tests;
  Printf.printf "%2d %-66s %3d tests, %d wrong (%.1fs)\n%!"
    index name (List.length tests) !wrong (Unix.gettimeofday () -. started);
  !wrong = 0

let suite slow =
  if slow then List.combine slow_names (slow_groups ()) else List.combine names (groups ())

let limit slow = setting "LIMIT" (if slow then 1500 else 60)

let run_suite slow =
  List.mapi (fun index (name, group) -> run_group (limit slow) index name group) (suite slow)
  |> List.for_all Fun.id

let main args =
  let slow, args = match args with "slow" :: rest -> true, rest | _ -> false, args in
  match args with
  | [] -> run_suite slow
  | ["group"; index] ->
      let name, group = select "group" (suite slow) index in
      run_group (limit slow) (int_of_string index) name group
  | ["one"; group; index] | ["one"; group; index; _] ->
      (match args with ["one"; _; _; depth] -> pd := nonnegative "depth" depth | _ -> ());
      let _, (expected, tests) = select "group" (suite slow) group in
      let passed, message = verdict (limit slow) expected (select "test" (tests ()) index) in
      print_endline (message ());
      passed
  | _ -> invalid_arg "usage: Tests/run.sh [slow] [group G | one G I [DEPTH]]"

let () =
  try if not (main (List.tl (Array.to_list Sys.argv))) then exit 1
  with Invalid_argument reason -> prerr_endline reason; exit 2
