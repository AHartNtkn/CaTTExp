(* Compare the shared corpus with the extracted verified checker. *)
open Kernel
open Diagnostics

let tensor_fixture_name = "exact El_x tensor over the terminal family"

let names = ["identities, composites, whiskerings and cells at the free arrow"; "(arrow), and (con) along it"; "residuals"; "(eqv)"; "objects named by the rules, and (prod)";
  "signatures over objects"; "entries over the sort"; "cones of families"; "a small universe"; "morphisms over the sort"; "notions that no rule mentions"; "side conditions that hold"; "side conditions that fail";
  "valid substitutions and relative arguments"; "invalid substitutions"; "coherence after contraction"; "inverse rules with the wrong gap"; "first parts of morphism signatures"; "invalid first parts of morphism signatures";
  "result types of (img) and (fill)"; "the image object and applications of operation symbols";
  "accepted targets of family cells"; "refused targets of family cells"; "nested Core lift types and slice formation"; "refused nested Core slice formation";
  "noninvertible family over-value at an arrow"; "noninvertible family over-value at an equality";
  "pointed-Core signature"; "refused pointed-Core contraction motives";
  "circle loop and constant over-value"; "refused circle over-value";
  "terminal comma lifts and contractions over the sort";
  "two globes and the endpoint arrows"; "refused directed two-cell over the sort"; tensor_fixture_name]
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
    Ok (passed, fun () -> describe observation)
  with
  | Timeout -> Error "stopped at the time limit"
  | Stack_overflow -> Error "checker exhausted the stack"
  | Out_of_memory -> Error "checker exhausted memory"

let select what items index =
  match List.nth_opt items (nonnegative what index) with
  | Some item -> item
  | None -> invalid_arg ("no such " ^ what ^ " " ^ index)

let group_limit default name =
  if name = tensor_fixture_name then setting "LIMIT" 120 else default

let run_group output limit index name (expected, tests) =
  let limit = group_limit limit name in
  let started = Unix.gettimeofday () in
  let cases = tests () in
  let test_count = List.length cases in
  let report_failure index_in_group message =
    let message = if message = "ok" then "accepted, and it must be refused" else message in
    Printf.fprintf output "  %d, test %d: %s\n%!" index index_in_group
      (String.sub message 0 (min 300 (String.length message)))
  in
  let rec run_cases index_in_group wrong = function
    | [] -> wrong
    | test :: remaining ->
        let next = index_in_group + 1 in
        match verdict limit expected test with
        | Ok (true, _) -> run_cases next wrong remaining
        | Ok (false, message) ->
            report_failure index_in_group (message ());
            run_cases next (wrong + 1) remaining
        | Error message ->
            report_failure index_in_group message;
            (* A delayed checker result can retain the interruption. Rebuild
               the remaining fixtures so each case gets its own limit. *)
            let remaining =
              if remaining = [] then []
              else List.filteri (fun i _ -> i >= next) (tests ())
            in
            run_cases next (wrong + 1) remaining
  in
  let wrong = run_cases 0 0 cases in
  Printf.fprintf output "%2d %-66s %3d tests, %d wrong (%.1fs)\n%!"
    index name test_count wrong (Unix.gettimeofday () -. started);
  wrong = 0

let suite slow =
  if slow then List.combine slow_names (slow_groups ()) else List.combine names (extracted_fast_groups ())

let limit slow = setting "LIMIT" (if slow then 1500 else 60)

type worker = { pid : int; index : int; pipe : Unix.file_descr; report : Buffer.t }

exception Interrupted of int

let interrupt_signals = [Sys.sigint; Sys.sigterm; Sys.sighup; Sys.sigquit; Sys.sigpipe]

let with_interrupts_blocked f =
  let mask = Unix.sigprocmask Unix.SIG_BLOCK interrupt_signals in
  Fun.protect ~finally:(fun () -> ignore (Unix.sigprocmask Unix.SIG_SETMASK mask))
    (fun () -> f mask)

let rec retry_interrupted f =
  try f () with Unix.Unix_error (Unix.EINTR, _, _) -> retry_interrupted f

let wait pid = snd (retry_interrupted (fun () -> Unix.waitpid [] pid))

let restore_signals = List.iter (fun (signal, handler) -> Sys.set_signal signal handler)

(* Each group gets a fresh process for its alarm and checker heap. *)
let start_worker workers handlers limit index (name, group) =
  with_interrupts_blocked (fun mask ->
    let report = Buffer.create 256 in
    let input, output = Unix.pipe () in
    let pid =
      try Unix.fork () with exn -> Unix.close input; Unix.close output; raise exn
    in
    if pid = 0 then begin
      let status =
        try
          Unix.close input;
          List.iter (fun worker -> Unix.close worker.pipe) !workers;
          restore_signals handlers;
          ignore (Unix.sigprocmask Unix.SIG_SETMASK mask);
          let output = Unix.out_channel_of_descr output in
          if run_group output limit index name group then 0 else 1
        with
        | Invalid_argument reason -> prerr_endline reason; 2
        | exn -> Printexc.default_uncaught_exception_handler exn (Printexc.get_raw_backtrace ()); 2
      in
      Unix._exit status
    end;
    workers := {pid; index; pipe = input; report} :: !workers;
    Unix.close output)

let finish_worker workers worker =
  (* The writer is closed when its process exits. Keep the PID registered
     until wait has reaped it, with interrupts blocked across both steps. *)
  let status = with_interrupts_blocked (fun _ ->
    let status = wait worker.pid in
    workers := List.filter (fun other -> other.pid <> worker.pid) !workers;
    Unix.close worker.pipe;
    status)
  in
  match status with
  | Unix.WEXITED 0 -> true
  | Unix.WEXITED 1 -> false
  | Unix.WEXITED status ->
      failwith (Printf.sprintf "test group %d worker exited with status %d" worker.index status)
  | Unix.WSIGNALED _ | Unix.WSTOPPED _ ->
      failwith (Printf.sprintf "test group %d worker was interrupted" worker.index)

let stop_workers workers =
  List.iter (fun worker ->
    try Unix.kill worker.pid Sys.sigkill
    with Unix.Unix_error (Unix.ESRCH, _, _) -> ()) workers;
  List.iter (fun worker -> Unix.close worker.pipe; ignore (wait worker.pid)) workers

let run_parallel limit groups =
  let indexed = List.mapi (fun index group -> index, group) groups in
  (* Give the full tensor its own worker early. Reports still follow corpus order. *)
  let longer, ordinary =
    List.partition (fun (_, (name, _)) -> name = tensor_fixture_name) indexed
  in
  let groups = Array.of_list (longer @ ordinary) in
  let count = Array.length groups in
  let workers = ref [] in
  let handlers = ref [] in
  let reports = Array.make count None in
  let next_group = ref 0 in
  let bytes = Bytes.create 4096 in
  (* Drain all ready workers and publish only complete reports in order. *)
  let rec publish index passed =
    if index = count then index, passed else
    match reports.(index) with
    | None -> index, passed
    | Some (report, group_passed) ->
        print_string report;
        flush stdout;
        reports.(index) <- None;
        publish (index + 1) (passed && group_passed)
  in
  let rec run index passed =
    while !next_group < count && List.length !workers < 4 do
      let index, group = groups.(!next_group) in
      start_worker workers !handlers limit index group;
      incr next_group
    done;
    if !workers = [] then passed else begin
      let pipes = List.map (fun worker -> worker.pipe) !workers in
      let ready, _, _ = retry_interrupted (fun () -> Unix.select pipes [] [] (-1.)) in
      List.iter (fun worker ->
        if List.mem worker.pipe ready then
          match retry_interrupted (fun () -> Unix.read worker.pipe bytes 0 (Bytes.length bytes)) with
          | 0 ->
              let passed = finish_worker workers worker in
              reports.(worker.index) <- Some (Buffer.contents worker.report, passed)
          | length -> Buffer.add_subbytes worker.report bytes 0 length) !workers;
      let index, passed = publish index passed in
      run index passed
    end
  in
  let cleanup () =
    with_interrupts_blocked (fun _ -> stop_workers !workers; restore_signals !handlers)
  in
  try
    Fun.protect ~finally:cleanup (fun () ->
      with_interrupts_blocked (fun _ ->
        List.iter (fun signal ->
          let handler = Sys.signal signal (Sys.Signal_handle (fun signal -> raise (Interrupted signal))) in
          if handler = Sys.Signal_ignore then Sys.set_signal signal handler;
          handlers := (signal, handler) :: !handlers) interrupt_signals);
      run 0 true)
  with Interrupted signal -> Unix.kill (Unix.getpid ()) signal; exit 2

let run_suite slow =
  let limit = limit slow in
  let groups = suite slow in
  if slow then
    List.mapi (fun index (name, group) -> run_group stdout limit index name group) groups
    |> List.for_all Fun.id
  else run_parallel limit groups

let main args =
  let slow, args = match args with "slow" :: rest -> true, rest | _ -> false, args in
  match args with
  | [] -> run_suite slow
  | ["group"; index] ->
      let name, group = select "group" (suite slow) index in
      run_group stdout (limit slow) (int_of_string index) name group
  | ["one"; group; index] | ["one"; group; index; _] ->
      (match args with ["one"; _; _; depth] -> pd := nonnegative "depth" depth | _ -> ());
      let name, (expected, tests) = select "group" (suite slow) group in
      (match verdict (group_limit (limit slow) name) expected (select "test" (tests ()) index) with
       | Ok (passed, message) -> print_endline (message ()); passed
       | Error message -> print_endline message; false)
  | _ -> invalid_arg "usage: Tests/run.sh [slow] [group G | one G I [DEPTH]]"

let () =
  try if not (main (List.tl (Array.to_list Sys.argv))) then exit 1
  with Invalid_argument reason -> prerr_endline reason; exit 2
