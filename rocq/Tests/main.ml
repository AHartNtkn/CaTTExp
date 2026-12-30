(* The tests. The checker is in run.ml.

     main            the groups of tests, with the total time of each group. Exits with 1 if a verdict is wrong
     main slow       the slow groups
     main group G    the group G only
     main one G I    the test I of the group G, with the first difference of the types if it fails. "slow" may stand before "group" and "one" *)
open Kernel
open Run

let run_test side_fuel t =
  let run = run ~side_fuel in
  match t () with Inl j -> run j
  | Inr (g, t) -> run (J_ctx g); (match rule_tm [] g t with None -> raise (Bad (No_rule (J_tm (g, t, Star)))) | Some (_, a) -> run (J_tm (g, t, a)); run (J_ty (g, a)))
let names = ["identities, composites, whiskerings and cells at the free arrow"; "(arrow), and (con) along it"; "residuals"; "(eqv)"; "objects named by the rules, and (prod)";
  "signatures over objects"; "entries over the sort"; "cones of families"; "a small universe"; "morphisms over the sort"; "notions that no rule mentions"; "side conditions that hold"; "side conditions that fail";
  "valid substitutions and relative arguments"; "invalid substitutions"; "coherence after contraction"; "inverse rules with the wrong gap"; "first parts of morphism signatures"; "invalid first parts of morphism signatures";
  "result types of (img) and (fill)"; "the image object and applications of operation symbols";
  "accepted targets of family cells"; "refused targets of family cells"; "nested Core lift types and slice formation"; "refused nested Core slice formation"]
let slow_names = ["(img) and (fill)"; "more morphisms over the sort"; "morphisms with an arrow over the sort"; "morphisms of the small universe";
  "Core slice over ⋆⁺ at ◁"; "Core slice over ⋆⁻ at ▷";
  "Core slice with the total-object source at ⋆⁺ ◁"; "Core slice with the total-object source at ⋆⁻ ▷"]
let stopped = "stopped at the time limit"                 (* wrong in every group, also where a test must be refused *)
let exhausted = "signature side check ran out of fuel"
let signature_budget_regression () =
  let signature = Sg (First, List.init 64 (fun _ -> Carrier)) in
  let judgment = J_side (S_signature signature) in
  run ~side_fuel:66 judgment;
  let short = J_side (S_signature (Sg (First, [Carrier]))) in
  run ~side_fuel:65 short;
  (try run ~side_fuel:65 judgment; failwith "short signature check unexpectedly succeeded"
   with Exhausted -> ());
  run ~side_fuel:66 judgment;
  let malformed = J_side (S_signature (Sg (First, [Proj (Var 0)]))) in
  (try run ~side_fuel:66 malformed; failwith "malformed signature unexpectedly succeeded"
   with Bad (Side_fails _) -> ())

let verdict side_fuel limit t =
  tidy ();
  Share.reset (); Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> Share.stop := Some Slow)); ignore (Unix.alarm limit);
  let r = (try run_test side_fuel t; Ok () with
    Bad e -> Error (show e) | Exhausted -> Error exhausted | Slow -> Error stopped) in ignore (Unix.alarm 0); r
let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let (slow, args) = match args with "slow" :: r -> (true, r) | r -> (false, r) in
  let side_fuel = configured_side_fuel () in
  let limit = try int_of_string (Sys.getenv "LIMIT") with Not_found -> if slow then 1500 else 60 in
  let groups = List.combine (if slow then slow_names else names) ((if slow then slow_groups else groups) ()) in
  match args with
  | ["signature-budget"] -> signature_budget_regression ()
  | "one" :: g :: i :: r -> (match r with d :: _ -> pd := int_of_string d | [] -> ());
      print_endline (match verdict side_fuel limit (List.nth (snd (snd (List.nth groups (int_of_string g))) ()) (int_of_string i)) with Ok () -> "ok" | Error e -> e)
  | _ -> signature_budget_regression (); let wrong = ref 0 in let only = match args with ["group"; g] -> Some (int_of_string g) | _ -> None in
      List.iteri (fun k (name, (expected, tests)) -> if only = None || only = Some k then let t0 = Unix.gettimeofday () in let tests = tests () in let bad = ref 0 in
        List.iteri (fun i t -> let r = verdict side_fuel limit t in if (r = Ok ()) <> expected || r = Error stopped || r = Error exhausted then begin incr bad;
          Printf.printf "  %d, test %d: %s\n%!" k i (match r with Ok () -> "accepted, and it must be refused" | Error e -> String.sub e 0 (min 300 (String.length e))) end) tests;
        wrong := !wrong + !bad;
        Printf.printf "%2d %-66s %3d tests, %d wrong (%.1fs)\n%!" k name (List.length tests) !bad (Unix.gettimeofday () -. t0)) groups;
      if !wrong > 0 then exit 1
