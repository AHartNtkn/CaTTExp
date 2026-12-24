From Corelib Require Import Extraction.
From Stdlib Require Import extraction.ExtrOcamlBasic.
From CaTTExp Require Core.UniverseClosureChecking.

(* Keep the Core modules separate in the generated OCaml library. *)
Extraction Language OCaml.
Set Extraction Output Directory ".".
Separate Extraction UniverseClosureChecking.check_universe_program
  UniverseClosureChecking.check_shared_universe_program.
