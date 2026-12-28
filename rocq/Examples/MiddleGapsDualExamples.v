(* Examples of Core/MiddleGapsDual.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.ContractStrict Core.ContractDual Core.Multimap Core.Maps Core.Kernel Core.ContractDualImages Core.ContractDualRow Core.KernelDual.
Import ListNotations.
From CaTTExp Require Import Core.MiddleGapsDual.

(* the rows of both directions are found, with typed premises, and the pattern passes the strict test *)
Example rows_found : map (fun co => match term_rows K T (rule (via_name co)) ix with Some r => check_premises K T 20 (given r) | None => false end) [false; true] = [true; true].
Proof. vm_compute. reflexivity. Qed.
Example term_typed : checks K T 20 D (former (rule (via_name false)) ix (ids 9)) (eqv star (var 6) (var 7)) = true.
Proof. vm_compute. reflexivity. Qed.
(* Δ is not low, and the premise holds *)
Example not_low : low_ctx D = false.
Proof. vm_compute. reflexivity. Qed.
