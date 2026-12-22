From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Kernel.Library Naturality.Named Naturality.LidThree.
Import ListNotations.
(* Checks for LidThree.v, run by slow-checks.sh and not in _RocqProject *)
Lemma psi_nat_checked : check_entry table1 psi_nat_entry = true.
Proof. by_checker. Qed.
