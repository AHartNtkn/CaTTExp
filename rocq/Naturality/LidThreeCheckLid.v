From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Kernel.Library Naturality.Named Naturality.LidThree.
Import ListNotations.
(* Checks for LidThree.v, run by slow-checks.sh and not in _RocqProject *)
Lemma lid3_checked : check_entry (psi3_entry :: triangle_entry :: table2) lid3_entry = true.
Proof. by_checker. Qed.
Lemma lid3_plain_checked : check_entry (lid3_entry :: psi3_entry :: triangle_entry :: table2) lid3_plain_entry = true.
Proof. by_checker. Qed.
