From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Kernel.Library Naturality.Named Naturality.LidThree.
Import ListNotations.
(* Checks for LidThree.v, run by slow-checks.sh and not in _RocqProject *)
Lemma triangle_checked : check_entry table2 triangle_entry = true.
Proof. by_checker. Qed.
Lemma psi3_checked : check_entry (triangle_entry :: table2) psi3_entry = true.
Proof. by_checker. Qed.
