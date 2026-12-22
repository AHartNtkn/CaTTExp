From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Kernel.Library Naturality.Named Naturality.LidThree.
Import ListNotations.
(* Checks for LidThree.v, run by slow-checks.sh and not in _RocqProject *)
Lemma table1_checked : check_library table1 = true.
Proof. unfold table1. do 4 (apply add_entry; [|by_checker]). exact table0_checked. Qed.
Lemma omega_nat_checked : check_entry (psi_nat_entry :: table1) omega_nat_entry = true.
Proof. by_checker. Qed.
