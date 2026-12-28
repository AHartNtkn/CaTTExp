(* Examples of Core/RuleDecidable.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractPoint Core.ContractSteps Core.ContractTable Core.CheckerComplete.
Import ListNotations.
From CaTTExp Require Import Core.RuleDecidable.
Ltac inside := first [exact (le_n _) | eapply Nat.le_trans; [|apply Nat.le_max_l]; inside | eapply Nat.le_trans; [|apply Nat.le_max_r]; inside].
Local Notation T := (kernel_table eq_name eq_sound).

Example runs : let H := arr star (var 0) (var 1) in let d := typed_dec no_names no_names_sound map_ctx_ (refl_ rule H (var 2)) in
  (d (eqv H (var 2) (var 2)), d (arr H (var 2) (var 2))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
