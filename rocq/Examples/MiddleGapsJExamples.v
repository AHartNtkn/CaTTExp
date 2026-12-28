(* An example of Core/MiddleGapsJ.v, checked by computation (35 s); no theorem uses it. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.Kernel Core.InductionEvery Core.ContractInduction.
Import ListNotations.
From CaTTExp Require Import Core.MiddleGapsJ.

(* In high dimension: before 2026-12-28 the planar reading had a fixed fuel of 60
   (PlanarTree.v, [wsize_ty]), and refl was refused here from k = 59 on *)
Lemma refl_high : refl_tower 2 2 60 = true. Proof. vm_compute. reflexivity. Qed.
