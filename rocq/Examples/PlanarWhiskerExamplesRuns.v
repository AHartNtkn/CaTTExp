(* Examples of Core/PlanarWhiskerExamples.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.MultimapStructures Core.Kernel Core.PlanarTree Core.ContractInduction Core.Side.
From CaTTExp Require WhiskerSide.
Import ListNotations.
From CaTTExp Require Import Core.PlanarWhiskerExamples.
Local Abbreviation K := mhead.
Local Abbreviation T := mtable.

Example height_one : map all_ok [2; 3; 4] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
Example height_two : map all_ok2 [2; 3] = [true; true].
Proof. vm_compute. reflexivity. Qed.
Example reads_one : Forall read_one (cases 2 ++ cases 3 ++ cases 4).
Proof. apply Forall_forall. intros x i. vm_compute in i. repeat (destruct i as [<-|i]; [vm_compute; repeat split|]). destruct i. Qed.
Example reads_two : Forall read_two (cases 2 ++ cases 3).
Proof. apply Forall_forall. intros x i. vm_compute in i. repeat (destruct i as [<-|i]; [vm_compute; repeat split|]). destruct i. Qed.
