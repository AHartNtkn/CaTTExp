(* Examples of Core/OverIdentity.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.DescExamples Core.Equations.
Import ListNotations.
From CaTTExp Require Import Core.OverIdentity.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation ar := (arrow_of n_cell).
Local Ltac computed := apply ck_sound; vm_cast_no_check (eq_refl true).
Local Notation cmp := (@cmp name).
Local Notation mp := (@mp name).
Local Notation path := (path n_cell).
Local Notation turn := (EquationCells.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).

Example ch_is : tm ch = chi n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6). Proof. vm_compute. reflexivity. Qed.
