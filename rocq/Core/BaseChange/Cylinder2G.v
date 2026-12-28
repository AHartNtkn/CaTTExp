(* Maps out of the object D with two parallel arrows on W, and when two of them are equal. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.Desc Core.DescExamples Core.CocartesianForm.
From CaTTExp Require Import Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.Equations Core.InductionEvery Core.PointMorphisms Core.OverIdentity.
From CaTTExp Require Import Core.BaseChange.ProblemCells Core.BaseChange.SolveCoherences.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (Equations.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.PointIsLift Core.BaseChange.Cylinder Core.BaseChange.CylinderArrow Core.BaseChange.Ladders.
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.CylinderLadder Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.Cylinder2L.
Section A.
Variable a : nat. Hypothesis ha : a < 2.
Ltac two := destruct a as [|[|?]]; [| |exfalso; lia].
Lemma zg0a_ok : ok_tm name T MD (zg0a a) (lsa (zyf a) (zyn a)). Proof. two; apply ctm_sound; vmc. Qed.
Lemma zg1a_ok : ok_tm name T MD (zg1a a) (lsb (zyf a) (zyn a)). Proof. two; apply ctm_sound; vmc. Qed.
End A.
