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
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.CylinderLadder Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.Cylinder2L Core.BaseChange.Cylinder2G Core.BaseChange.Cylinder2B0 Core.BaseChange.Cylinder2B1.
Lemma zgIa_ok a : a < 2 -> ok_tm name T MD (zgIa a) (tyD a (zg0a a) (zg1a a)).
Proof. intros h. destruct a as [|[|?]]; [| |exfalso; lia]; [refine (ok_as _ _ _ _ cyd_in_0 _)|refine (ok_as _ _ _ _ cyd_in_1 _)]; vmc. Qed.
Lemma zyq1_ok a : a < 2 -> tok MD (zyf a) (zyn a) (zyq1 a).
Proof.
  intros h. refine (zg0a_ok a h, zg1a_ok a h, _). refine (put _ _ _ _ _ _ Dn1_ok (anD_ok a h _ _ _ (zg0a_ok a h) (zg1a_ok a h) (zgIa_ok a h)) n1_ok _).
  destruct a as [|[|?]]; [| |exfalso; lia]; vmc.
Qed.
Definition cyd_ladder a := cyd_ladder' a (zye3 a) (zye4 a) (zye2 a) (zyq1 a).
Theorem cyd_ladder_ok a : a < 2 -> tok MD (zyf a) (zyR4 a) (cyd_ladder a).
Proof. intros h. exact (cyd_ladder'_ok a h _ _ _ _ (zye3_ok a h) (zye4_ok a h) (zye2_ok a h) (zyq1_ok a h)). Qed.
