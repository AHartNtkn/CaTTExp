(* An arrow a → b into the base change P from its components α (in E), β (in X) and κ (over S), and its components computed. *)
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
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints.
From CaTTExp Require Import Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowInto Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.Ladders Core.BaseChange.LadderSteps Core.BaseChange.CylinderLadder.
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.Agreement Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves.
(* the equation, over OM, in the form that is moved *)
Lemma om_parts a b c : tok OM oK oR (a, b, c) -> tok AL AK (AR arr_ arr_u arr_d) (ch a, ch b, ch c).
Proof.
  intros [[da db] dc]. destruct (mv Lam Lup Ldn a b) as [p1 [p2 p3]].
  refine (ok_eq _ _ _ _ (ch_ok _ (Q1 35 Lam Lup Ldn) _) p1, ok_eq _ _ _ _ (ch_ok _ (Q2 35 Lam Lup Ldn) _) p2, ok_eq _ _ _ _ (ch_ok _ (Q3 35 Lam Lup Ldn a b) _) p3).
  - refine (ok_eq _ _ _ _ da _). vmr.
  - refine (ok_eq _ _ _ _ db _). vmr.
  - refine (ok_eq _ _ _ _ dc _). vmr.
Qed.
Lemma as_parts (q : trip) : tok OM oK oR q -> tok AL AK (AR arr_ arr_u arr_d) (q3t ch q).
Proof. destruct q as [[a b] c]. exact (om_parts a b c). Qed.
Theorem arr_agree_ok : tok AL AK (AR arr_ arr_u arr_d) arr_agree.
Proof. exact (as_parts omega_ omega__ok). Qed.
