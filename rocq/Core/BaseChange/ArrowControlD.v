(* Uniqueness with control: the cell between two arrows with the same components can be chosen with a given image in X (ArrowControlU.v). *)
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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderLadder Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.MoveArrowA.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
From CaTTExp Require Import Core.CircleLoops Core.CellsByPoints Core.BaseChange.ThirdValue Core.BaseChange.ThirdValueAt Core.BaseChangeArrow Core.BaseChange.ThirdChoice Core.BaseChange.MoveArrowA Core.BaseChange.MoveArrow.
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC Core.BaseChange.ExactArrowA Core.BaseChange.ExactArrowB Core.BaseChange.EndsOnly Core.BaseChange.ExactArrowC Core.BaseChange.MoveArrowEnds.
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE Core.BaseChange.ExactArrowF Core.BaseChange.ExactArrowG Core.BaseChange.ExactArrowH Core.BaseChange.ExactArrowI Core.BaseChange.ExactArrowJ Core.BaseChange.LaterInduction.
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB Core.BaseChange.ArrowControlC.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Section Control.
Context (lam ds : Tm name) (hlam : ok_tm name T AL lam (arr (hom (v 5) jP) (v 6) (v 7))) (hds : ok_tm name T AL ds (lty (Dof lam ds))).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation DzL := (DzL lam ds). Local Notation A1 := (A1 lam ds). Local Notation S1 := (S1 lam ds). Local Notation claim := (claim lam ds).
Lemma at_z p : let s := list_sub (kl4 ++ [p]) in map (fun t => subst_tm t s) q0 = q0 /\ map (fun t => subst_tm t s) q1 = q0 /\ map (fun t => subst_tm t s) (Row 0 9) = Row 0 9 /\ subst_tm (v 11) s = ldn (v 8) /\ subst_tm (v 15) s = p /\ subst_tm (v 12) s = rfd.
Proof. intros s. unfold s. split; [vmr|split; [vmr|split; [vmr|split; [vmr|split; vmr]]]]. Qed.
Lemma at_z0 : let s := list_sub kl4 in map (fun t => subst_tm t s) q0 = q0 /\ map (fun t => subst_tm t s) q1 = q0 /\ map (fun t => subst_tm t s) (Row 0 9) = Row 0 9.
Proof. intros s. unfold s. split; [vmr|split; vmr]. Qed.
Lemma atB_at l d : map (fun t => subst_tm t (list_sub (Row 0 9 ++ [l; d]))) atB = Row 0 9 ++ [l; l; ldn (v 8); refl_ n_cell H_ l; d; d; rfd]. Proof. vmr. Qed.
Lemma firstn11 : firstn 11 DzL = Row 0 9 ++ [Lq q0; Lq q1]. Proof. reflexivity. Qed.
Lemma len_q : length q0 = 11 /\ length q1 = 11. Proof. split; vmr. Qed.
Lemma base_ : claim AS kl4.
Proof.
  destruct len_q as [n0 n1].
  assert (h : ok_tm name T AS (Lq q0) H_) by (refine (puts _ _ _ _ _ _ AL_ok q0_ok hlam _); vmr).
  assert (e : ok_tm name T AS (dq q0) (eqv Tb (ldn (Lq q0)) (ldn (v 8)))) by (refine (puts _ _ _ _ _ _ AL_ok q0_ok hds _); unfold ArrowControlC.Lq; generalize lam; clear; intros l; vmr).
  assert (tH : ok_ty name T AS H_) by exact (typed_type name T _ _ _ AS_ok h).
  assert (sb : ok_sub name T AS (list_sub (Row 0 9 ++ [Lq q0; dq q0])) (ctx_of DBl)).
  { apply (args_known _ _ [9; 10]); [clear; vmc|]. refine (ok_eq _ _ _ _ h _, (ok_eq _ _ _ _ e _, tt)); clear; vmr. }
  exists (refl_ n_cell H_ (Lq q0)), (sub_ SB (Row 0 9 ++ [Lq q0; dq q0])). split.
  - refine (ok_eq _ _ _ _ (InductionEvery.refl_ok n_cell T (Kernel.kernel_globular _ _) (Kernel.same_head_refl _ (fun a : Empty_set => match a with end)) AS H_ (Lq q0) AS_ok tH eq_refl h) _).
    unfold ArrowControlC.A1. rewrite ty_list by vmr. rewrite firstn11, map_app. cbn [map]. destruct at_z0 as [a0 [a1 a2]]. rewrite !(Lq_sub _ hlam) by assumption. rewrite a0, a1, a2. generalize (Lq q0). clear. intros l. vmr.
  - refine (puts _ _ _ _ _ _ DB_ok sb SB_ok _). rewrite ty_list by vmr. rewrite atB_at. unfold ArrowControlC.S1. rewrite ty_list by vmr. apply f_equal, f_equal. unfold ArrowControlC.DzL. rewrite map_app. cbn [map].
    destruct (at_z (refl_ n_cell H_ (Lq q0))) as [a0 [a1 [a2 [a3 [a4 a5]]]]]. rewrite !(Lq_sub _ hlam), !(dq_sub _ _ hds) by assumption. rewrite a0, a1, a2, a3, a4, a5. reflexivity.
Qed.
End Control.
