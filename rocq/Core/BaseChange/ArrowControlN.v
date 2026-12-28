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
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB Core.BaseChange.ArrowControlC Core.BaseChange.ArrowControlD Core.BaseChange.ArrowControlE.
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG Core.BaseChange.ArrowControlH Core.BaseChange.ArrowControlI Core.BaseChange.ArrowControlJ Core.BaseChange.ArrowControlK Core.BaseChange.ArrowControlL Core.BaseChange.ArrowControlM.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM.
Section Control.
Context (lam us ds ws : Tm name) (hx : exact_ lam us ds ws).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation Ld := (Ld lam). Local Notation ed := (ed ds).
Local Notation claim := (claim lam ds).
Local Notation hl := (hl_ _ _ _ _ hx). Local Notation hd := (hd_ _ _ _ _ hx).
(* arrows of the chosen form *)
Definition L1 := Lq q0. Definition y1 := Row 0 8 ++ [L1].
Definition z0 := Row 0 8 ++ [L1; lup (v 8); uq us q0; ldn (v 8); dq q0; nth 10 q0 (v 0); wrq lam us ds ws q0].
Lemma z0_ok : ok_sub name T AS (list_sub z0) CG.
Proof.
  pose proof (CaTTExp.Core.BaseChange.ArrowData.comp_ok _ _ _ _ _ AL_ok CG_ok q0_ok (ptA_ok _ _ _ _ hx)) as h. rewrite compose_list in h.
  assert (e : map (fun t => subst_tm t (list_sub q0)) (ptA lam us ds ws) = z0); [|now rewrite e in h]. clear. unfold ptA, z0, L1, ArrowControlC.Lq, ArrowControlC.dq, uq, wrq. generalize (wr lam us ds ws). intros w. vmr.
Qed.
Lemma q0_is : Row 0 8 ++ [lup (v 8); ldn (v 8); nth 10 q0 (v 0)] = q0. Proof. vmr. Qed.
Lemma frT : ok_tm name T AS (v 5) star * ok_tm name T AS (v 3) star * ok_tm name T AS ad_ (hom (v 5) (v 3)) * ok_tm name T AS bd_ (hom (v 5) (v 3)). Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition frd := [v 5; v 3; ad_; bd_].
Lemma Tb_is : Tb = subst_ty H4 (list_sub frd). Proof. vmr. Qed.
(* closed contexts for the pieces: 9 an arrow, 10 its cell to 8 ▹ down *)
Lemma L1_ok : ok_tm name T AS L1 H_ * ok_tm name T AS (dq q0) (eqv Tb (ldn L1) (ldn (v 8))).
Proof. split; [refine (puts _ _ _ _ _ _ AL_ok q0_ok hl _); clear; vmr|refine (puts _ _ _ _ _ _ AL_ok q0_ok hd _); unfold L1, ArrowControlC.Lq; generalize lam; clear; intros l; vmr]. Qed.
Lemma y1_ok : ok_sub name T AS (list_sub y1) AS.
Proof. apply (args_known _ _ [8]); [clear; vmc|]. exact (ok_eq _ _ _ _ (fst L1_ok) ltac:(clear; vmr), tt). Qed.
Lemma at_point G y : ok_sub name T G (list_sub y) AS -> length y = 9 -> ok_tm name T G (Ld y) (subst_ty H_ (list_sub y)) * ok_tm name T G (ed y) (subst_ty (eqv Tb (ldn (v 9)) (ldn (v 8))) (list_sub (y ++ [Ld y]))).
Proof.
  intros h n. assert (e1 : subst_tm L1 (list_sub y) = Ld y) by (unfold L1; rewrite (Lq_sub _ hl) by reflexivity; reflexivity). assert (e2 : subst_tm (dq q0) (list_sub y) = ed y) by (rewrite (dq_sub _ _ hd) by reflexivity; reflexivity).
  rewrite <- e1, <- e2. split; [exact (puts _ _ _ _ _ _ AS_ok h (fst L1_ok) eq_refl)|]. refine (puts _ _ _ _ _ _ AS_ok h (snd L1_ok) _).
  generalize L1. clear - n. intros l. do 9 (destruct y as [|? y]; [discriminate n|]). destruct y; [|discriminate n]. vmr.
Qed.
End Control.
