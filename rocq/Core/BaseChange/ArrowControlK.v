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
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG Core.BaseChange.ArrowControlH.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* The arrow of the theorem as an arrow with its components *)
Section Control.
Context (lam us ds ws : Tm name) (hx : exact_ lam us ds ws).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation DzL := (DzL lam ds). Local Notation A1 := (A1 lam ds). Local Notation S1 := (S1 lam ds). Local Notation claim := (claim lam ds).
Lemma hl_ : ok_tm name T AL lam (arr (hom (v 5) jP) (v 6) (v 7)). Proof. exact (fst (fst (fst hx))). Qed.
Lemma hd_ : ok_tm name T AL ds (lty (Dof lam ds)). Proof. exact (snd (fst hx)). Qed.
Definition uq q := subst_tm us (list_sub q).
Definition wa_ := [v 5; v 1; rhs (ls AK); rhs (lt_ AK); cdt (lW AK) (lS AK) (lr AK) (ls AK) (lt_ AK); lr' AK; v 10; ltr AK (Rga lam us ds) (A0f (v 6)) (A0f (v 7)); ws].
Definition wr := under Dsy (eqv (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 5)) (v 7) (v 6) wa_.
Definition wrq q := subst_tm wr (list_sub q).
Definition ptA := Row 0 8 ++ [lam; v 8; us; v 9; ds; v 10; wr].
Lemma Dsy_ok : ok_ctx name T (ctx_of Dsy) * ok_tm name T (ctx_of Dsy) (under Dsy (eqv (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 5)) (v 7) (v 6) (Row 0 9)) (eqv (eqv (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 5)) (v 7) (v 6)).
Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma rga_ok : ok_tm name T CA (ltr AK (Rga (v 11) (v 12) (v 13)) (A0f (v 6)) (A0f (v 7))) (lty AK). Proof. apply ctm_sound. vmc. Qed.
Definition C3l := firstn 14 CAl.
Lemma C3_ok : ok_ctx name T (ctx_of C3l) * ok_tm name T (ctx_of C3l) (ltr AK (Rga (v 11) (v 12) (v 13)) (A0f (v 6)) (A0f (v 7))) (lty AK). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma wr_ok : ok_tm name T AL wr (eqv (Tat 10) (ltr AK (Rga lam us ds) (A0f (v 6)) (A0f (v 7))) (v 10)).
Proof.
  destruct hx as [[[a b] c] d].
  assert (o3 : ok_sub name T AL (list_sub (Row 0 11 ++ [lam; us; ds])) (ctx_of C3l)).
  { apply (args_known _ _ [11; 12; 13]); [clear; vmc|]. refine (ok_eq _ _ _ _ a _, (ok_eq _ _ _ _ b _, (ok_eq _ _ _ _ c _, tt))); clear; vmr. }
  assert (k : ok_tm name T AL (ltr AK (Rga lam us ds) (A0f (v 6)) (A0f (v 7))) (lty AK)).
  { assert (e : sub_ (ltr AK (Rga (v 11) (v 12) (v 13)) (A0f (v 6)) (A0f (v 7))) (Row 0 11 ++ [lam; us; ds]) = ltr AK (Rga lam us ds) (A0f (v 6)) (A0f (v 7))) by (clear; vmr).
    rewrite <- e. refine (puts _ _ _ _ _ _ (fst C3_ok) o3 (snd C3_ok) _). clear; vmr. }
  assert (o : ok_sub name T AL (list_sub wa_) (ctx_of Dsy)).
  { apply (args_known _ _ [7; 8]); [clear; vmc|]. refine (ok_eq _ _ _ _ k _, (ok_eq _ _ _ _ d _, tt)); clear; vmr. }
  assert (e : sub_ (under Dsy (eqv (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 5)) (v 7) (v 6) (Row 0 9)) wa_ = wr) by (clear; vmr). rewrite <- e. refine (puts _ _ _ _ _ _ (fst Dsy_ok) o (snd Dsy_ok) _). clear. vmr.
Qed.
Lemma ptA_ok : ok_sub name T AL (list_sub ptA) CG.
Proof.
  pose proof wr_ok as w. destruct hx as [[[a b] c] d]. apply (args_known _ _ [8; 10; 12; 14]); [clear; vmc|].
  refine (ok_eq _ _ _ _ a _, (ok_eq _ _ _ _ b _, (ok_eq _ _ _ _ c _, (ok_eq _ _ _ _ w _, tt)))); generalize wr; clear; intros; vmr.
Qed.
End Control.
