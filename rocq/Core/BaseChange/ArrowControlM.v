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
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG Core.BaseChange.ArrowControlH Core.BaseChange.ArrowControlI Core.BaseChange.ArrowControlJ Core.BaseChange.ArrowControlK Core.BaseChange.ArrowControlL.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL.
Definition QTy l L p e := eqv (eqv Tb (ldn L) (ldn l)) (cwd L l p) e.
(* an arrow l at 8, an arrow L at 9 and p : L ≡ l *)
Definition Dcw := ASl ++ [H_; eqv H_ (v 9) (v 8)].
Lemma Dcw_ok : ok_ctx name T (ctx_of Dcw) * ok_tm name T (ctx_of Dcw) (cwd (v 9) (v 8) (v 10)) (eqv Tb (ldn (v 9)) (ldn (v 8))) * ok_tm name T (ctx_of Dcw) (ldn (v 9)) Tb. Proof. split; [split|]; [apply closed_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.
Lemma cwd_at G l L p : ok_sub name T G (list_sub (Row 0 8 ++ [l])) AS -> ok_tm name T G L H_ -> ok_tm name T G p (eqv H_ L l) -> ok_tm name T G (cwd L l p) (eqv Tb (ldn L) (ldn l)) * ok_tm name T G (ldn L) Tb.
Proof.
  intros h a b. assert (o : ok_sub name T G (list_sub (Row 0 8 ++ [l; L; p])) (ctx_of Dcw)).
  { change (ok_sub name T G (sub_extend (sub_extend (list_sub (Row 0 8 ++ [l])) L) p) (extend (extend AS H_) (eqv H_ (v 9) (v 8)))). constructor; [constructor; [exact h|]|].
    - refine (ok_eq _ _ _ _ a _). clear. vmr.
    - refine (ok_eq _ _ _ _ b _). clear. vmr. }
  assert (e1 : sub_ (cwd (v 9) (v 8) (v 10)) (Row 0 8 ++ [l; L; p]) = cwd L l p) by (clear; vmr). assert (e2 : sub_ (ldn (v 9)) (Row 0 8 ++ [l; L; p]) = ldn L) by (clear; vmr). rewrite <- e1, <- e2.
  split; [refine (puts _ _ _ _ _ _ (fst (fst Dcw_ok)) o (snd (fst Dcw_ok)) _)|refine (puts _ _ _ _ _ _ (fst (fst Dcw_ok)) o (snd Dcw_ok) _)]; clear; vmr.
Qed.
