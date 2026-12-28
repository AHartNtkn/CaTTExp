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
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* Two arrows with the same components *)
Definition CCl := CAl ++ [arr (hom (v 5) jP) (v 6) (v 7); lty (Uof (v 15) (v 0)); lty (Dof (v 15) (v 0)); eqv (Tat 10) (ltr AK (Rga (v 15) (v 16) (v 17)) (A0f (v 6)) (A0f (v 7))) (v 10)].
Definition CC := ctx_of CCl.
Lemma CC_ok : ok_ctx name T CC. Proof. apply closed_sound. vmc. Qed.
Definition s1_ := Row 0 15. Definition s2_ := Row 0 11 ++ Row 15 4.
Lemma s12_ok : ok_sub name T CC (list_sub s1_) CA * ok_sub name T CC (list_sub s2_) CA. Proof. split; apply (args_known _ _ []); [vmc|exact tt|vmc|exact tt]. Qed.
Definition aU := Row 0 11 ++ [v 11; su; sd; v 15; sub_ su s2_; sub_ sd s2_; fst3 cvc; snd3 cvc; snd cvc; sub_ (snd cvc) s2_].
Lemma ends_same : sub_ (fst3 cvc) s1_ = fst3 cvc /\ sub_ (snd3 cvc) s1_ = snd3 cvc /\ sub_ (snd cvc) s1_ = snd cvc /\ sub_ (fst3 cvc) s2_ = fst3 cvc /\ sub_ (snd3 cvc) s2_ = snd3 cvc.
Proof. split; [vmr|split; [vmr|split; [vmr|split; vmr]]]. Qed.
Lemma aU_ok : ok_sub name T CC (list_sub aU) TwoArrowsA.U2.
Proof.
  destruct s12_ok as [i1 i2]. pose proof cvc_ok as h. destruct ends_same as [e1 [e2 [e3 [e4 e5]]]]. unfold aU. destruct su_ok as [[[u1 u2] _] _].
  unfold fst3, snd3 in *. destruct cvc as [[x y] z]. cbn [fst snd] in *. destruct h as [[dx dy] dz].
  assert (x1 : ok_tm name T CC x (lsa AK kR')) by (rewrite <- e1; refine (puts _ _ _ _ _ _ CA_ok i1 dx _); clear; vmr).
  assert (x2 : ok_tm name T CC y (lsb AK kR')) by (rewrite <- e2; refine (puts _ _ _ _ _ _ CA_ok i1 dy _); clear; vmr).
  assert (x3 : ok_tm name T CC z (lsw AK kR' x y)) by (rewrite <- e3; refine (puts _ _ _ _ _ _ CA_ok i1 dz _); rewrite <- e1 at 2; rewrite <- e2 at 2; clear; vmr).
  assert (x4 : ok_tm name T CC (sub_ z s2_) (lsw AK (AR (v 15) (sub_ su s2_) (sub_ sd s2_)) x y)) by (refine (puts _ _ _ _ _ _ CA_ok i2 dz _); rewrite <- e4 at 2; rewrite <- e5 at 2; clear; vmr).
  apply (args_known _ _ [17; 18; 19; 20]); [clear; vmc|]. refine (ok_eq _ _ _ _ x1 _, (ok_eq _ _ _ _ x2 _, (ok_eq _ _ _ _ x3 _, (ok_eq _ _ _ _ x4 _, tt)))); clear; vmr.
Qed.
Theorem same_here : {t : Tm name & ok_tm name T CC t (eqv H_ (v 11) (v 15))}.
Proof. destruct SameArrows.same_arrows as [t h]. exists (sub_ t aU). refine (puts _ _ _ _ _ _ TwoArrowsA.U2_ok aU_ok h _). vmr. Qed.
