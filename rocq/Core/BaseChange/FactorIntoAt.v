(* A factorisation of the image in E gives a factorisation in the base change (`factor_base` in FactorBaseAll.v). *)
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
From CaTTExp Require Import Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT Core.BaseChange.ArrowControlU.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT Core.BaseChange.ArrowControlU.
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.FactorIntoOk.
(* the second arrow l2, with components (al2, k, ka2), and l1·l2 ≡ m with a chosen image in the base *)
Definition qb := Row 0 6 ++ [v 7; v 8; al2; v 23; ka2].
Definition sX l2 u2 d2 w2 := Row 0 16 ++ [l2; al2; u2; v 23; d2; ka2; w2; v 17; f2_; v 19; v 24; v 21; rho2].
Definition sC l2 u2 d2 w2 := let s := sX l2 u2 d2 w2 in [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 8; v 17; v 19; v 21; sub_ l12 s; sub_ u12 s; sub_ d12 s; sub_ k12w s; v 16; v 18; v 20; v 22].
Lemma qb_ok : ok_sub name T YC (list_sub qb) AL.
Proof. destruct ka2_ok as [[a _] b]. apply (args_known _ _ [8; 10]); [vmc|]. refine (ok_eq _ _ _ _ a _, (ok_eq _ _ _ _ b _, tt)); vmr. Qed.
Section At.
Context (l2 u2 d2 w2 : Tm name) (h1 : ok_tm name T YC l2 (tyH a7 a8)) (h2 : ok_tm name T YC u2 (lty (Ut a7 a8 l2 al2 (v 0)))) (h3 : ok_tm name T YC d2 (lty (Dt a7 a8 l2 (v 23) (v 0)))) (h4 : ok_tm name T YC w2 (eqv (tyK a7 a8 al2 (v 23)) (kt a7 a8 l2 al2 (v 23) u2 d2) ka2)).
Lemma sX_ok : ok_sub name T YC (list_sub (sX l2 u2 d2 w2)) XC.
Proof.
  destruct ka2_ok as [[a f] b]. pose proof rho2_ok as r. revert a f b r h2 h4. unfold sX. set (x := al2). set (y := f2_). set (z := ka2). unfold trho2. fold x y z. generalize rho2 x y z. clear - h1 h3. intros r x y z a f b hr h2 h4.
  apply (args_known _ _ [16; 17; 18; 20; 21; 22; 24; 28]); [vmc|].
  refine (ok_eq _ _ _ _ h1 _, (ok_eq _ _ _ _ a _, (ok_eq _ _ _ _ h2 _, (ok_eq _ _ _ _ h3 _, (ok_eq _ _ _ _ b _, (ok_eq _ _ _ _ h4 _, (ok_eq _ _ _ _ f _, (ok_eq _ _ _ _ hr _, tt)))))))); vmr.
Qed.
Lemma sC_ok : ok_sub name T YC (list_sub (sC l2 u2 d2 w2)) CC.
Proof.
  pose proof sX_ok as o. destruct ud12_ok as [[a b] c].
  pose proof (puts _ _ _ _ _ _ XC_ok o a eq_refl) as a'. pose proof (puts _ _ _ _ _ _ XC_ok o b eq_refl) as b'. pose proof (puts _ _ _ _ _ _ XC_ok o c eq_refl) as c'. pose proof (puts _ _ _ _ _ _ XC_ok o composite_exact eq_refl) as d'.
  apply (args_known _ _ [11; 12; 13; 14]); [clear; vmc|]. clear - a' b' c' d'. revert a' b' c' d'. unfold sC, sX. generalize rho2 f2_ ka2 al2. intros r f k al a' b' c' d'.
  refine (ok_eq _ _ _ _ a' _, (ok_eq _ _ _ _ b' _, (ok_eq _ _ _ _ c' _, (ok_eq _ _ _ _ d' _, tt)))); vmr.
Qed.
End At.
