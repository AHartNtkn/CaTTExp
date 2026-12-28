(* Two solutions of a factorisation problem in the base change are equal (`same_factorisation` in SameFactorisation.v). *)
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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.FactorBaseAt Core.BaseChange.FactorBaseTypes Core.BaseChange.FactorBaseAll Core.BaseChange.BaseFactorisation Core.BaseChange.EqualLadders.
From CaTTExp Require Import Core.BaseChange.ImageKappa Core.BaseChange.SwapLadder Core.BaseChange.ImageFactor Core.BaseChange.LaddersOver Core.BaseChange.FactorIntoOk Core.BaseChange.FactorIntoAt Core.BaseChange.LadderSquares Core.BaseChange.BaseTriangle.
From CaTTExp Require Import Core.BaseChange.FactorBase Core.BaseChange.SameFactor Core.BaseChange.BaseFactors Core.BaseChange.FactorProblem Core.BaseChange.SameFactorBase.
From CaTTExp Require Core.BaseChange.CocartFactorisations Core.BaseChange.CocartControlA.
Module CF := CaTTExp.Core.BaseChange.CocartFactorisations.
Module CA_ := CaTTExp.Core.BaseChange.CocartControlA.
Module CU := CaTTExp.Core.BaseChange.CocartUnique.
From CaTTExp Require Import Core.BaseChange.TwoFactors Core.BaseChange.ImageFactorOk Core.BaseChange.BaseFactorisation Core.BaseChange.TwoImages Core.BaseChange.TwoImagesA.
Definition facT (S_ : Tm name -> Tm name) s m k r := (ok_tm name T UP (S_ wEv) (subst_ty (HE (v 27) cE) (list_sub s)) * ok_tm name T UP (S_ muEv) (subst_ty (Bmu (v 41) (v 42)) (list_sub (s ++ [S_ wEv; m]))) * ok_tm name T UP (S_ kaEv) (subst_ty (Bka (v 41) (v 42)) (list_sub (s ++ [S_ wEv; k]))) *
  ok_tm name T UP (S_ rhEv) (subst_ty (Brh (v 41) (v 42) (v 43) (v 44) (v 45) (v 46)) (list_sub (s ++ [S_ wEv; m; S_ muEv; k; S_ kaEv; r]))))%type.
Lemma facA : facT Sa sVa (Sa mE) (Sa kS) (Sa rE). Proof. exact (facs_ok sVa (fst sVab_ok) (proj1 rowab)). Qed.
Lemma facB : facT Sb sVb (Sa mE) (Sa kS) (Sa rE). Proof. rewrite <- (fst same_ab), <- (snd same_ab), <- same_r. exact (facs_ok sVb (snd sVab_ok) (proj2 rowab)). Qed.
Lemma aUU_ok : ok_sub name T UP (list_sub aUU) (ctx_of CF.UUl).
Proof.
  destruct mE_Sa as [[m k] r]. destruct facA as [[[a1 a2] a3] a4]. destruct facB as [[[b1 b2] b3] b4]. pose proof aUU0_ok as o.
  change (firstn 12 aUU) with [v 0; v 1; v 2; v 9; v 10; v 11; v 12; v 13; v 14; v 19; tm tmu; Sa cE] in o. unfold aUU.
  revert m k r a1 a2 a3 a4 b1 b2 b3 b4. generalize (Sa wEv) (Sb wEv) (Sa mE) (Sa muEv) (Sb muEv) (Sa kS) (Sa kaEv) (Sb kaEv) (Sa rE) (Sa rhEv) (Sb rhEv).
  intros w w' m0 mu mu' k0 ka ka' r0 rh rh' m k r a1 a2 a3 a4 b1 b2 b3 b4.
  assert (s : forall (l : list (Tm name)) x y z, l ++ x :: y :: z = (l ++ [x]) ++ y :: z) by (intros; now rewrite <- app_assoc).
  change (ok_sub name T UP (list_sub ([v 0; v 1; v 2; v 9; v 10; v 11; v 12; v 13; v 14; v 19; tm tmu; Sa cE] ++ [w; w'; m0; mu; mu'; k0; ka; ka'; r0; rh; rh'])) (ctx_of CF.UUl)). rewrite !s.
  do 11 (refine (more_ok _ _ _ _ _ _ _ _ _); [|eassumption|vmr]).
  exact o.
Qed.
