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
From CaTTExp Require Import Core.BaseChange.TwoFactors Core.BaseChange.ImageFactorOk Core.BaseChange.BaseFactorisation Core.BaseChange.TwoImages Core.BaseChange.TwoImagesA Core.BaseChange.TwoImagesB.
Lemma more_ok G l D t A B : ok_sub name T G (list_sub l) D -> ok_tm name T G t B -> B = subst_ty A (list_sub l) -> ok_sub name T G (list_sub (l ++ [t])) (extend D A). Proof. intros h d ->. rewrite snoc_sub. now constructor. Qed.
Definition cTy u := eqv (eqv CA_.Hk0 (CA_.wh_ (v 12)) (v 17)) (v 18) (CA_.thk (CA_.wh_ (v 12)) (CA_.wh_ (v 13)) (v 17) (CA_.wpc (v 12) (v 13) u) (v 19)).
Lemma cTy_is u : cTy u = subst_ty (cTy (v 23)) (list_sub (Row 0 23 ++ [u])). Proof. vmr. Qed.
Lemma cTy_at (l : list (Tm name)) : length l = 23 -> map (fun t => subst_tm t (list_sub l)) (Row 0 23) = l. Proof. intros h. do 23 (destruct l as [|? l]; [discriminate|]). destruct l; [|discriminate]. reflexivity. Qed.
Lemma ty51 : subst_ty (eqv CA_.Hw (v 12) (v 13)) (list_sub aUU) = subst_ty (tyV 51) (list_sub zU). Proof. unfold aUU. generalize (Sa rhEv) (Sb rhEv) (Sa rE) (Sa kaEv) (Sb kaEv) (Sa muEv) (Sb muEv). intros. vmr. Qed.
Lemma ty52 u : subst_ty (cTy (v 23)) (list_sub (aUU ++ [u])) = subst_ty (tyV 52) (list_sub (zU ++ [u])). Proof. unfold aUU. generalize (Sa rhEv) (Sb rhEv) (Sa rE) (Sa muEv) (Sb muEv). intros. vmr. Qed.
Theorem same_factorisation : {t : Tm name & ok_tm name T UP t (eqv (subst_ty CS.swT (list_sub pP)) (v 25) (v 29))}.
Proof.
  destruct CF.factorisations_agree as [u [c [hu hc]]]. pose proof aUU_ok as o. set (U := subst_tm u (list_sub aUU)). set (C := subst_tm c (list_sub aUU)).
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ (fst (fst CF.UU_ok)) o hu) as k1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ (fst (fst CF.UU_ok)) o hc) as k2.
  change (ok_tm name T UP C (subst_ty (cTy u) (list_sub aUU))) in k2. rewrite cTy_is in k2. rewrite viaS in k2 by (first [exact (cTy_at aUU eq_refl) | reflexivity | clear; vmr]). cbn [map] in k2. fold U in k1, k2. rewrite ty51 in k1. rewrite ty52 in k2.
  assert (z0 : ok_sub name T UP (list_sub zU) (ctx_of (firstn 27 VZl))) by (clear; apply (args_known _ _ []); [vmc|exact tt]).
  assert (z1 : ok_sub name T UP (list_sub ((zU ++ [U]) ++ [C])) VZ).
  { change VZ with (extend (extend (ctx_of (firstn 27 VZl)) (tyV 51)) (tyV 52)). refine (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ z0 k1 eq_refl) k2 eq_refl). }
  destruct same_factor_base as [t h]. exists (sub_ t ((zU ++ [U]) ++ [C])). refine (puts _ _ _ _ _ _ VZ_ok z1 h _). clearbody U C. clear. vmr.
Qed.
