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
From CaTTExp Require Import Core.BaseChange.TwoFactors Core.BaseChange.ImageFactorOk Core.BaseChange.BaseFactorisation.
Lemma ty_same (A B : Ty name) : eqb_ty name Kernel.bare_same A B = true -> A = B. Proof. exact (proj1 (Syntax.eqb_sound name Kernel.bare_same (same_name_sound name T)) A B). Qed.
Lemma tm_same (a b : Tm name) : eqb_tm name Kernel.bare_same a b = true -> a = b. Proof. exact (proj1 (proj2 (Syntax.eqb_sound name Kernel.bare_same (same_name_sound name T))) a b). Qed.
Definition Sa t := subst_tm t (list_sub sVa). Definition Sb t := subst_tm t (list_sub sVb).
Definition aUU := [v 0; v 1; v 2; v 9; v 10; v 11; v 12; v 13; v 14; v 19; tm tmu; Sa cE; Sa wEv; Sb wEv; Sa mE; Sa muEv; Sb muEv; Sa kS; Sa kaEv; Sb kaEv; Sa rE; Sa rhEv; Sb rhEv].
Lemma eqv_parts' G A a b t : ok_ctx name T G -> ok_tm name T G t (eqv A a b) -> ok_tm name T G a A * ok_tm name T G b A.
Proof. intros g h. pose proof (typed_type name T _ _ _ g h) as k. inversion k; subst. split; assumption. Qed.
Definition sameT i t B := eqb_ty name Kernel.bare_same (subst_ty B (list_sub t)) (subst_ty (nth i CF.UUl star) (list_sub aUU)) = true.
Lemma viaS s n B xs : map (fun t => subst_tm t (list_sub s)) (Row 0 n) = s -> length (Row 0 n) = n -> ty_in (n + length xs) B = true -> subst_ty (subst_ty B (list_sub (Row 0 n ++ xs))) (list_sub s) = subst_ty B (list_sub (s ++ map (fun t => subst_tm t (list_sub s)) xs)).
Proof. intros e l h. rewrite ty_list by (rewrite length_app, l; exact h). now rewrite map_app, e. Qed.
Lemma rowab : map (fun t => subst_tm t (list_sub sVa)) (Row 0 41) = sVa /\ map (fun t => subst_tm t (list_sub sVb)) (Row 0 41) = sVb. Proof. split; vmr. Qed.
Definition Bmu w m := eqv (HE (v 25) cE) (comp2 (v 5) (v 0) (v 25) (v 27) (v 29) cE w) m.
Definition Bka w k := eqv wpS (whE w) k.
Definition tyr' m k := subst_ty BRR (list_sub [v 5; v 0; v 1; v 2; v 25; v 27; cE; v 29; v 0; m; v 0; k; v 0]).
Definition Brh w m mu k ka r := eqv (tyr' m k) (RR [v 5; v 0; v 1; v 2; v 25; v 27; cE; v 29; w; m; mu; k; ka]) r.
Lemma B_is : (forall w m, Bmu w m = subst_ty (Bmu (v 41) (v 42)) (list_sub (Row 0 41 ++ [w; m]))) * (forall w m, Bka w m = subst_ty (Bka (v 41) (v 42)) (list_sub (Row 0 41 ++ [w; m]))) *
  (forall w m mu k ka r, Brh w m mu k ka r = subst_ty (Brh (v 41) (v 42) (v 43) (v 44) (v 45) (v 46)) (list_sub (Row 0 41 ++ [w; m; mu; k; ka; r]))).
Proof. split; [split|]; intros; vmr. Qed.
Lemma same_ab : (Sb mE = Sa mE) * (Sb kS = Sa kS). Proof. split; apply tm_same; vmc. Qed.
Lemma same_r : Sb rE = Sa rE. Proof. apply tm_same; vmc. Qed.
Lemma facs_ok s : ok_sub name T UP (list_sub s) VC -> map (fun t => subst_tm t (list_sub s)) (Row 0 41) = s -> let S t := subst_tm t (list_sub s) in
  ok_tm name T UP (S wEv) (subst_ty (HE (v 27) cE) (list_sub s)) * ok_tm name T UP (S muEv) (subst_ty (Bmu (v 41) (v 42)) (list_sub (s ++ [S wEv; S mE]))) * ok_tm name T UP (S kaEv) (subst_ty (Bka (v 41) (v 42)) (list_sub (s ++ [S wEv; S kS]))) *
  ok_tm name T UP (S rhEv) (subst_ty (Brh (v 41) (v 42) (v 43) (v 44) (v 45) (v 46)) (list_sub (s ++ [S wEv; S mE; S muEv; S kS; S kaEv; S rE]))).
Proof.
  intros o e S_. destruct mkE_ok as [[a1 a2] a3]. pose proof rhEv_ok as a4. destruct B_is as [[b1 b2] b3].
  change (ok_tm name T VC muEv (Bmu wEv mE)) in a2. change (ok_tm name T VC kaEv (Bka wEv kS)) in a3. change (ok_tm name T VC rhEv (Brh wEv mE muEv kS kaEv rE)) in a4. rewrite b1 in a2. rewrite b2 in a3. rewrite b3 in a4.
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ VC_ok o a1) as c1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ VC_ok o a2) as c2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ VC_ok o a3) as c3. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ VC_ok o a4) as c4.
  rewrite viaS in c2 by (first [exact e | reflexivity | clear; vmr]). rewrite viaS in c3 by (first [exact e | reflexivity | clear; vmr]). rewrite viaS in c4 by (first [exact e | reflexivity | clear; vmr]).
  split; [split; [split|]|]; assumption.
Qed.
