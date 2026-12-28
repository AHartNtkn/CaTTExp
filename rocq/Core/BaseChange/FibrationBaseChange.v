(* The restriction of a fibration along any map has the data of a fibration (`fibration_base_change`). *)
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
From CaTTExp Require Import Core.PointIsLift Core.PointMorphisms Core.BaseChange.LiftArrow Core.BaseChange.LiftOverParts.
From CaTTExp Require Core.BaseChange.LiftPieces.
Module LP := CaTTExp.Core.BaseChange.LiftPieces.
(* α_P from its parts, over 0-20 and the inverse of χ(ℓ) *)
Definition FBl := firstn 21 Fgl ++ [cocart1 n_st (v 0) (v 1) (v 2) TE prE aE lE; cocart2 n_st n_cell (v 0) (v 1) (v 2) TE prE aE lE (v 21)]. Definition FB := ctx_of FBl.
Definition sgPg := [WP; tm (cmp mm mAl); tm dd; pf zP].
Definition alg := lft 5 PS (Row 0 5) sgPg. Definition eUg : eq_ (K := name) := lk 5 PS (Row 0 5) sgPg 6 (v 0). Definition eDg : eq_ (K := name) := lk 5 PS (Row 0 5) sgPg 7 (v 3).
Definition sB := Row 0 21 ++ [alg; pf eUg; pf eDg; ls_ (Row 0 5) sgPg; v 21; v 22].
Lemma FB_ok : ok_ctx name T FB. Proof. apply closed_sound. vmc. Qed.
Lemma sB_ok : ok_sub name T FB (list_sub sB) Fi. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition sA := Row 0 5 ++ [LP.WP; tm LP.qq; tm LP.dd; LP.uu_; LP.TE; LP.prE; LP.cdE; LP.unE; v 5; v 6; v 7; v 8; tm LP.mm; pf LP.eq4; pf LP.eq5; LP.cvl; v 9; v 10].
Lemma sA_ok : ok_sub name T LP.FX (list_sub sA) FB. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* the fibration of Core/FibData.v with a map X′ → X into its base: 9 X′, 10 b *)
Definition Fbl : list (Ty name) := map (fun i => match lookup (fib n_st n_cell) i with Some A => A | None => @star name end) (seq 0 9) ++ [star; ob 9 0]. Definition Fb_ctx := ctx_of Fbl.
Definition toFX := map v [1; 0; 2; 9; 10; 3; 4; 5; 6; 7; 8].
Lemma toFX_ok : ok_ctx name T Fb_ctx * ok_sub name T Fb_ctx (list_sub toFX) LP.FX. Proof. split; [apply closed_sound; vmc|apply (args_known _ _ []); [vmc|exact tt]]. Qed.
Definition baseP := subst_tm jP (list_sub toFX). Definition projP := subst_tm (tm jdn) (list_sub toFX).
Definition sAB := map (fun t => subst_tm t (list_sub sA)) sB.
(* the types of the last four entries of the data, over 0 X′, 1 P, 2 its projection, 3 the comma, 4 5 6 its two maps and its cell, 7 α, 8 o, 9 ℓ, 10 the inverse *)
Definition fty i := match i with 5 => arr (hom (v 3) (v 1)) (v 4) (v 7) | 6 => lift_over n_cell (v 1) (v 0) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
  | 7 => cocart1 n_st (v 1) (v 0) (v 2) (v 3) (v 4) (v 7) (v 9) | _ => cocart2 n_st n_cell (v 1) (v 0) (v 2) (v 3) (v 4) (v 7) (v 9) (v 10) end.
Definition at_X t := subst_tm t (list_sub toFX). Definition at_A t := at_X (subst_tm t (list_sub sA)). Definition at_B t := at_A (subst_tm t (list_sub sB)).
Definition pts l d := [v 3; jP; tm jdn; WP; tm qq; tm dd; uu_; tm alP; pf (turn eD); l; d].
Definition cma := let s := [v 1; v 0; v 2] in [comma n_st (v 1) (v 0) (v 2); pr n_st (v 1) (v 0) (v 2); cod n_st (v 1) (v 0) (v 2); uni n_st (v 1) (v 0) (v 2)].
Lemma pts_at l d : map at_B (pts l d) = map (fun t => subst_tm t (list_sub [v 9; baseP; projP; at_B (tm alP); at_B (pf (turn eD)); at_B l; v 0; at_B d])) (map v [0; 1; 2] ++ cma ++ map v [3; 4; 5; 7]).
Proof. unfold pts. cbn [map app]. generalize (at_B (tm alP)) (at_B (pf (turn eD))) (at_B l) (at_B d). clear. intros a o l' d'. repeat (apply f_equal2; [vmr|]). reflexivity. Qed.
Lemma fty_at i l d : subst_ty (subst_ty (subst_ty (subst_ty (fty i) (list_sub (pts l d))) (list_sub sB)) (list_sub sA)) (list_sub toFX) = subst_ty (subst_ty (fty i) (list_sub (map v [0; 1; 2] ++ cma ++ map v [3; 4; 5; 7]))) (list_sub [v 9; baseP; projP; at_B (tm alP); at_B (pf (turn eD)); at_B l; v 0; at_B d]).
Proof.
  assert (h : ty_in 11 (fty i) = true) by (do 9 (destruct i as [|i]; [vmr|]); vmr).
  rewrite !(ty_list (fty i)) by exact h. apply (f_equal (fun x => subst_ty (fty i) (list_sub x))). rewrite <- pts_at, !map_map. reflexivity.
Qed.
(* The restriction of a fibration along any map has the data of a fibration: X′, the base change, its projection, α′, o′, ℓ′, c′ and an inverse of χ(ℓ′) *)
Theorem fibration_base_change : {s : list (Tm name) & ok_sub name T Fb_ctx (list_sub ([v 9; baseP; projP] ++ s)) (fib n_st n_cell)}.
Proof.
  destruct lift_over_parts as [l [c [d [a [[[h1 h2] h3] h4]]]]].
  assert (w : ok_ctx name T Fi) by (apply closed_sound; vmc).
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w sB_ok h1) as k1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w sB_ok h2) as k2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w sB_ok h3) as k3. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w sB_ok h4) as k4. clear h1 h2 h3 h4 w.
  pose proof FB_ok as w. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w sA_ok k1) as h1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w sA_ok k2) as h2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w sA_ok k3) as h3. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w sA_ok k4) as h4. clear k1 k2 k3 k4 w.
  destruct toFX_ok as [_ o]. pose proof LP.FX_ok as w. 
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w o h1) as k1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w o h2) as k2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w o h3) as k3. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ w o h4) as k4. clear h1 h2 h3 h4 w o.
  fold (at_X (subst_tm (subst_tm l (list_sub sB)) (list_sub sA))) in k1. fold (at_A (subst_tm l (list_sub sB))) in k1. fold (at_B l) in k1.
  change (ok_tm name T Fb_ctx (at_B c) (subst_ty (subst_ty (subst_ty (subst_ty (fty 6) (list_sub (pts l d))) (list_sub sB)) (list_sub sA)) (list_sub toFX))) in k2.
  change (ok_tm name T Fb_ctx (at_B l) (subst_ty (subst_ty (subst_ty (subst_ty (fty 5) (list_sub (pts l d))) (list_sub sB)) (list_sub sA)) (list_sub toFX))) in k1.
  change (ok_tm name T Fb_ctx (at_B d) (subst_ty (subst_ty (subst_ty (subst_ty (fty 7) (list_sub (pts l d))) (list_sub sB)) (list_sub sA)) (list_sub toFX))) in k3.
  change (ok_tm name T Fb_ctx (at_B a) (subst_ty (subst_ty (subst_ty (subst_ty (fty 8) (list_sub (pts l d))) (list_sub sB)) (list_sub sA)) (list_sub toFX))) in k4.
  rewrite fty_at in k1, k2, k3, k4.
  assert (z0 : ok_sub name T Fb_ctx (list_sub [v 9; baseP; projP; at_B (tm alP); at_B (pf (turn eD))]) (ctx_of (firstn 5 Fbl))) by (clear; apply (args_known _ _ []); [vmc|exact tt]).
  revert z0 k1 k2 k3 k4. generalize (at_B l) (at_B c) (at_B d) (at_B a) (at_B (tm alP)) (at_B (pf (turn eD))) baseP projP. clear. intros l c d a al o P q z0 k1 k2 k3 k4.
  exists [al; o; l; c; d; a].
  change (ok_sub name T Fb_ctx (list_sub (((([v 9; P; q; al; o] ++ [l]) ++ [c]) ++ [d]) ++ [a])) (fib n_st n_cell)).
  assert (e : extend (extend (extend (extend (ctx_of (firstn 5 Fbl)) (nth 5 Fbl star)) (nth 6 Fbl star)) (nth 7 Fbl star)) (nth 8 Fbl star) = fib n_st n_cell) by (clear; vmr). rewrite <- e. clear e.
  refine (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ z0 k1 _) k2 _) k3 _) k4 _); clear; vmr.
Qed.
