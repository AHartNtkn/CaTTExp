(* An arrow of the base change is cocartesian when its image in E is a cocartesian arrow after a map T → T₀ (`cocartesian_over`). *)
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
From CaTTExp Require Import Core.BaseChange.SameFactorisation Core.BaseChange.NaturalAny.
Definition gen4 := Row 19 4. Definition Z4 := ctx_of Z4l.
Definition chE (l : list (Tm name)) := let W := nth 0 l (v 0) in let t := nth 1 l (v 0) in let e := nth 2 l (v 0) in let w := nth 3 l (v 0) in
  let tu := comp W (v 5) t jP (v 6) in let tv := comp W (v 5) t jP (v 7) in let tl := lwhisker W (v 5) t jP (v 6) (v 7) (v 8) in
  [W; t; e; comp2 W jP tu tv tl e w; whisker W jP tv e w (v 3) (tm jdn); chi_r n_cell W jP tu tv tl e w (v 3) (tm jdn)].
Definition Lall := last_all n_st 3 out_sig gLb. Definition Rall := last_all n_st 7 cocart_sig gRb.
Definition toRb l := last_lift n_st 7 cocart_sig gRb l. Definition toLb l := last_lift n_st 3 out_sig gLb l.
Definition chb := toRb (chE Lall).
Example chb_is : chb = chi n_st n_cell jP (v 3) (tm jdn) (v 5) (v 6) (v 7) (v 8). Proof. vmr. Qed.
Lemma base_ok : ok_ctx name T G0c * ok_tm name T G0c chb (hom Lb Rb) * ok_ty name T G0c (eqv star Lb Rb). Proof. assert (w : ok_ctx name T (ctx_of (firstn 19 EXl ++ [eqv star Lb Rb]))) by (apply closed_sound; vmc). split; [split; [apply closed_sound; vmc|apply ctm_sound; vmc]|]. inversion w. assumption. Qed.
(* [W t e w] ; χ over Z4 *)
Definition lch := natural n_st n_cell 3 out_sig (ctx_of Z4l) (list_sub gLb) Rb (fun l => toRb (chE l)) gen4 Lall (last_lifts n_st 3 out_sig gLb gen4).
Lemma lch_ok : ok_tm name T Z4 lch (eqv (hom (v 19) Rb) (comp (v 19) Lb lftb Rb chb) (toRb (chE gen4))). Proof. apply ctm_sound. vmc. Qed.
Definition cE := chE gen4.
(* w is a factorisation of the problem that it gives *)
Definition rfM := refl_ n_cell (arr (hom (v 19) jP) (tx 6) (v 21)) (nth 3 cE (v 0)).
Definition rfK := refl_ n_cell (arr (hom (v 19) (v 3)) (comp (v 19) jP (tx 7) (v 3) (tm jdn)) (comp (v 19) jP (v 21) (v 3) (tm jdn))) (nth 4 cE (v 0)).
Lemma cE_ok : ok_sub name T Z4 (list_sub (Row 0 19 ++ cE)) EX. Proof. unfold EX; apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition s18 := Row 0 19 ++ cE ++ [v 22].
Definition TM := subst_ty (nth 26 UPl star) (list_sub s18). Definition TK := subst_ty (nth 27 UPl star) (list_sub (s18 ++ [rfM])). Definition TR := subst_ty (nth 28 UPl star) (list_sub (s18 ++ [rfM; rfK])).
Lemma a1 : ok_tm name T Z4 rfM TM. Proof. apply ctm_sound; vmc. Qed.
Lemma a2 : ok_tm name T Z4 rfK TK. Proof. apply ctm_sound; vmc. Qed.
(* 0 1 W E, 2 3 g0 g1, 4 x, 5 g2, 6 y, 7 X, 8 p *)
Definition Drf : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; star; ob 1 7].
Definition rfa := let m := cc 0 1 2 3 4 5 6 in let k := whisker (v 0) (v 1) (v 3) (v 5) (v 6) (v 7) (v 8) in
  [v 0; v 1; v 7; v 8; v 2; v 3; v 5; v 4; v 6; m; refl_ n_cell (cl 0 1 2 5) m; k; refl_ n_cell (arr (ob 0 7) (comp (v 0) (v 1) (v 3) (v 7) (v 8)) (comp (v 0) (v 1) (v 5) (v 7) (v 8))) k].
Definition Brf := let P i := comp (v 0) (v 1) (v i) (v 7) (v 8) in eqv (arr (ob 0 7) (P 2) (P 5)) (whisker (v 0) (v 1) (v 2) (v 5) (cc 0 1 2 3 4 5 6) (v 7) (v 8))
  (comp2 (v 0) (v 7) (P 2) (P 3) (whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8)) (P 5) (whisker (v 0) (v 1) (v 3) (v 5) (v 6) (v 7) (v 8))).
Definition rfR := under Drf Brf (RR rfa) (chi_r n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) [v 19; jP; tx 6; tx 7; l1t; v 21; v 22; v 3; tm jdn].
Lemma a3 : ok_tm name T Z4 rfR TR. Proof. apply ctm_sound; vmc. Qed.
Definition s21 := s18 ++ [rfM; rfK; rfR].
Lemma s21_ok : ok_sub name T Z4 (list_sub s21) (ctx_of (firstn 29 UPl)).
Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* the factorisation of the generic problem, as a term *)
Definition fcw := projT1 factorisation.
Lemma fcw_ok : ok_tm name T EX fcw fW. Proof. unfold fcw. destruct factorisation as [w [m [k [r [[[h h2] h3] h4]]]]]. exact h. Qed.
Definition w1 := subst_tm fcw (list_sub (Row 0 19 ++ cE)).
Lemma w1_same : {t : Tm name & ok_tm name T Z4 t (eqv (nth 22 Z4l star) (v 22) w1)}.
Proof.
  unfold w1, fcw. destruct factorisation as [w [m [k [r [[[h1 h2] h3] h4]]]]]. cbn [projT1]. pose proof cE_ok as o. set (sg := Row 0 19 ++ cE) in *.
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok o h1) as k1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok o h2) as k2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok o h3) as k3. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok o h4) as k4.
  revert k1 k2 k3 k4. unfold fM, fK, fR. rewrite !ty_list by (vm_compute; reflexivity). rewrite !map_app. cbn [map].
  generalize (subst_tm w (list_sub sg)) (subst_tm m (list_sub sg)) (subst_tm k (list_sub sg)) (subst_tm r (list_sub sg)). clear -sg. intros w m k r k1 k2 k3 k4.
  assert (z : ok_sub name T Z4 (list_sub ((((s21 ++ [w]) ++ [m]) ++ [k]) ++ [r])) UP).
  { change UP with (extend (extend (extend (extend (ctx_of (firstn 29 UPl)) (nth 29 UPl star)) (nth 30 UPl star)) (nth 31 UPl star)) (nth 32 UPl star)).
    refine (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ s21_ok k1 _) k2 _) k3 _) k4 _); vmr. }
  destruct same_factorisation as [t h]. exists (sub_ t ((((s21 ++ [w]) ++ [m]) ++ [k]) ++ [r])). refine (puts _ _ _ _ _ _ UP_ok z h _). vmr.
Qed.
