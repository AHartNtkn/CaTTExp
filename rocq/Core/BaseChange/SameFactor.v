(* Two factorisations in the base change are equal when their images in E are joined by a cell with the right image in S (`same_factor_base` in SameFactorBase.v). *)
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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.EqualLadders Core.BaseChange.ImageKappa Core.BaseChange.SwapLadder Core.BaseChange.ImageFactor Core.BaseChange.LaddersOver.
(* two factorisations of one problem: 31-40 the first, 41-50 the second; 51 : wE ≡ wE', 52 : κE ≡ (51 ▹ p)·κE' *)
Definition v2nd := Row 0 31 ++ Row 41 10.
Definition sb2 t := subst_tm t (list_sub v2nd).
Definition lsb2 (x : led) := let e (y : eq_ (K := name)) := eqn (sb2 (from y)) (sb2 (to y)) (sb2 (lhs y)) (sb2 (rhs y)) (sb2 (pf y)) in lde (sb2 (lW x)) (sb2 (lS x)) (sb2 (lr x)) (sb2 (lr' x)) (e (ls x)) (e (lt_ x)) (sb2 (lw x)).
Definition wEw := sb2 wEv.
Definition wpS := arr (hom (v 5) (v 1)) (comp (v 5) (v 0) (v 27) (v 1) (v 2)) (comp (v 5) (v 0) cE (v 1) (v 2)).
Definition whE w := whisker (v 5) (v 0) (v 27) cE w (v 1) (v 2).
Definition wcE x y h := under [star; star; star; ob 1 2; ob 0 1; ob 0 1; cl 0 1 4 5; cl 0 1 4 5; eqv (cl 0 1 4 5) (v 6) (v 7)] (arr (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3)) (comp (v 0) (v 1) (v 5) (v 2) (v 3)))
  (whisker (v 0) (v 1) (v 4) (v 5) (v 6) (v 2) (v 3)) (whisker (v 0) (v 1) (v 4) (v 5) (v 7) (v 2) (v 3)) [v 5; v 0; v 1; v 2; v 27; cE; x; y; h].
Definition V2l := VCl ++ map (fun A => subst_ty A (list_sub v2nd)) (skipn 31 VCl) ++ [eqv (HE (v 27) cE) wEv wEw;
  eqv (eqv wpS (whE wEv) kS) kaEv (trans_ n_cell (v 5) (v 1) (comp (v 5) (v 0) (v 27) (v 1) (v 2)) (comp (v 5) (v 0) cE (v 1) (v 2)) (whE wEv) (whE wEw) kS (wcE wEv wEw (v 51)) (sb2 kaEv))].
Definition V2 := ctx_of V2l.
(* β2' ≡ β2 and α2' ≡ α2 *)
Definition eb2_ := tb_ (v 5) (v 3) (adn a7) (adn a8) (v 23) (v 34) (v 39) (v 44) (v 49).
Definition Y2v := lsb2 Y1v. Definition WL2 := lsb2 WLv.
Definition uE2 := sy2 (v 5) (v 0) (v 27) cE wEv wEw (v 51).
Definition vEa := v_so (tn WLv) (tn WL2) uE2. Definition ea2_ := vF' vEa.
(* κ ▹ over the common k *)
Definition kw2 := sb2 kwv. Definition F2_ := wv (Adn a7 a8 (v 34)) (Adn a7 a8 (v 44)) eb2_ di.
Definition G2_ := wcE wEv wEw (v 51).
Definition vEb := let x := K2S in let y := Y1v in let y' := Y2v in
  Build_vq y y' F2_ (sy2 (v 5) (v 1) (comp (v 5) (v 0) (v 27) (v 1) (v 2)) (comp (v 5) (v 0) cE (v 1) (v 2)) (whE wEv) (whE wEw) G2_)
  (uH Dvt vt0 (firstn 11 (vargs x y (v 0) (v 0)) ++ [lr y; kwv; lr y'; kw2; lr' y'; sb2 kaEv; lr' y; G2_; kaEv; v 52; lw y; vP vEk; lw y'; sb2 (vP vEk); F2_;
     uH Dtw tw0 [v 5; v 3; adn a7; adn a8; v 23; v 34; v 39; v 44; v 49; v 1; v 4]])).
Definition Kbv := Kt a7 a8 (v 32) (v 34). Definition Kbw := Kt a7 a8 (v 42) (v 44).
(* back from E: κ2' is κ2 with other sides *)
Definition vEc := v_th (v_th vEb (v_id (aw (v 5) (v 1) (as_ (wh (to_ WLv) dp)) (at_ (wh (to_ WLv) dp)) (whE wEv)) (aw (v 5) (v 1) (as_ (wh (to_ WLv) dp)) (at_ (wh (to_ WLv) dp)) (whE wEw)) (vF' vEb) (vF (v_po vEa dp)) (uH Dwy wy0 [v 5; v 0; v 1; v 2; v 27; cE; wEv; wEw; v 51]))) (v_po vEa dp).
Definition vEd := v_v (v_ed vEc (Kbv (v 0)) (Kbw (v 0)) (wea a7 sb_) (wea a8 sc_)) (v 36) (bkw (Kbv (v 36)) WLv dp) (v 46) (bkw (Kbw (v 46)) WL2 dp).
(* l2 with the components of l2' *)
Definition i2w := aA a7 a8 (v 31). Definition rf2 := refl_ n_cell (tyH a7 a8) (v 31).
Definition U2_ := Ut a7 a8 (v 31) (v 32) (v 33). Definition D2_ := Dt a7 a8 (v 31) (v 34) (v 35).
Definition u2n := ucg (vargs U2_ (Ut a7 a8 (v 31) (v 42) (v 0)) (wv i2w i2w rf2 jup) ea2_). Definition d2n := ucg (vargs D2_ (Dt a7 a8 (v 31) (v 44) (v 0)) (wv i2w i2w rf2 jdn) eb2_).
Definition vUn := let z := Ut a7 a8 (v 31) (v 42) u2n in Build_vq U2_ z (wv i2w i2w rf2 jup) ea2_ (refl_ n_cell (lty z) u2n). Definition vDn := let z := Dt a7 a8 (v 31) (v 44) d2n in Build_vq D2_ z (wv i2w i2w rf2 jdn) eb2_ (refl_ n_cell (lty z) d2n).
Definition vRn := let las' g h := v_as i2w i2w rf2 g h in v_th (v_th (v_th (v_th (v_tn (v_po vDn di)) (las' jdn di)) (v_iv i2w i2w rf2 (turn jcl))) (v_tn (las' jup dp))) (v_po vUn dp).
Definition k2n := kt a7 a8 (v 31) (v 42) (v 44) u2n d2n.
Definition vKn := v_v (v_ed vRn (Kbv (v 0)) (Kbw (v 0)) (A0f a7) (A0f a8)) (v 36) (v 37) k2n (refl_ n_cell (lty (Kbw (v 0))) k2n).
Definition w2n := let z := Kbw (v 0) in uH Dzx zx0 [lW z; lS z; rhs (ls z); rhs (lt_ z); cdt (lW z) (lS z) (lr z) (ls z) (lt_ z); lr' z; ucg (vargs (Kbv (v 36)) z (vF vKn) (vF' vKn)); k2n; vP vKn; v 46; vP vEd].
Lemma V2_ok : ok_ctx name T V2. Proof. apply closed_sound. vmc. Qed.
Lemma vEb_ok : ok_tm name T V2 (vP vEb) (vty_ vEb). Proof. apply ctm_sound; vmc. Qed.
Definition sCw := Row 0 6 ++ [a7; a8; v 42; v 44; v 46; v 31; u2n; d2n; w2n; v 41; v 43; v 45; v 47].
Lemma sCw_ok : ok_sub name T V2 (list_sub sCw) CC. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Theorem same_factor : {t : Tm name & ok_tm name T V2 t (eqv (tyH a7 a8) (v 31) (v 41))}.
Proof. destruct ArrowControlH.same_here as [t h]. exists (sub_ t sCw). refine (puts _ _ _ _ _ _ CC_ok sCw_ok h _). vmr. Qed.
