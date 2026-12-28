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
From CaTTExp Require Import Core.BaseChange.TrivialFactorisation.
Lemma trs G a b x y z p q : ok_tm name T G a star -> ok_tm name T G b star -> ok_tm name T G x (hom a b) -> ok_tm name T G y (hom a b) -> ok_tm name T G z (hom a b) ->
  ok_tm name T G p (eqv (hom a b) x y) -> ok_tm name T G q (eqv (hom a b) y z) -> {t : Tm name & ok_tm name T G t (eqv (hom a b) x z)}.
Proof.
  intros da db dx dy dz dp dq. set (I := ctx_of [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 3) (v 4)]).
  assert (wI : ok_ctx name T I) by (apply closed_sound; vmc).
  assert (di : ok_sub name T G (list_sub [a; b; x; y; z; p; q]) I) by (unfold I; repeat (refine (ok_snoc _ _ _ _ _ _ _ _ _); [|solve [eassumption]]); constructor).
  assert (d1 : ok_tm name T I (trans_eq n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (eqv (ob 0 1) (v 2) (v 4))) by (apply ctm_sound; vmc).
  eexists. exact (Kernel.kernel_subst _ _ I G _ _ _ wI di d1).
Qed.
Lemma trs' G a b x y z p q : ok_tm name T G a star -> ok_tm name T G b star -> ok_tm name T G x (hom a b) -> ok_tm name T G y (hom a b) -> ok_tm name T G z (hom a b) ->
  ok_tm name T G p (eqv (hom a b) x y) -> ok_tm name T G q (eqv (hom a b) z y) -> {t : Tm name & ok_tm name T G t (eqv (hom a b) x z)}.
Proof.
  intros da db dx dy dz dp dq. set (I := ctx_of [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 4) (v 3)]).
  assert (wI : ok_ctx name T I) by (apply closed_sound; vmc).
  assert (di : ok_sub name T G (list_sub [a; b; x; y; z; p; q]) I) by (unfold I; repeat (refine (ok_snoc _ _ _ _ _ _ _ _ _); [|solve [eassumption]]); constructor).
  assert (d1 : ok_tm name T I (under [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 4) (v 3)] (ob 0 1) (v 2) (v 4) (Row 0 7)) (eqv (ob 0 1) (v 2) (v 4))) by (apply ctm_sound; vmc).
  eexists. exact (Kernel.kernel_subst _ _ I G _ _ _ wI di d1).
Qed.
Lemma sub_first (t : Tm name) l l' : tm_in (length l) t = true -> subst_tm t (list_sub (l ++ l')) = subst_tm t (list_sub l).
Proof.
  intros h. unfold list_sub at 1. rewrite fold_left_app. fold (list_sub l). assert (g : forall l' s, sub_len s >= length l -> subst_tm t (fold_left sub_extend l' s) = subst_tm t s).
  { clear -h. induction l' as [|a l' IH]; intros s w; [reflexivity|]. cbn [fold_left]. rewrite IH by (cbn; lia). apply (proj1 (proj2 unused)). refine (proj1 (proj2 (in_more (length l) _ _)) t h). lia. }
  apply g. rewrite list_sub_len. lia.
Qed.
(* equal factorisations give equal maps into L *)
Definition phZ x := subst_tm lftb (list_sub (Row 0 22 ++ [x])).
(* induction over a closed context, with everything but the value checked by computation *)
Lemma fla (l : list (Ty name)) A : ctx_of (l ++ [A]) = extend (ctx_of l) A. Proof. unfold ctx_of. now rewrite fold_left_app. Qed.
Lemma J_closed (P : list (Ty name)) B a zs A d : closed_ok (ctx_of (P ++ [B])) = true -> closed_ok (ctx_of ((P ++ [B; eqv B a (v (length P))] ++ zs) ++ [A])) = true ->
  ctm (ctx_of P) a B = true -> ctm (jB P B a zs) d (jA P B a zs A) = true -> last_gaps B = true -> last_gaps A = true -> is_star A = false ->
  list_sub (Row 0 (len (jD P B a zs))) = ids (len (jD P B a zs)) -> {t : Tm name & ok_tm name T (jD P B a zs) t A}.
Proof.
  intros h1 h2 h3 h4 g1 g2 g3 e. apply closed_sound in h1. apply closed_sound in h2. rewrite fla in h1, h2. inversion h1; subst. inversion h2; subst.
  assert (o : ok_sub name T (jD P B a zs) (list_sub (Row 0 (len (jD P B a zs)))) (jD P B a zs)) by (rewrite e; now apply ids_into).
  destruct (J_later P B a zs A d X X0 (ctm_sound _ _ _ h3) g1 X1 g3 X2 g2 (ctm_sound _ _ _ h4) _ _ o) as [t h].
  exists t. rewrite e, (proj1 (subst_ids _)) in h. exact h.
Qed.
Lemma J_with (P : list (Ty name)) B a zs A : closed_ok (ctx_of (P ++ [B])) = true -> closed_ok (ctx_of ((P ++ [B; eqv B a (v (length P))] ++ zs) ++ [A])) = true ->
  ctm (ctx_of P) a B = true -> last_gaps B = true -> last_gaps A = true -> is_star A = false ->
  list_sub (Row 0 (len (jD P B a zs))) = ids (len (jD P B a zs)) -> {d : Tm name & ok_tm name T (jB P B a zs) d (jA P B a zs A)} -> {t : Tm name & ok_tm name T (jD P B a zs) t A}.
Proof.
  intros h1 h2 h3 g1 g2 g3 e [d h4]. apply closed_sound in h1. apply closed_sound in h2. rewrite fla in h1, h2. inversion h1; subst. inversion h2; subst.
  assert (o : ok_sub name T (jD P B a zs) (list_sub (Row 0 (len (jD P B a zs)))) (jD P B a zs)) by (rewrite e; now apply ids_into).
  destruct (J_later P B a zs A d X X0 (ctm_sound _ _ _ h3) g1 X1 g3 X2 g2 h4 _ _ o) as [t h].
  exists t. rewrite e, (proj1 (subst_ids _)) in h. exact h.
Qed.
Lemma cong_L : {t : Tm name & ok_tm name T (jD (Z4l) (nth 22 Z4l star) (v 22) []) t (eqv (hom (v 19) Lb) lftb (phZ (v 23)))}.
Proof. apply (J_closed _ _ _ _ _ (refl_ n_cell (hom (v 19) Lb) lftb)); [vmc|vmc|vmc|vmc|vmr|vmr|vmr|vmr]. Qed.
Definition Fb := ph fcw. Lemma Fb_ok : ok_tm name T EX Fb (hom (v 19) Lb). Proof. exact (ph_ok _ fcw_ok). Qed.
(* the map back from R to L *)
Definition psb := subst_tm Fb (list_sub (Row 0 19 ++ Rall)).
Lemma Rall_ok : ok_sub name T G0c (list_sub (Row 0 19 ++ Rall)) EX. Proof. unfold EX; apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma Lall_ok : ok_sub name T G0c (list_sub (Row 0 19 ++ Lall)) Z4. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma psb_ok : ok_tm name T G0c psb (hom Rb Lb). Proof. refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok Rall_ok Fb_ok) _). vmr. Qed.
Lemma psb_fix l : firstn 19 l = Row 0 19 -> subst_tm psb (list_sub l) = psb.
Proof.
  intros e. unfold psb. rewrite tm_list by exact (tm_scope name T _ _ _ Fb_ok). f_equal. f_equal. rewrite <- (firstn_skipn 19 l), e. generalize (skipn 19 l). intros l'.
  assert (q : forall t, In t (Row 0 19 ++ Rall) -> tm_in 19 t = true) by (apply forallb_forall; vmc).
  rewrite <- (map_id (Row 0 19 ++ Rall)) at 2. apply map_ext_in. intros t h. apply q in h.
  assert (x : list_sub (Row 0 19 ++ l') = fold_left sub_extend l' (ids 19)) by (unfold list_sub; rewrite fold_left_app; reflexivity). rewrite x. clear x.
  assert (g : forall l' s, sub_len s >= 19 -> subst_tm t (fold_left sub_extend l' s) = subst_tm t s).
  { clear -h. induction l' as [|a l' IH]; intros s w; [reflexivity|]. cbn [fold_left]. rewrite IH by (cbn; lia). apply (proj1 (proj2 unused)). refine (proj1 (proj2 (in_more _ _ _)) t h). lia. }
  rewrite g by (rewrite ids_len; lia). exact (proj1 (proj2 (subst_ids 19)) t).
Qed.
Definition sN4 := Row 0 19 ++ cE ++ Rall ++ last_lifts n_st 7 cocart_sig gRb cE.
Lemma sN4_ok : ok_sub name T Z4 (list_sub sN4) NX. Proof. rewrite NX_is; apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* χ ; back ≡ 1 *)
Theorem chi_back : {t : Tm name & ok_tm name T G0c t (eqv (hom Lb Lb) (comp Lb Rb chb Lb psb) (unit_ star Lb))}.
Proof.
  destruct (natural_any Fb Fb_ok _ _ sN4_ok) as [n hn].
  assert (e1 : subst_ty (nC (subst_tm Fb (list_sub Tl)) Fb) (list_sub sN4) = eqv (hom (v 19) Lb) (comp (v 19) Rb (toRb cE) Lb psb) (phZ w1)).
  { pose proof (tm_scope name T _ _ _ Fb_ok) as q. pose proof (tm_scope name T _ _ _ fcw_ok) as q'.
    transitivity (eqv (hom (v 19) Lb) (comp (v 19) Rb (toRb cE) Lb (subst_tm (subst_tm Fb (list_sub Tl)) (list_sub sN4))) (subst_tm Fb (list_sub sN4))); [clear; generalize (subst_tm Fb (list_sub Tl)) Fb; intros; vmr|].
    f_equal; [f_equal|].
    - rewrite tm_list by exact q. unfold psb. apply (f_equal (fun l => subst_tm Fb (list_sub l))). clear. vmr.
    - unfold Fb, ph, phZ. rewrite tm_list by exact (tm_scope name T _ _ _ (snd Z4_ok)). apply (f_equal (fun l => subst_tm lftb (list_sub l))). rewrite map_app. cbn [map]. f_equal. f_equal. unfold w1, sN4. rewrite app_assoc. apply sub_first. exact q'. }
  rewrite e1 in hn. destruct w1_same as [t ht]. destruct cong_L as [c hc].
  assert (dW : ok_tm name T Z4 w1 (nth 22 Z4l star)) by (refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok cE_ok fcw_ok) _); clear; vmr).
  assert (dc : ok_tm name T Z4 (subst_tm c (list_sub ((Row 0 23 ++ [w1]) ++ [t]))) (eqv (hom (v 19) Lb) lftb (phZ w1))).
  { assert (o : ok_sub name T Z4 (list_sub (Row 0 23)) (ctx_of Z4l)) by (clear; apply (args_known _ _ []); [vmc|exact tt]).
    assert (o2 : ok_sub name T Z4 (list_sub ((Row 0 23 ++ [w1]) ++ [t])) (jD Z4l (nth 22 Z4l star) (v 22) [])).
    { change (jD Z4l (nth 22 Z4l star) (v 22) []) with (extend (extend (ctx_of Z4l) (nth 22 Z4l star)) (eqv (nth 22 Z4l star) (v 22) (v 23))).
      refine (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ o dW _) ht _); [clear; vmr|clear; generalize w1; intros; vmr]. }
    refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ _ o2 hc) _); [apply closed_sound; vmc|]. clear. generalize w1; intros; vmr. }
  assert (b1 : ok_tm name T Z4 (v 19) star * ok_tm name T Z4 Lb star * ok_tm name T Z4 lftb (hom (v 19) Lb)) by (clear; repeat split; apply ctm_sound; vmc).
  pose proof (typed_type name T _ _ _ (fst Z4_ok) hn) as th. pose proof (typed_type name T _ _ _ (fst Z4_ok) dc) as tc. inversion th; subst. inversion tc; subst.
  destruct (trs' _ _ _ _ _ _ _ _ (fst (fst b1)) (snd (fst b1)) X0 X1 X3 hn dc) as [k hk]. clear -hk.
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ (fst Z4_ok) Lall_ok hk) as h.
  assert (e : subst_ty (eqv (hom (v 19) Lb) (comp (v 19) Rb (toRb cE) Lb psb) lftb) (list_sub (Row 0 19 ++ Lall)) = eqv (hom Lb Lb) (comp Lb Rb chb Lb psb) (toLb Lall)).
  { transitivity (eqv (hom Lb Lb) (comp Lb Rb chb Lb (subst_tm psb (list_sub (Row 0 19 ++ Lall)))) (toLb Lall)); [generalize psb; clear; intros; vmr|]. now rewrite (psb_fix (Row 0 19 ++ Lall) eq_refl). }
  rewrite e in h. pose proof base_ok as [[w c] _].
  assert (u : ok_tm name T G0c (last_unit n_st n_cell Kernel.bare_same Kernel.multimap 3 out_sig gLb) (eqv (hom Lb Lb) (toLb Lall) (unit_ star Lb))) by (apply ctm_sound; vmc).
  assert (l : ok_tm name T G0c Lb star) by (apply ctm_sound; vmc).
  pose proof (typed_type name T _ _ _ w h) as th. pose proof (typed_type name T _ _ _ w u) as tu. inversion th; subst. inversion tu; subst.
  exact (trs _ _ _ _ _ _ _ _ l l X0 X3 X4 h u).
Qed.
Definition rr1 := Row 0 19 ++ map v [19; 20; 21; 23; 25; 27; 22; 24; 26; 28]. Definition U1 i := subst_ty (nth i UPl star) (list_sub rr1).
Definition m0 := nth 3 cE (v 0). Definition k0 := nth 4 cE (v 0). Definition r0 := nth 5 cE (v 0).
Definition HR := hom (v 19) Rb. Definition Rl m k r := toRb [v 19; v 20; v 21; m; k; r].
Definition zs1 := [U1 23; U1 27; U1 24; U1 28].
Definition rfR' := under Drf (match Brf with eqv A x y => eqv A x y | A => A end) (chi_r n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (RR rfa) [v 19; jP; tx 6; tx 7; l1t; v 21; v 22; v 3; tm jdn].
Definition Br0 := match TR with eqv B _ _ => B | _ => star end. Definition ra := match TR with eqv _ x _ => x | _ => v 0 end.
Lemma st0 : {t : Tm name & ok_tm name T (jD Z4l Br0 r0 []) t (eqv HR (toRb cE) (Rl m0 k0 (v 23)))}.
Proof. apply (J_closed _ _ _ _ _ (refl_ n_cell HR (toRb cE))); [vmc|vmc|vmc|vmc|vmr|vmr|vmr|vmr]. Qed.
Lemma st1 : {t : Tm name & ok_tm name T Z4 t (eqv HR (toRb cE) (Rl m0 k0 ra))}.
Proof.
  destruct st0 as [t h]. assert (o : ok_sub name T Z4 (list_sub (Row 0 23 ++ [ra; rfR'])) (jD Z4l Br0 r0 [])) by (apply (args_known _ _ []); [vmc|exact tt]).
  exists (sub_ t (Row 0 23 ++ [ra; rfR'])). refine (puts _ _ _ _ _ _ _ o h _); [apply closed_sound; vmc|vmr].
Qed.
Lemma st2 : {t : Tm name & ok_tm name T (jD Z4l Br0 ra []) t (eqv HR (toRb cE) (Rl m0 k0 (v 23)))}.
Proof. apply J_with; [vmc|vmc|vmc|vmr|vmr|vmr|vmr|]. destruct st1 as [d h]. exists d. refine (ok_eq _ _ _ _ h _). vmr. Qed.
Definition Bk0 := match TK with eqv B _ _ => B | _ => star end.
(* m = m₀; 15 k, 16 κ, 17 r, 18 ρ *)
Definition rr2 := Row 0 19 ++ [v 19; v 20; v 21; m0; v 23; v 25; v 22; rfM; v 24; v 26]. Definition U2 i := subst_ty (nth i UPl star) (list_sub rr2).
Lemma st3 : {t : Tm name & ok_tm name T (jD Z4l Bk0 k0 [U2 24; U2 28]) t (eqv HR (toRb cE) (Rl m0 (v 23) (v 25)))}.
Proof.
  apply J_with; [vmc|vmc|vmc|vmr|vmr|vmr|vmr|]. destruct st2 as [d h]. exists d.
  assert (e : jB Z4l Bk0 k0 [U2 24; U2 28] = jD Z4l Br0 ra []) by vmr. rewrite e. refine (ok_eq _ _ _ _ h _). vmr.
Qed.
Definition Bm0 := match TM with eqv B _ _ => B | _ => star end.
Lemma st4 : {t : Tm name & ok_tm name T (jD Z4l Bm0 m0 zs1) t (eqv HR (toRb cE) (Rl (v 23) (v 25) (v 27)))}.
Proof.
  apply J_with; [vmc|vmc|vmc|vmr|vmr|vmr|vmr|]. destruct st3 as [d h]. exists d.
  assert (e : jB Z4l Bm0 m0 zs1 = jD Z4l Bk0 k0 [U2 24; U2 28]) by vmr. rewrite e. refine (ok_eq _ _ _ _ h _). vmr.
Qed.
(* over the problem and a factorisation: [the problem that w gives] ≡ [the problem] *)
Definition V1 := ctx_of (firstn 29 UPl).
Definition cEw w := subst_tm (toRb cE) (list_sub (Row 0 22 ++ [w])).
Lemma st5 : {t : Tm name & ok_tm name T V1 t (eqv HR (cEw (v 25)) (toRb (Row 19 6)))}.
Proof.
  destruct st4 as [t h]. set (l := Row 0 22 ++ map v [25; 22; 26; 23; 27; 24; 28]).
  assert (o : ok_sub name T V1 (list_sub l) (jD Z4l Bm0 m0 zs1)) by (apply (args_known _ _ []); [vmc|exact tt]).
  exists (sub_ t l). refine (puts _ _ _ _ _ _ _ o h _); [apply closed_sound; vmc|vmr].
Qed.
Definition wR := subst_tm fcw (list_sub (Row 0 19 ++ Rall)). Definition sR4 := Row 0 19 ++ firstn 3 Rall ++ [wR].
Lemma sR4_ok : ok_sub name T G0c (list_sub sR4) Z4.
Proof.
  assert (o : ok_sub name T G0c (list_sub (Row 0 19 ++ firstn 3 Rall)) (ctx_of (firstn 22 Z4l))) by (apply (args_known _ _ []); [vmc|exact tt]).
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok Rall_ok fcw_ok) as h. fold wR in h. unfold sR4. rewrite app_assoc. change Z4 with (extend (ctx_of (firstn 22 Z4l)) (nth 22 Z4l star)). refine (more_ok _ _ _ _ _ _ o h _). clear. vmr.
Qed.
Lemma psb_lift : subst_tm lftb (list_sub sR4) = psb.
Proof.
  unfold psb, Fb, ph. rewrite tm_list by exact (tm_scope name T _ _ _ (snd Z4_ok)). apply (f_equal (fun l => subst_tm lftb (list_sub l))). rewrite map_app. cbn [map]. unfold sR4, wR. rewrite app_assoc. f_equal.
Qed.
Lemma back1 : {t : Tm name & ok_tm name T EX t (eqv HR (cEw fcw) (toRb (Row 19 6)))}.
Proof.
  unfold fcw. destruct factorisation as [w [m [k [r [[[h1 h2] h3] h4]]]]]. cbn [projT1]. destruct st5 as [t h].
  assert (o : ok_sub name T EX (list_sub (Row 0 25)) EX) by (clear; unfold EX; apply (args_known _ _ []); [vmc|exact tt]).
  assert (z : ok_sub name T EX (list_sub ((((Row 0 25 ++ [w]) ++ [m]) ++ [k]) ++ [r])) V1).
  { change V1 with (extend (extend (extend (extend EX (nth 25 UPl star)) (nth 26 UPl star)) (nth 27 UPl star)) (nth 28 UPl star)).
    refine (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ o h1 _) h2 _) h3 _) h4 _); clear; vmr. }
  exists (sub_ t ((((Row 0 25 ++ [w]) ++ [m]) ++ [k]) ++ [r])). refine (puts _ _ _ _ _ _ _ z h _); [apply closed_sound; vmc|clear; vmr].
Qed.
(* back ; χ ≡ 1 *)
Theorem back_chi : {t : Tm name & ok_tm name T G0c t (eqv (hom Rb Rb) (comp Rb Lb psb Rb chb) (unit_ star Rb))}.
Proof.
  destruct back1 as [t h]. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ EX_ok Rall_ok h) as h2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ (fst Z4_ok) sR4_ok lch_ok) as h1. pose proof base_ok as [[w c] _].
  assert (e1 : subst_ty (eqv (hom (v 19) Rb) (comp (v 19) Lb lftb Rb chb) (toRb (chE gen4))) (list_sub sR4) = eqv (hom Rb Rb) (comp Rb Lb psb Rb chb) (subst_tm (toRb cE) (list_sub sR4))).
  { rewrite <- psb_lift. unfold sR4. generalize wR. clear. intros. vmr. }
  assert (e2 : subst_ty (eqv HR (cEw fcw) (toRb (Row 19 6))) (list_sub (Row 0 19 ++ Rall)) = eqv (hom Rb Rb) (subst_tm (toRb cE) (list_sub sR4)) (toRb Rall)).
  { unfold sR4, wR. generalize fcw. clear. intros. vmr. }
  rewrite e1 in h1. rewrite e2 in h2.
  assert (u : ok_tm name T G0c (last_unit n_st n_cell Kernel.bare_same Kernel.multimap 7 cocart_sig gRb) (eqv (hom Rb Rb) (toRb Rall) (unit_ star Rb))) by (apply ctm_sound; vmc).
  assert (l : ok_tm name T G0c Rb star) by (apply ctm_sound; vmc).
  pose proof (typed_type name T _ _ _ w h1) as t1. pose proof (typed_type name T _ _ _ w h2) as t2. pose proof (typed_type name T _ _ _ w u) as tu. clear -t1 t2 tu h1 h2 u l. inversion t1; subst. inversion t2; subst. inversion tu; subst.
  destruct (trs _ _ _ _ _ _ _ _ l l X3 X4 X7 h2 u) as [q hq]. exact (trs _ _ _ _ _ _ _ _ l l X0 X1 X7 h1 hq).
Qed.
(* λ is cocartesian for the base change when λ ▹ up is cocartesian for p *)
Theorem cocartesian_over : {d : Tm name & {a : Tm name & (ok_tm name T G0c d (cocart1 n_st jP (v 3) (tm jdn) (v 5) (v 6) (v 7) (v 8)) * ok_tm name T G0c a (cocart2 n_st n_cell jP (v 3) (tm jdn) (v 5) (v 6) (v 7) (v 8) d))%type}}.
Proof.
  destruct chi_back as [l hl]. destruct back_chi as [r hr]. pose proof base_ok as [[w c] _].
  assert (a : ok_tm name T G0c Lb star * ok_tm name T G0c Rb star) by (clear; split; apply ctm_sound; vmc).
  destruct (inverse_ok _ _ _ _ _ _ _ (fst a) (snd a) c psb_ok hr hl) as [x y]. rewrite chb_is in y at 2. eexists. eexists. split; [exact x|exact y].
Qed.
