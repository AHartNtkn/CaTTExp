(* Uniqueness: two arrows of the base change with the same components are equal (`same_arrows` in SameArrows.v). *)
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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.TwoArrowsA Core.BaseChange.Cylinder2L.
From CaTTExp Require Import Core.BaseChange.Cylinder2F.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= first [veq | vm_compute; reflexivity].
(* FC over AL, at the arrow a *)
Definition dyp s i := pf (ld_ ps5 s i).
Definition aAG a f1 f2 a1 b1 c1 a2 b2 c2 := Row 0 10 ++ [D5; tm (n5 0); tm (n5 1); j5 a; dEE; dXX; dSS; f1; f2; dyp dsE 0; dyp dsE 1; lcdc a ps5 dsE; dyp dsX 0; dyp dsX 1; lcdc a ps5 dsX; dyp dsS 0; dyp dsS 1; lcdc a ps5 dsS; v 10; a1; b1; c1; a2; b2; c2].
Definition azA a f1 f2 k := typ FC k (aAG a f1 f2 vo vo vo vo vo vo).
Definition azC1 a f1 f2 x y := typ FC 31 (aAG a f1 f2 x y vo vo vo vo). Definition azC2 a f1 f2 x y := typ FC 34 (aAG a f1 f2 vo vo vo x y vo).
Section A.
Variable a : nat. Hypothesis ha : a < 2.
Ltac two := destruct a as [|[|?]]; [| |exfalso; lia].
Lemma aAG_ok f1 f2 a1 b1 c1 a2 b2 c2 : ok_tm name T AL f1 (eq_ty (dq1_ f1)) -> ok_tm name T AL f2 (eq_ty (dq2_ f2)) -> ok_tm name T AL a1 (azA a f1 f2 29) -> ok_tm name T AL b1 (azA a f1 f2 30) -> ok_tm name T AL c1 (azC1 a f1 f2 a1 b1) ->
  ok_tm name T AL a2 (azA a f1 f2 32) -> ok_tm name T AL b2 (azA a f1 f2 33) -> ok_tm name T AL c2 (azC2 a f1 f2 a2 b2) -> ok_sub name T AL (list_sub (aAG a f1 f2 a1 b1 c1 a2 b2 c2)) FC.
Proof.
  intros d1 d2 x1 y1 z1 x2 y2 z2. apply (args_known _ _ [17; 18; 29; 30; 31; 32; 33; 34]); [two; vmr|].
  refine (ok_eq _ _ _ _ d1 _, (ok_eq _ _ _ _ d2 _, (ok_eq _ _ _ _ x1 _, (ok_eq _ _ _ _ y1 _, (ok_eq _ _ _ _ z1 _, (ok_eq _ _ _ _ x2 _, (ok_eq _ _ _ _ y2 _, (ok_eq _ _ _ _ z2 _, tt)))))))); clear - ha; two; vmr.
Qed.
Lemma x1a t : ok_tm name T MD t (lsa (zyf a) (zyR4 a)) -> ok_tm name T AL (sub_ t argD1) (azA a dF1 dF2 29). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MD_ok D1a_ok d eq_refl) _). clear d. two; vmr. Qed.
Lemma x1b t : ok_tm name T MD t (lsb (zyf a) (zyR4 a)) -> ok_tm name T AL (sub_ t argD1) (azA a dF1 dF2 30). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MD_ok D1a_ok d eq_refl) _). clear d. two; vmr. Qed.
Lemma x1c x y t : ok_tm name T MD t (lsw (zyf a) (zyR4 a) x y) -> ok_tm name T AL (sub_ t argD1) (azC1 a dF1 dF2 (sub_ x argD1) (sub_ y argD1)). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MD_ok D1a_ok d eq_refl) _). clear d. two; vmr. Qed.
Lemma x2a t : ok_tm name T MD t (lsa (zyf a) (zyR4 a)) -> ok_tm name T AL (sub_ t argD2) (azA a dF1 dF2 32). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MD_ok D2a_ok d eq_refl) _). clear d. two; vmr. Qed.
Lemma x2b t : ok_tm name T MD t (lsb (zyf a) (zyR4 a)) -> ok_tm name T AL (sub_ t argD2) (azA a dF1 dF2 33). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MD_ok D2a_ok d eq_refl) _). clear d. two; vmr. Qed.
Lemma x2c x y t : ok_tm name T MD t (lsw (zyf a) (zyR4 a) x y) -> ok_tm name T AL (sub_ t argD2) (azC2 a dF1 dF2 (sub_ x argD2) (sub_ y argD2)). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MD_ok D2a_ok d eq_refl) _). clear d. two; vmr. Qed.
End A.
Definition aAGc a := aAG a dF1 dF2 (sub_ (fst3 (cyd_ladder a)) argD1) (sub_ (snd3 (cyd_ladder a)) argD1) (sub_ (snd (cyd_ladder a)) argD1) (sub_ (fst3 (cyd_ladder a)) argD2) (sub_ (snd3 (cyd_ladder a)) argD2) (sub_ (snd (cyd_ladder a)) argD2).
Lemma cyd3 a : a < 2 -> ok_tm name T MD (fst3 (cyd_ladder a)) (lsa (zyf a) (zyR4 a)) * ok_tm name T MD (snd3 (cyd_ladder a)) (lsb (zyf a) (zyR4 a)) * ok_tm name T MD (snd (cyd_ladder a)) (lsw (zyf a) (zyR4 a) (fst3 (cyd_ladder a)) (snd3 (cyd_ladder a))).
Proof. intros h. pose proof (cyd_ladder_ok a h) as d. unfold fst3, snd3. destruct (cyd_ladder a) as [[x y] z]. exact d. Qed.
Lemma aAGc_ok a : a < 2 -> ok_sub name T AL (list_sub (aAGc a)) FC.
Proof.
  intros h. destruct (cyd3 a h) as [[x y] z]. unfold aAGc.
  exact (aAG_ok a h _ _ _ _ _ _ _ _ dF1_ok dF2_ok (x1a a h _ x) (x1b a h _ y) (x1c a h _ _ _ z) (x2a a h _ x) (x2b a h _ y) (x2c a h _ _ _ z)).
Qed.
(* what C2 is along the arrow a, over AL *)
Definition zoD a := lp (tn (las (jw a) (mp D5 (v 0) dEE) dp)) [lpo (ldD a dsE (v 8)) dp; lp (tn (AK' 10)) [tn (lpo (ldD a dsX (v 9)) di); las (jw a) (mp D5 (v 3) dXX) di]].
Definition fR0 := lp (tn e0_) [e1_; fM].
Lemma toD a (ha : a < 2) f1 f2 a1 b1 c1 a2 b2 c2 x y : let s := list_sub (aAG a f1 f2 a1 b1 c1 a2 b2 c2) in
  subst_ty (lsa flC fR0) s = lsa (liv (jw a) (C2_ f1 f2)) (zoD a) /\ subst_ty (lsb flC fR0) s = lsb (liv (jw a) (C2_ f1 f2)) (zoD a) /\ subst_ty (lsw flC fR0 x y) s = lsw (liv (jw a) (C2_ f1 f2)) (zoD a) (subst_tm x s) (subst_tm y s).
Proof. intros s. unfold s. destruct a as [|[|?]]; [| |exfalso; lia]; repeat split; vmr. Qed.
Definition C2 := C2_ dF1 dF2.
Definition xD a := q3t (fun t => sub_ t (aAGc a)) x3.
Lemma xD_as a (ha : a < 2) (q : trip) : tok FC flC fR0 q -> tok AL (liv (jw a) C2) (zoD a) (q3t (fun t => sub_ t (aAGc a)) q).
Proof.
  destruct q as [[x y] c]. intros [[da db] dc]. unfold aAGc in *. pose proof (aAGc_ok a ha) as w. unfold aAGc in w.
  destruct (toD a ha dF1 dF2 (sub_ (fst3 (cyd_ladder a)) argD1) (sub_ (snd3 (cyd_ladder a)) argD1) (sub_ (snd (cyd_ladder a)) argD1) (sub_ (fst3 (cyd_ladder a)) argD2) (sub_ (snd3 (cyd_ladder a)) argD2) (sub_ (snd (cyd_ladder a)) argD2) x y) as [p1 [p2 p3]].
  exact (puts _ _ _ _ _ _ FC_ok w da p1, puts _ _ _ _ _ _ FC_ok w db p2, puts _ _ _ _ _ _ FC_ok w dc p3).
Qed.
Theorem xD_ok a : a < 2 -> tok AL (liv (jw a) C2) (zoD a) (xD a). Proof. intros h. exact (xD_as a h x3 x3_ok). Qed.
Lemma C2_ty : ok_tm name T AL (pf C2) (eq_ty C2).
Proof. pose proof dF1_ok as h1. pose proof dF2_ok as h2. unfold C2. generalize dependent dF1. intros f1 h1. generalize dependent dF2. intros f2 h2.
  assert (w : ok_ctx name T (extend (extend AL (eq_ty (dq1_ (v 0)))) (eq_ty (dq2_ (v 0))))) by (apply closed_sound; vmc).
  assert (c : ok_tm name T (extend (extend AL (eq_ty (dq1_ (v 0)))) (eq_ty (dq2_ (v 0)))) (pf (C2_ (v 11) (v 12))) (eq_ty (C2_ (v 11) (v 12)))) by (apply ctm_sound; vmc).
  refine (puts _ _ (Row 0 11 ++ [f1; f2]) _ _ _ w _ c _); [|vmr]. apply (args_known _ _ [11; 12]); [vmc|]. exact (ok_eq _ _ _ _ h1 ltac:(vmr), (ok_eq _ _ _ _ h2 ltac:(vmr), tt)).
Qed.
