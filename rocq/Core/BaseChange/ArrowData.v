(* An arrow a → b into the base change P from its components α (in E), β (in X) and κ (over S), and its components computed. *)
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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowInto Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
(* The arrow and all that is known about it, from F1 : hE ; p ≡ T and F2 : hY ; i ≡ T.
   0-4 E S p X i; 5 W, 6 a, 7 b, 8 α, 9 β, 10 V, 11 s, 12 t, 13 i, 14 hE, 15 hY, 16 T, 17 F1, 18 F2, 19-21 hE along s, t, i, 22-24 hY, 25-27 T, 28 κ,
   29-31 the ladder of F1, 32-34 the one of F2 *)
Definition fT := mpv 10 1 16. Definition fF1' : eq_ (K := name) := eqn (v 10) (v 1) (tm (cmp bhE dp)) (v 16) (v 17). Definition fF2' : eq_ (K := name) := eqn (v 10) (v 1) (tm (cmp bhY di)) (v 16) (v 18).
Definition fe k a b x y : eq_ (K := name) := eqn (v 5) (v a) (tm (cmp (bg k) (mp (v 10) (v a) (v b)))) x (v y).
Definition fpS k := cmp (cmp (bz k) jup) dp.
Definition flE := lde (v 5) (v 0) (ai (wh oi bhE)) (v 8) (fe 0 0 14 (tm (cmp (bz 0) jup)) 19) (fe 1 0 14 (tm (cmp (bz 1) jup)) 20) (v 21).
Definition flY := lde (v 5) (v 3) (ai (wh oi bhY)) (v 9) (fe 0 3 15 (tm (cmp (bz 0) jdn)) 22) (fe 1 3 15 (tm (cmp (bz 1) jdn)) 23) (v 24).
Definition flT := lde (v 5) (v 1) (ai (wh oi fT)) (ai (wh oal dp)) (fe 0 1 16 (tm (fpS 0)) 25) (fe 1 1 16 (tm (fpS 1)) 26) (v 27).
Definition fK := lde (v 5) (v 1) (ai (wh obe di)) (ai (wh oal dp)) (turn (mce (bz 0))) (turn (mce (bz 1))) (v 28).
Definition fK1 := let i := wh oal dp in lde (v 5) (v 1) (ai i) (ai i) (grf (a_s i)) (grf (a_t i)) (under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3] (cl 0 1 2 3) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 2) (refl_ n_cell (ob 0 1) (v 2)) (v 3) (refl_ n_cell (ob 0 1) (v 3))) (v 4) [v 5; v 1; as_ i; at_ i; ai i]).
Definition fR1 := lpath (ltrn (las oi bhE dp)) [lpo flE dp; fK1; ltrn flT]. Definition fR2 := lpath (ltrn (las oi bhY di)) [lpo flY di; fK; ltrn flT].
Definition FCl : list (Ty name) := firstn 16 BMl ++ [ob 10 1; eq_ty fF1'; eq_ty fF2'; eq_ty (ls flE); eq_ty (lt_ flE); lty flE; eq_ty (ls flY); eq_ty (lt_ flY); lty flY; eq_ty (ls flT); eq_ty (lt_ flT); lty flT; lty fK;
  lsa (liv oi fF1') fR1; lsb (liv oi fF1') fR1; lsw (liv oi fF1') fR1 (v 29) (v 30); lsa (liv oi fF2') fR2; lsb (liv oi fF2') fR2; lsw (liv oi fF2') fR2 (v 32) (v 33)].
Definition FC := ctx_of FCl.
Definition fCe := path fF1' [turn fF2'].
(* x carried along refl and refl, against y⁻¹ · y *)
Definition rfl0 := let i := vaw 0 1 5 7 9 in lde (v 0) (v 1) (v 9) (v 9) (grf (a_s i)) (grf (a_t i)) (under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3] (cl 0 1 2 3) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 2) (refl_ n_cell (ob 0 1) (v 2)) (v 3) (refl_ n_cell (ob 0 1) (v 3))) (v 4) [v 0; v 1; v 5; v 7; v 9]).
Definition rrf (y : led) := lrel (firstn 11 Dth) [6] [8] [10] rfl0 (lthn (ltrn (gl2 0)) (gl2 0)) (xa y).
Definition lrf (x : led) : trip := lrel (firstn 11 Dth) [] [] [] (gl2 0) (gl2 0) (xa x).
Definition lp := lpath. Definition tn := ltrn.
Definition e0_ := las oi bhE dp.
Definition e1_ := lpo flE dp.
Definition e2_ := ltrn fK.
Definition e3_ := ltrn (lpo flY di).
Definition e4_ := las oi bhY di.
Definition e5_ := ltrn flT.
Definition fM := lp e2_ [e3_; e4_].
Definition fl1 := liv oi fF1'. Definition fl2 := liv oi fF2'. Definition fl2t := liv oi (turn fF2'). Definition flC := liv oi fCe.
Definition Ky := lpo flY di.
Definition kt0 : trip := rrf e1_.
Lemma t0 : tok FC (fK1) (lthn (ltrn e1_) e1_) kt0. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition kt1 : trip := (v 29, v 30, v 31).
Lemma t1 : tok FC (fl1) (lp (ltrn e0_) [e1_; fK1; e5_]) kt1. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition kt2 : trip := r11 fK.
Lemma t2 : tok FC (fK) (ltrn e2_) kt2. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition kt3 : trip := r11 Ky.
Lemma t3 : tok FC (Ky) (ltrn e3_) kt3. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition kt4 : trip := (v 32, v 33, v 34).
Lemma t4 : tok FC (fl2) (lp (ltrn e4_) [Ky; fK; e5_]) kt4. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition kt5 : trip := r4_ oi fF2'.
Lemma t5 : tok FC (fl2t) (ltrn fl2) kt5. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition kt6 : trip := r3 oi [fF1'; turn fF2'].
Lemma t6 : tok FC (flC) (lthn fl1 fl2t) kt6. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition ktM : trip := lrf fM.
Lemma tM : tok FC (fM) (lp e2_ [e3_; e4_]) ktM. Proof. repeat split; apply ctm_sound; vmc. Qed.
Ltac known_ l := match l with (?a, ?r) => let x := fresh in let y := fresh in let z := fresh in destruct a as [[x y] z]; refine (ok_as _ _ _ _ x _, (ok_as _ _ _ _ y _, (ok_as _ _ _ _ z _, _))); [vmc|vmc|vmc|known_ r] | tt => exact tt end.
Definition x1' (q0_ q1_ : trip) := stp [(0, e0_); (0, e1_); (2, e5_)]
  [mk 2 2 fK1 (fun g s => lthn (ltrn (g 1)) (g 1)) q0_; mk 1 3 fl1 (fun g s => lp (tn (g 0)) [g 1; s 0; g 2]) q1_]
  (fun g s => s 1) (fun g s => lp (tn (g 0)) [g 1; g 2]).
Lemma x1'_ok q0_ q1_ : tok FC fK1 (lthn (ltrn ((e1_))) ((e1_))) q0_ -> tok FC fl1 (lp (tn ((e0_))) [(e1_); (fK1); (e5_)]) q1_ -> tok FC (fl1) (lp (tn e0_) [e1_; e5_]) (x1' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold x1'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition x1 := x1' (kt0) (kt1).
Lemma x1_ok : tok FC (fl1) (lp (tn e0_) [e1_; e5_]) x1. Proof. exact (x1'_ok _ _ t0 t1). Qed.
Definition x2' (q0_ q1_ q2_ q3_ q4_ : trip) := stp [(0, e2_); (1, e3_); (2, e4_); (0, e5_)]
  [mk 0 3 fM (fun g s => lp (g 0) [g 1; g 2]) q0_; mk 1 0 fK (fun g s => tn (g 0)) q1_; mk 2 1 Ky (fun g s => tn (g 1)) q2_; mk 3 4 fl2 (fun g s => lp (tn (g 2)) [s 2; s 1; g 3]) q3_; mk 4 3 fl2t (fun g s => tn (s 3)) q4_]
  (fun g s => s 4) (fun g s => lthn (tn (g 3)) (s 0)).
Lemma x2'_ok q0_ q1_ q2_ q3_ q4_ : tok FC fM (lp ((e2_)) [(e3_); (e4_)]) q0_ -> tok FC fK (tn ((e2_))) q1_ -> tok FC Ky (tn ((e3_))) q2_ -> tok FC fl2 (lp (tn ((e4_))) [(Ky); (fK); (e5_)]) q3_ -> tok FC fl2t (tn ((fl2))) q4_ -> tok FC (fl2t) (lthn (tn e5_) fM) (x2' q0_ q1_ q2_ q3_ q4_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_ h4_. unfold x2'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, (h4_, tt)))))|vmr|vmr|vmr]. Qed.
Definition x2 := x2' (ktM) (kt2) (kt3) (kt4) (kt5).
Lemma x2_ok : tok FC (fl2t) (lthn (tn e5_) fM) x2. Proof. exact (x2'_ok _ _ _ _ _ tM t2 t3 t4 t5). Qed.
Definition x3' (q0_ q1_ q2_ : trip) := stp [(0, e0_); (0, e1_); (2, fM); (2, e5_)]
  [mk 1 4 fl1 (fun g s => lp (tn (g 0)) [g 1; g 3]) q0_; mk 4 3 fl2t (fun g s => lthn (tn (g 3)) (g 2)) q1_; mk 1 3 flC (fun g s => lthn (s 0) (s 1)) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 0)) [g 1; g 2]).
Lemma x3'_ok q0_ q1_ q2_ : tok FC fl1 (lp (tn ((e0_))) [(e1_); (e5_)]) q0_ -> tok FC fl2t (lthn (tn ((e5_))) ((fM))) q1_ -> tok FC flC (lthn ((fl1)) ((fl2t))) q2_ -> tok FC (flC) (lp (tn e0_) [e1_; fM]) (x3' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold x3'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition x3 := x3' (x1) (x2) (kt6).
Lemma x3_ok : tok FC (flC) (lp (tn e0_) [e1_; fM]) x3. Proof. exact (x3'_ok _ _ _ x1_ok x2_ok t6). Qed.
Definition x4' (q0_ q1_ q2_ q3_ : trip) := stp [(0, e0_); (0, e1_); (2, e2_); (3, e3_); (4, e4_)]
  [mk 2 5 fM (fun g s => lp (g 2) [g 3; g 4]) q0_; mk 1 5 flC (fun g s => lp (tn (g 0)) [g 1; s 0]) q1_; mk 3 2 fK (fun g s => tn (g 2)) q2_; mk 4 3 Ky (fun g s => tn (g 3)) q3_]
  (fun g s => s 2) (fun g s => lp (tn (s 3)) [g 4; tn (s 1); tn (g 0); g 1]).
Lemma x4'_ok q0_ q1_ q2_ q3_ : tok FC fM (lp ((e2_)) [(e3_); (e4_)]) q0_ -> tok FC flC (lp (tn ((e0_))) [(e1_); (fM)]) q1_ -> tok FC fK (tn ((e2_))) q2_ -> tok FC Ky (tn ((e3_))) q3_ -> tok FC (fK) (lp (tn Ky) [e4_; tn flC; tn e0_; e1_]) (x4' q0_ q1_ q2_ q3_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_. unfold x4'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, tt))))|vmr|vmr|vmr]. Qed.
Definition x4 := x4' (ktM) (x3) (kt2) (kt3).
Lemma x4_ok : tok FC (fK) (lp (tn Ky) [e4_; tn flC; tn e0_; e1_]) x4. Proof. exact (x4'_ok _ _ _ _ tM x3_ok t2 t3). Qed.
(* The data of BM, BX and OM from those of FC *)
Definition fgc k := [v 5; v 10; v 0; v 1; v 3; v (11 + k); v 14; v 2; v 15; v 4; v 16; v 17; v 18; tm (cmp (bz k) jup); v (19 + k); tm (cmp (bz k) jdn); v (22 + k); pf (mce (bz k)); v (25 + k); v (29 + k); v (32 + k)].
Lemma FC_ok : ok_ctx name T FC. Proof. apply closed_sound. vmc. Qed.
Lemma fgc_ok k : k < 2 -> ok_sub name T FC (list_sub (fgc k)) GC. Proof. intros h. destruct k as [|[|k]]; [| |lia]; (apply (args_known _ _ []); [vmc|exact tt]). Qed.
Definition fcg k := sub_ along_ (fgc k).
Definition fsL := [v 10; v 14; v 15; pf fCe].
Definition aFB a b := Row 0 16 ++ [pf fCe; lft 5 PS (Row 0 5) fsL; pf (lk 5 PS (Row 0 5) fsL 6 (v 0)); pf (lk 5 PS (Row 0 5) fsL 7 (v 3)); ls_ (Row 0 5) fsL; v 19; v 20; v 21; v 22; v 23; v 24; a; b].
Definition cgty k := typ BM (27 + k) (aFB vo vo).
Lemma fcg0_ok : ok_tm name T FC (fcg 0) (cgty 0). Proof. refine (put _ _ _ _ _ _ GC_ok (fgc_ok 0 _) along_ok _); [lia|vmc]. Qed.
Lemma fcg1_ok : ok_tm name T FC (fcg 1) (cgty 1). Proof. refine (put _ _ _ _ _ _ GC_ok (fgc_ok 1 _) along_ok _); [lia|vmc]. Qed.
Lemma aFB_ok a b : ok_tm name T FC a (cgty 0) -> ok_tm name T FC b (cgty 1) -> ok_sub name T FC (list_sub (aFB a b)) BM.
Proof.
  intros da db. apply (args_known _ _ [27; 28]); [vmc|].
  assert (e0 : typ BM 27 (aFB a b) = cgty 0) by (vm_compute; reflexivity). assert (e1 : typ BM 28 (aFB a b) = cgty 1) by (vm_compute; reflexivity).
  rewrite <- e0 in da. rewrite <- e1 in db. exact (da, (db, tt)).
Qed.
Definition aFBc := aFB (fcg 0) (fcg 1).
Lemma aFBc_ok : ok_sub name T FC (list_sub aFBc) BM. Proof. exact (aFB_ok _ _ fcg0_ok fcg1_ok). Qed.
Lemma BMc_ok : ok_ctx name T BM. Proof. exact BM_ok. Qed.
(* composites of substitutions *)
Lemma comp_ok G D E s r : ok_ctx name T D -> ok_ctx name T E -> ok_sub name T G s D -> ok_sub name T D r E -> ok_sub name T G (compose r s) E.
Proof. intros wD wE ds dr. exact (sub_subst name T D G s ds (ctx_scope name T D wD) r E dr (ctx_scope name T E wE)). Qed.
Definition sFX := compose (list_sub aBX) (list_sub aFBc).
Lemma sFX_ok : ok_sub name T FC sFX BX. Proof. exact (comp_ok _ _ _ _ _ BM_ok BX_ok aFBc_ok aBX_ok). Qed.
(* κ and the ladder of C before ξ0, ξ1 *)
Definition sh4 := list_sub (r29 ++ Row 33 6 ++ Row 29 4).
Definition sh4b := list_sub (r29 ++ Row 33 6 ++ Row 29 4).
Definition BM4l := BMl ++ map (fun k => subst_ty (nth (35 + k) OMl star) sh4) [0; 1; 2; 3]. Definition BM4 := ctx_of BM4l.
Definition OM2l := BM4l ++ map (fun k => subst_ty (nth (29 + k) OMl star) sh4) [0; 1; 2; 3; 4; 5]. Definition OM2 := ctx_of OM2l.
Lemma BM4_ok : ok_ctx name T BM4. Proof. apply closed_sound. vmc. Qed.
Lemma OM2_ok : ok_ctx name T OM2. Proof. apply closed_sound. vmc. Qed.
Lemma sh4_ok : ok_sub name T OM2 sh4 OM. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* over BM4 *)
Lemma BM4_ext : BM4 = extend (extend (extend (extend BM (nth 29 BM4l star)) (nth 30 BM4l star)) (nth 31 BM4l star)) (nth 32 BM4l star). Proof. vm_compute. reflexivity. Qed.
Lemma to4 t A : ok_tm name T BM t A -> ok_tm name T BM4 t A.
Proof.
  intros d. pose proof BM4_ok as w. rewrite BM4_ext in w |- *. pose proof (ctx_tail _ _ w) as w1. pose proof (ctx_tail _ _ w1) as w2. pose proof (ctx_tail _ _ w2) as w3. pose proof (ctx_tail _ _ w3) as w4.
  exact (weak1 _ _ _ _ w1 (weak1 _ _ _ _ w2 (weak1 _ _ _ _ w3 (weak1 _ _ _ _ w4 d)))).
Qed.
Definition fil2 x xu xd y yu yd := Row 0 33 ++ [x; xu; xd; y; yu; yd].
Lemma fil2_ok x xu xd y yu yd : ok_tm name T BM x ty29 -> ok_tm name T BM xu (ty30 x) -> ok_tm name T BM xd (ty31 x) -> ok_tm name T BM y ty32 -> ok_tm name T BM yu (ty33 y) -> ok_tm name T BM yd (ty34 y) ->
  ok_sub name T BM4 (list_sub (fil2 x xu xd y yu yd)) OM2.
Proof.
  intros a b c a' b' c'. apply to4 in a, b, c, a', b', c'. apply (args_known _ _ [33; 34; 35; 36; 37; 38]); [vmc|].
  assert (e29 : typ OM2 33 (fil2 x xu xd y yu yd) = ty29) by (vm_compute; reflexivity). assert (e32 : typ OM2 36 (fil2 x xu xd y yu yd) = ty32) by (vm_compute; reflexivity).
  assert (e30 : typ OM2 34 (fil2 x xu xd y yu yd) = ty30 x) by (vm_compute; reflexivity). assert (e31 : typ OM2 35 (fil2 x xu xd y yu yd) = ty31 x) by (vm_compute; reflexivity).
  assert (e33 : typ OM2 37 (fil2 x xu xd y yu yd) = ty33 y) by (vm_compute; reflexivity). assert (e34 : typ OM2 38 (fil2 x xu xd y yu yd) = ty34 y) by (vm_compute; reflexivity).
  rewrite <- e29 in a. rewrite <- e30 in b. rewrite <- e31 in c. rewrite <- e32 in a'. rewrite <- e33 in b'. rewrite <- e34 in c'. exact (a, (b, (c, (a', (b', (c', tt)))))).
Qed.
Definition s42 := list_sub (fil2 X0 (sub_ xiu (aDA 0)) (sub_ xid (aDA 0)) X1 (sub_ xiu (aDA 1)) (sub_ xid (aDA 1))).
Lemma s42_ok : ok_sub name T BM4 s42 OM2. Proof. exact (fil2_ok _ _ _ _ _ _ e29 e30 e31 e32 e33 e34). Qed.
(* BM4 over FC *)
Definition aF4 a b c := aFBc ++ [v 28; a; b; c].
Definition t30 := typ BM4 30 (aF4 vo vo vo). Definition t31 := typ BM4 31 (aF4 vo vo vo). Definition t32 a b := typ BM4 32 (aF4 a b vo).
Lemma aF4_ok a b c : ok_tm name T FC a t30 -> ok_tm name T FC b t31 -> ok_tm name T FC c (t32 a b) -> ok_sub name T FC (list_sub (aF4 a b c)) BM4.
Proof.
  intros da db dc. apply (args_known _ _ [30; 31; 32]); [vmc|].
  assert (e0 : typ BM4 30 (aF4 a b c) = t30) by (vm_compute; reflexivity). assert (e1 : typ BM4 31 (aF4 a b c) = t31) by (vm_compute; reflexivity). assert (e2 : typ BM4 32 (aF4 a b c) = t32 a b) by (vm_compute; reflexivity).
  rewrite <- e0 in da. rewrite <- e1 in db. rewrite <- e2 in dc. exact (da, (db, (dc, tt))).
Qed.
Definition x4r : Prop := True.
