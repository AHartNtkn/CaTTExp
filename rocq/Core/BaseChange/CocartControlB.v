(* Two solutions of a factorisation problem over a cocartesian arrow are joined by a cell with a chosen image in the base (`factorisations_agree` in CocartFactorisations.v). *)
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
From CaTTExp Require Import Core.BaseChange.SolveCoherences Core.BaseChange.CocartSolve Core.BaseChange.CocartUnique Core.BaseChange.LaterInduction Core.BaseChange.PairInduction Core.ContractPair Core.ContractLater Core.BaseChange.CocartControlA.
From CaTTExp Require Import Core.BaseChange.CocartEquations.
Section Control.
Context (S_ K_ M_ R_ X_ : Tm name).
Context (hS : ok_tm name T PQ S_ swT) (hK : ok_tm name T PQ K_ (eqv (arr (ob 9 1) (rX gR (v 9) (rtc gR (v 9) (v 10) 5)) (rX gR (v 9) (v 11))) (rwh gR (v 9) (rtc gR (v 9) (v 10) 5) (v 11) S_) (v 13))).
Context (hM : ok_tm name T PQ M_ (eqv (arr (ob 9 0) (rtc gR (v 9) (v 10) 4) (v 11)) (comp2 (v 9) (v 0) (rtc gR (v 9) (v 10) 4) (rtc gR (v 9) (v 10) 5) (rlw gR (v 9) (v 10)) (v 11) S_) (v 12))).
Definition RQ := RR [v 9; v 0; v 1; v 2; rtc gR (v 9) (v 10) 4; rtc gR (v 9) (v 10) 5; v 11; rlw gR (v 9) (v 10); S_; v 12; M_; v 13; K_].
Context (hR : ok_tm name T PQ R_ (eqv (nth 14 PQl star) RQ (v 14))).
Context (hX : ok_tm name T PW X_ (eqv Hw (F0 S_) (v 12))).
Local Notation F0 := (F0 S_). Local Notation Kf0 := (Kf0 K_). Local Notation F0w := (F0w S_). Local Notation K0w := (K0w K_). Local Notation Fz := (Fz S_). Local Notation Kz := (Kz K_).
Definition M0 := sub_ M_ (pz m0 k0 r0). Definition R0 := sub_ R_ (pz m0 k0 r0).
Definition z2 := Row 0 12 ++ [F0; m0; M0; k0; Kf0; r0; R0].
Lemma pz0_ok : ok_sub name T PW (list_sub (pz m0 k0 r0)) PQ. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma F0_pw : ok_tm name T PW F0 Hw * ok_tm name T PW Kf0 (eqv Hk0 (wh_ F0) k0). Proof. exact (Fz_ok S_ K_ hS hK PW m0 k0 r0 pz0_ok). Qed.
Lemma z2_ok : ok_sub name T PW (list_sub z2) (jD PWl Hm m0 zz1).
Proof.
  destruct F0_pw as [a b]. pose proof (puts _ _ _ _ _ _ PQ_ok pz0_ok hM eq_refl) as c. pose proof (puts _ _ _ _ _ _ PQ_ok pz0_ok hR eq_refl) as d.
  apply (args_known _ _ [12; 14; 16; 18]); [clear; vmc|]. refine (ok_eq _ _ _ _ a _, (ok_eq _ _ _ _ c _, (ok_eq _ _ _ _ b _, (ok_eq _ _ _ _ d _, tt)))).
  - clear. vmr.
  - unfold z2, F0, CocartControlA.F0, CocartControlA.Fz, sub_. clear. generalize S_ M_ K_ R_. intros. vmr.
  - unfold z2. generalize F0 M0 Kf0 R0. clear. intros. vmr.
  - unfold z2, M0, RQ, F0, Kf0, CocartControlA.F0, CocartControlA.Kf0, CocartControlA.Fz, CocartControlA.Kz, sub_. clear. generalize S_ M_ K_ R_. intros. vmr.
Qed.
(* the solution of the problem of F0 is F0, by a cell with the expected image *)
Definition cnD : list (Ty name) := let H := H4 in [star; star; ob 0 1; ob 0 1; H; H; H; eqv H (v 4) (v 5); eqv H (v 4) (v 5); eqv H (v 5) (v 6); eqv (eqv H (v 4) (v 6)) (tt_ (v 4) (v 5) (v 6) (v 7) (v 9)) (tt_ (v 4) (v 5) (v 6) (v 8) (v 9))].
Lemma F0w_ok G w : ok_sub name T G (list_sub (Row 0 12 ++ [w])) PW -> ok_tm name T G (F0w w) Hw * ok_tm name T G (K0w w) (eqv Hk0 (wh_ (F0w w)) (wh_ w)) * ok_tm name T G (wh_ w) Hk0.
Proof.
  intros h. assert (f : fix12 (list_sub (Row 0 12 ++ [w]))) by (clear; vmr). destruct (closed12 _ f) as [a [b [c [d [g i]]]]]. assert (e : subst_tm (v 12) (list_sub (Row 0 12 ++ [w])) = w) by (clear; vmr). rewrite e in d, g, i.
  destruct (F_sub12 S_ K_ hS hK _ m0 k0 r0 f) as [x y]. rewrite d, g, i in x, y. destruct F0_pw as [p q].
  pose proof (Kernel.kernel_subst _ _ PW G _ _ _ PW_ok h p) as p'. pose proof (Kernel.kernel_subst _ _ PW G _ _ _ PW_ok h q) as q'. assert (kk : ok_tm name T PW k0 Hk0) by (clear; apply ctm_sound; vmc). pose proof (Kernel.kernel_subst _ _ PW G _ _ _ PW_ok h kk) as r'.
  assert (ek : k0w w = wh_ w) by (clear; vmr). rewrite g, b, ek in r'. rewrite a in p'. unfold CocartControlA.F0 in p'. rewrite x in p'. unfold CocartControlA.F0, CocartControlA.Kf0 in q'. rewrite y in q'. cbn [subst_ty] in q'. fold (@subst_ty name) in q'. rewrite b, c, x, g, ek in q'. repeat split; assumption.
Qed.
Definition selfT w p := eqv (eqv Hk0 (wh_ (F0w w)) (wh_ w)) (K0w w) (wpc (F0w w) w p).
Lemma at_F0 : {p : Tm name & {c : Tm name & (ok_tm name T PW p (eqv Hw (F0w F0) F0) * ok_tm name T PW c (selfT F0 p))%type}}.
Proof.
  destruct (one_solution S_ K_ hS hK PW _ _ _ _ _ _ _ z2_ok) as [p [q [hp hq]]]. exists p. change (Fz m0 k0 r0) with F0 in hp, hq. change (Kz m0 k0 r0) with Kf0 in hq. destruct F0_pw as [a b].
  assert (sw : ok_sub name T PW (list_sub (Row 0 12 ++ [F0])) PW) by (apply (args_known _ _ [12]); [clear; vmc|]; exact (ok_eq _ _ _ _ a ltac:(clear; vmr), tt)).
  destruct (F0w_ok PW F0 sw) as [[c d] e]. assert (ek : k0w F0 = wh_ F0) by (clear; generalize F0; intros; vmr).
  assert (b13 : ok_sub name T PW (list_sub (Row 0 13)) PW) by (apply (args_known _ _ []); [clear; vmc|exact tt]).
  pose proof (wpc_ok PW _ _ _ b13 c a hp) as cw'. pose proof (wh_ok S_ K_ hS hK PW _ b13 c) as w1. assert (kk : ok_tm name T PW k0 Hk0) by (clear; apply ctm_sound; vmc).
  unfold Sw in hq. change (Fz m0 k0 r0) with F0 in hq. change (Kz m0 k0 r0) with Kf0 in hq. rewrite ek in hq. exists (sub_ rc_ [v 9; v 1; xpt (tv_ gw); xpt (v 11); wh_ (F0w F0); wh_ F0; k0; K0w F0; wpc (F0w F0) F0 p; Kf0; q]). split; [exact hp|].
  pose proof (wh_ok S_ K_ hS hK PW _ b13 a) as w2. unfold selfT.
  assert (o : ok_sub name T PW (list_sub [v 9; v 1; xpt (tv_ gw); xpt (v 11); wh_ (F0w F0); wh_ F0; k0; K0w F0; wpc (F0w F0) F0 p; Kf0; q]) (ctx_of Drc)).
  { revert w1 w2 kk d cw' b hq. generalize (wpc (F0w F0) F0 p) (wh_ (F0w F0)) (wh_ F0) (K0w F0) Kf0. clear. intros P x y K K' w1 w2 kk d cw' b hq. apply (args_known _ _ [4; 5; 6; 7; 8; 9; 10]); [vmc|].
    refine (ok_eq _ _ _ _ w1 _, (ok_eq _ _ _ _ w2 _, (ok_eq _ _ _ _ kk _, (ok_eq _ _ _ _ d _, (ok_eq _ _ _ _ cw' _, (ok_eq _ _ _ _ b _, (ok_eq _ _ _ _ hq _, tt))))))); vmr. }
  refine (puts _ _ _ _ _ _ (fst rc_ok) o (snd rc_ok) _). generalize (wpc (F0w F0) F0 p) (wh_ (F0w F0)) (wh_ F0) (K0w F0) Kf0. clear. intros. vmr.
Qed.
(* along F0 ≡ w *)
Lemma selfT_sub s w p : fix12 s -> subst_ty (eqv Hw (F0w w) w) s = eqv Hw (F0w (subst_tm w s)) (subst_tm w s) /\ subst_ty (selfT w p) s = selfT (subst_tm w s) (subst_tm p s).
Proof.
  intros f. destruct (closed12 _ f) as [a [b [c _]]]. assert (t : forall x w, tm_in 13 x = true -> subst_tm (atw x w) s = atw x (subst_tm w s)).
  { intros x u hx. unfold atw, sub_. rewrite (proj1 (proj2 Syntax.assoc)) by exact hx. rewrite compose_list, map_app, f. reflexivity. }
  destruct (F_sub12 S_ K_ hS hK s (m0w w) (k0w w) (r0w w) f) as [x y]. unfold m0w, k0w, r0w in x, y. rewrite !t in x, y by (clear; vmr).
  unfold selfT, CocartControlA.F0w, CocartControlA.K0w, m0w, k0w, r0w. cbn [subst_ty]. fold (@subst_ty name). rewrite wpc_sub12, !c, a, b, x, y by exact f. split; reflexivity.
Qed.

Definition Wx := jD PWl Hw F0 [].
Lemma Wx_ok : ok_ctx name T Wx * ok_sub name T Wx (list_sub (Row 0 12 ++ [v 13])) PW * ok_sub name T PW (list_sub (Row 0 13 ++ [v 12; X_])) Wx.
Proof.
  destruct F0_pw as [a b]. assert (t : ok_ty name T PW Hw) by exact (typed_type name T _ _ _ PW_ok a).
  assert (w1 : ok_ctx name T (extend PW Hw)) by (constructor; [exact PW_ok|exact t]). assert (x13 : ok_tm name T (extend PW Hw) (v 13) Hw) by exact (last_ok T PW Hw).
  assert (w2 : ok_ctx name T Wx).
  { change Wx with (extend (extend PW Hw) (eqv Hw F0 (v 13))). constructor; [exact w1|]. constructor; [exact (typed_type name T _ _ _ w1 x13)|exact (wk_tm T _ _ _ _ PW_ok a)|exact x13]. }
  split; [split; [exact w2|]|].
  - apply (args_known _ _ []); [clear; vmc|exact tt].
  - change (Row 0 13 ++ [v 12; X_]) with ((Row 0 13 ++ [v 12]) ++ [X_]). rewrite !snoc_sub. constructor; [constructor|].
    + apply (args_known _ _ []); [clear; vmc|exact tt].
    + clear. apply ctm_sound. vmc.
    + refine (ok_eq _ _ _ _ hX _). rewrite <- snoc_sub. destruct (F0_sub S_ K_ hS hK (list_sub (Row 0 13 ++ [v 12]))) as [e _]; [clear; vmr|]. cbn [subst_ty]. fold (@subst_ty name). rewrite e. f_equal; clear; vmr.
Qed.
Lemma self_w : {p : Tm name & {c : Tm name & (ok_tm name T PW p (eqv Hw (F0w (v 12)) (v 12)) * ok_tm name T PW c (selfT (v 12) p))%type}}.
Proof.
  destruct Wx_ok as [[w s] r], F0_pw as [a b], at_F0 as [p [c [hp hc]]], (F0w_ok Wx (v 13) s) as [[t1 t2] t3]. pose proof (typed_type name T _ _ _ PW_ok a) as tH.
  assert (x13 : ok_tm name T Wx (v 13) Hw) by (apply ok_var; clear; vmr).
  assert (tA : ok_ty name T Wx (eqv Hw (F0w (v 13)) (v 13))) by (constructor; [exact (typed_type name T _ _ _ w x13)|exact t1|exact x13]).
  assert (w' : ok_ctx name T (extend Wx (eqv Hw (F0w (v 13)) (v 13)))) by now constructor. assert (l : len Wx = 15) by reflexivity.
  assert (tS : ok_ty name T (extend Wx (eqv Hw (F0w (v 13)) (v 13))) (selfT (v 13) (v 15))).
  { pose proof (wk_tm T _ (eqv Hw (F0w (v 13)) (v 13)) _ _ w t1) as t1'. pose proof (wk_tm T _ (eqv Hw (F0w (v 13)) (v 13)) _ _ w t2) as t2'. pose proof (wk_tm T _ (eqv Hw (F0w (v 13)) (v 13)) _ _ w x13) as x'. pose proof (last_ok T Wx (eqv Hw (F0w (v 13)) (v 13))) as y. rewrite l in y.
    assert (b13 : ok_sub name T (extend Wx (eqv Hw (F0w (v 13)) (v 13))) (list_sub (Row 0 13)) PW) by (apply wk_sub_any; [exact w|exact PW_ok|apply (args_known _ _ []); [clear; vmc|exact tt]]).
    constructor; [exact (typed_type name T _ _ _ w' t2')|exact t2'|exact (wpc_ok _ _ _ _ b13 t1' x' y)]. }
  destruct (J_pair PWl Hw F0 [] (eqv Hw (F0w (v 13)) (v 13)) (selfT (v 13) (v 15)) p c PW_ok tH a eq_refl w eq_refl tA eq_refl eq_refl tS eq_refl) with (G := PW) (s := list_sub (Row 0 13 ++ [v 12; X_])) as [p' [c' [hp' hc']]].
  - set (kp := later_kap n_cell (ctx_of PWl) Hw F0 (rev [])). assert (f : fix12 kp) by (clear; vmr). destruct (selfT_sub kp (v 13) (v 15) f) as [e _]. unfold jA. fold kp. rewrite e. exact hp.
  - set (kp := later_kap n_cell (ctx_of PWl) Hw F0 (rev [])). assert (f : fix12 (sub_extend kp p)) by (clear; vmr). destruct (selfT_sub (sub_extend kp p) (v 13) (v 15) f) as [_ e]. rewrite e. exact hc.
  - exact r.
  - exists p', c'. split.
    + assert (f : fix12 (list_sub (Row 0 13 ++ [v 12; X_]))) by (clear; vmr). destruct (selfT_sub _ (v 13) (v 15) f) as [e _]. rewrite e in hp'. exact hp'.
    + assert (f : fix12 (sub_extend (list_sub (Row 0 13 ++ [v 12; X_])) p')) by (clear; vmr). destruct (selfT_sub _ (v 13) (v 15) f) as [_ e]. rewrite e in hc'. exact hc'.
Qed.
Lemma self_at G w : ok_sub name T G (list_sub (Row 0 12 ++ [w])) PW -> {p : Tm name & {c : Tm name & (ok_tm name T G p (eqv Hw (F0w w) w) * ok_tm name T G c (selfT w p))%type}}.
Proof.
  intros h. destruct self_w as [p [c [hp hc]]]. assert (f : fix12 (list_sub (Row 0 12 ++ [w]))) by (clear; vmr). destruct (selfT_sub _ (v 12) p f) as [e1 e2].
  exists (subst_tm p (list_sub (Row 0 12 ++ [w]))), (subst_tm c (list_sub (Row 0 12 ++ [w]))). split.
  - refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ PW G _ _ _ PW_ok h hp) _). rewrite e1. reflexivity.
  - refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ PW G _ _ _ PW_ok h hc) _). rewrite e2. reflexivity.
Qed.
Definition syk x y p := under [star; star; ob 0 1; ob 0 1; H4; H4; eqv H4 (v 4) (v 5)] H4 (v 5) (v 4) [v 9; v 1; xpt (tv_ gw); xpt (v 11); x; y; p].
Definition valk w f h p M k K := thk (wh_ w) (wh_ f) k (syk (wh_ f) (wh_ w) (wpc f w h)) (thk (wh_ f) (wh_ M) k (wpc f M p) K).
Lemma value_at G w m mu k ka r rh : ok_sub name T G (list_sub (Row 0 12 ++ [w; m; mu; k; ka; r; rh])) (jD PWl Hm m0 zz1) -> base13 G -> ok_sub name T G (list_sub (Row 0 12 ++ [w])) PW -> ok_sub name T G (list_sub (pz m k r)) PQ ->
  ok_tm name T G w Hw -> ok_tm name T G k Hk0 -> ok_tm name T G ka (eqv Hk0 (wh_ w) k) ->
  {h : Tm name & {p : Tm name & {d : Tm name & (ok_tm name T G h (eqv Hw (F0w w) w) * ok_tm name T G p (eqv Hw (F0w w) (Fz m k r)) * ok_tm name T G d (eqv (eqv Hk0 (wh_ w) k) (valk w (F0w w) h p (Fz m k r) k (Kz m k r)) ka))%type}}}.
Proof.
  intros hs b13 hw hz dw dk dka. destruct (one_solution S_ K_ hS hK G _ _ _ _ _ _ _ hs) as [p [q [hp hq]]], (self_at G w hw) as [h [c [hh hc]]], (F0w_ok G w hw) as [[f1 f2] f3], (Fz_ok S_ K_ hS hK G m k r hz) as [g1 g2].
  assert (ek : k0w w = wh_ w) by (clear; vmr). unfold Sw in hq. rewrite ek in hq. pose proof (wh_ok S_ K_ hS hK G _ b13 f1) as w1. pose proof (wh_ok S_ K_ hS hK G _ b13 g1) as w2.
  pose proof (wpc_ok G _ _ _ b13 f1 dw hh) as c1. pose proof (wpc_ok G _ _ _ b13 f1 g1 hp) as c2. unfold selfT in hc.
  exists h, p, (sub_ rot2 [v 9; v 1; xpt (tv_ gw); xpt (v 11); wh_ (F0w w); wh_ (Fz m k r); wh_ w; k; wpc (F0w w) (Fz m k r) p; Kz m k r; K0w w; ka; q; wpc (F0w w) w h; c]). split; [split; assumption|]. unfold valk.
  assert (o4 : ok_sub name T G (list_sub [v 9; v 1; xpt (tv_ gw); xpt (v 11)]) (ctx_of (firstn 4 thD))) by (refine (pre_ok _ _ _ _ b13 (fst firsts_ok) (fst th4_ok) _); clear; vmr).
  revert w1 w2 f3 dk c2 g2 f2 dka hq c1 hc o4. generalize (wpc (F0w w) (Fz m k r) p) (wpc (F0w w) w h) (Kz m k r) (K0w w) (wh_ (F0w w)) (wh_ (Fz m k r)) (wh_ w). clear. intros a e' b e x y z w1 w2 f3 dk c2 g2 f2 dka hq c1 hc o4.
  refine (puts _ _ _ _ _ _ (fst rot2_ok) _ (snd rot2_ok) _); [|clear; vmr].
  assert (s : forall (l : list (Tm name)) x y z, l ++ x :: y :: z = (l ++ [x]) ++ y :: z) by (intros; now rewrite <- app_assoc).
  change (ok_sub name T G (list_sub ([v 9; v 1; xpt (tv_ gw); xpt (v 11)] ++ [x; y; z; k; a; b; e; ka; q; e'; c])) (ctx_of Dr2)). rewrite !s.
  do 11 (refine (more_ok _ _ _ _ _ _ _ _ _); [|eassumption|vmr]). exact o4.
Qed.
(* two factorisations of one arrow through the cocartesian arrow are joined by a cell with the expected image *)
Theorem two_factorisations G w w' m mu mu' k ka ka' r rh rh' : base13 G -> ok_sub name T G (list_sub (pz m k r)) PQ -> ok_tm name T G k Hk0 ->
  ok_sub name T G (list_sub (Row 0 12 ++ [w; m; mu; k; ka; r; rh])) (jD PWl Hm m0 zz1) -> ok_sub name T G (list_sub (Row 0 12 ++ [w])) PW -> ok_tm name T G w Hw -> ok_tm name T G ka (eqv Hk0 (wh_ w) k) ->
  ok_sub name T G (list_sub (Row 0 12 ++ [w'; m; mu'; k; ka'; r; rh'])) (jD PWl Hm m0 zz1) -> ok_sub name T G (list_sub (Row 0 12 ++ [w'])) PW -> ok_tm name T G w' Hw -> ok_tm name T G ka' (eqv Hk0 (wh_ w') k) ->
  {u : Tm name & {c : Tm name & (ok_tm name T G u (eqv Hw w w') * ok_tm name T G c (eqv (eqv Hk0 (wh_ w) k) ka (thk (wh_ w) (wh_ w') k (wpc w w' u) ka')))%type}}.
Proof.
  intros b13 hz dk s1 t1 d1 e1 s2 t2 d2 e2.
  destruct (value_at G w m mu k ka r rh s1 b13 t1 hz d1 dk e1) as [h [p [d [[hh hp] hd]]]], (value_at G w' m mu' k ka' r rh' s2 b13 t2 hz d2 dk e2) as [h' [p' [d' [[hh' hp'] hd']]]].
  destruct (F0w_ok G w t1) as [[f1 _] _], (F0w_ok G w' t2) as [[f1' _] _], (Fz_ok S_ K_ hS hK G m k r hz) as [g1 g2].
  revert f1 f1' g1 g2 hh hp hd hh' hp' hd'. generalize (F0w w) (F0w w') (Fz m k r) (Kz m k r). clear - b13 dk d1 e1 d2 e2. intros f f' M K f1 f1' g1 g2 hh hp hd hh' hp' hd'.
  set (l := [v 9; v 0; v 1; v 2; tv_ gw; v 11; w; f; h; M; p; k; K; ka; d; w'; f'; h'; p'; ka'; d']).
  assert (o : ok_sub name T G (list_sub l) (ctx_of K5l)).
  { assert (o6 : ok_sub name T G (list_sub [v 9; v 0; v 1; v 2; tv_ gw; v 11]) (ctx_of (firstn 6 K5l))) by (refine (pre_ok _ [v 9; v 0; v 1; v 2; tv_ gw; v 11] _ _ b13 _ _ _); [clear; apply closed_sound; vmc|clear; apply (args_known _ _ []); [vmc|exact tt]|clear; vmr]).
    assert (s : forall (l : list (Tm name)) x y z, l ++ x :: y :: z = (l ++ [x]) ++ y :: z) by (intros; now rewrite <- app_assoc).
    change (ok_sub name T G (list_sub ([v 9; v 0; v 1; v 2; tv_ gw; v 11] ++ [w; f; h; M; p; k; K; ka; d; w'; f'; h'; p'; ka'; d'])) (ctx_of K5l)). rewrite !s.
    do 15 (refine (more_ok _ _ _ _ _ _ _ _ _); [|eassumption|clear; vmr]). exact o6. }
  exists (sub_ u5 l), (sub_ c5 l). split.
  - refine (puts _ _ _ _ _ _ (fst (fst K5_ok)) o (snd (fst K5_ok)) _). clear. vmr.
  - refine (puts _ _ _ _ _ _ (fst (fst K5_ok)) o (snd K5_ok) _). clear. vmr.
Qed.
End Control.
