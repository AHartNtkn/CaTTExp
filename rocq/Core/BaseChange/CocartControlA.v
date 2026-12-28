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
From CaTTExp Require Import Core.BaseChange.SolveCoherences Core.BaseChange.CocartSolve Core.BaseChange.CocartUnique Core.BaseChange.LaterInduction Core.BaseChange.PairInduction Core.ContractPair Core.ContractLater.
(* Two solutions of one problem are joined by a cell with a given image in S. 0-8 the parameters, 9-12 W t e w, 13 m, 14 μ, 15 k, 16 κ, 17 r, 18 ρ *)
Definition Hw := arr (hom (v 9) (v 0)) (tv_ gw) (v 11).
Definition Hm := arr (hom (v 9) (v 0)) (rtc gR (v 9) (v 10) 4) (v 11).
Definition xpt x := rX gR (v 9) x.
Definition Hk0 := arr (hom (v 9) (v 1)) (xpt (tv_ gw)) (xpt (v 11)).
Definition wh_ a := rwh gR (v 9) (tv_ gw) (v 11) a.
Definition m0 := nt (chi_of gw) 3. Definition k0 := nt (chi_of gw) 4. Definition r0 := nt (chi_of gw) 5.
Definition Brm m k := eqv (arr (hom (v 9) (v 1)) (xpt (rtc gR (v 9) (v 10) 4)) (xpt (v 11))) (rwh gR (v 9) (rtc gR (v 9) (v 10) 4) (v 11) m) (comp2 (v 9) (v 1) (xpt (rtc gR (v 9) (v 10) 4)) (xpt (tv_ gw)) (rA gw gR) (xpt (v 11)) k).
Definition RRw m mu k ka := RR [v 9; v 0; v 1; v 2; rtc gR (v 9) (v 10) 4; tv_ gw; v 11; rlw gR (v 9) (v 10); v 12; m; mu; k; ka].
Definition CUl := PWl ++ [Hm; eqv Hm m0 (v 13); Hk0; eqv Hk0 k0 (v 15); Brm (v 13) (v 15); eqv (Brm (v 13) (v 15)) (RRw (v 13) (v 14) (v 15) (v 16)) (v 17)].
Definition CU_ := ctx_of CUl.
(* the solution S with its cell K, and the cell of the whiskering of h *)
Definition wpc a b h := under [star; star; star; ob 1 2; ob 0 1; ob 0 1; cl 0 1 4 5; cl 0 1 4 5; eqv (cl 0 1 4 5) (v 6) (v 7)] (arr (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3)) (comp (v 0) (v 1) (v 5) (v 2) (v 3)))
  (whisker (v 0) (v 1) (v 4) (v 5) (v 6) (v 2) (v 3)) (whisker (v 0) (v 1) (v 4) (v 5) (v 7) (v 2) (v 3)) [v 9; v 0; v 1; v 2; tv_ gw; v 11; a; b; h].
Definition thk x y z p q := trans_ n_cell (v 9) (v 1) (xpt (tv_ gw)) (xpt (v 11)) x y z p q.
Section Control.
Context (S_ K_ : Tm name).
Definition pz m k r := Row 0 9 ++ [v 9; v 10; v 11; m; k; r].
Definition Fz m k r := sub_ S_ (pz m k r). Definition Kz m k r := sub_ K_ (pz m k r).
Definition F0 := Fz m0 k0 r0. Definition Kf0 := Kz m0 k0 r0.
(* over 0-12, 13 m, 14 k, 15 κ, 16 r *)
Definition Ac := eqv Hw F0 (Fz (v 13) (v 14) (v 16)).
Definition Sc_ := eqv (eqv Hk0 (wh_ F0) (v 14)) (thk (wh_ F0) k0 (v 14) Kf0 (v 15)) (thk (wh_ F0) (wh_ (Fz (v 13) (v 14) (v 16))) (v 14) (wpc F0 (Fz (v 13) (v 14) (v 16)) (v 17)) (Kz (v 13) (v 14) (v 16))).
Definition CAl_ := PWl ++ [Hm; Hk0; eqv Hk0 k0 (v 14); Brm (v 13) (v 14)]. Definition CA_ := ctx_of CAl_.
Context (hS : ok_tm name T PQ S_ swT) (hK : ok_tm name T PQ K_ (eqv (arr (ob 9 1) (rX gR (v 9) (rtc gR (v 9) (v 10) 5)) (rX gR (v 9) (v 11))) (rwh gR (v 9) (rtc gR (v 9) (v 10) 5) (v 11) S_) (v 13))).
Lemma CA_ok_ : ok_ctx name T CA_. Proof. apply closed_sound. vmc. Qed.
Lemma pz_ok : ok_sub name T CA_ (list_sub (pz (v 13) (v 14) (v 16))) PQ * ok_sub name T PW (list_sub (pz m0 k0 r0)) PQ * ok_sub name T CA_ (list_sub (Row 0 13)) PW.
Proof. split; [split|]; (apply (args_known _ _ []); [vmc|exact tt]). Qed.
Lemma ty_at (A : Ty name) l l' : ty_in (length l) A = true -> subst_ty (subst_ty A (list_sub l)) (list_sub l') = subst_ty A (list_sub (map (fun t => subst_tm t (list_sub l')) l)). Proof. apply ty_list. Qed.
Lemma F0_w : ok_tm name T PW F0 Hw * ok_tm name T PW Kf0 (eqv Hk0 (wh_ F0) k0).
Proof.
  destruct pz_ok as [[a b] c]. split; [refine (puts _ _ _ _ _ _ PQ_ok b hS _); clear; vmr|refine (puts _ _ _ _ _ _ PQ_ok b hK _); unfold F0, Fz; clear; generalize S_; intros; vmr].
Qed.

Lemma comp_ok_ G D E s r : ok_ctx name T D -> ok_ctx name T E -> ok_sub name T G s D -> ok_sub name T D r E -> ok_sub name T G (compose r s) E.
Proof. intros wD wE ds dr. exact (sub_subst name T D G s ds (ctx_scope name T D wD) r E dr (ctx_scope name T E wE)). Qed.
Lemma Fz_ok G m k r : ok_sub name T G (list_sub (pz m k r)) PQ -> ok_tm name T G (Fz m k r) Hw * ok_tm name T G (Kz m k r) (eqv Hk0 (wh_ (Fz m k r)) k).
Proof.
  intros b. split; [refine (puts _ _ _ _ _ _ PQ_ok b hS _); clear; vmr|refine (puts _ _ _ _ _ _ PQ_ok b hK _); unfold Fz; clear; generalize S_; intros; vmr].
Qed.
Definition thD : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (var 4) (var 5); cl 0 1 2 3; eqv (cl 0 1 2 3) (var 5) (var 7)].
Definition thR x y z p q := [v 9; v 1; xpt (tv_ gw); xpt (v 11); x; y; p; z; q].
Definition wpD : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; cl 0 1 4 5; cl 0 1 4 5; eqv (cl 0 1 4 5) (v 6) (v 7)].
Definition wpB := arr (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3)) (comp (v 0) (v 1) (v 5) (v 2) (v 3)). Definition wpx i := whisker (v 0) (v 1) (v 4) (v 5) (v i) (v 2) (v 3).
Definition wpR a b h := [v 9; v 0; v 1; v 2; tv_ gw; v 11; a; b; h].
Lemma thD_ok : ok_ctx name T (ctx_of thD) * ok_tm name T (ctx_of thD) (trans_ n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 6) (v 8)) (eqv (cl 0 1 2 3) (v 4) (v 7)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma wpD_ok : ok_ctx name T (ctx_of wpD) * ok_tm name T (ctx_of wpD) (under wpD wpB (wpx 6) (wpx 7) (Row 0 9)) (eqv wpB (wpx 6) (wpx 7)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* closed pieces over any context where 0-12 are as in PW *)
Definition base13 G := ok_sub name T G (list_sub (Row 0 13)) PW.
Lemma th4_ok : ok_sub name T PW (list_sub [v 9; v 1; xpt (tv_ gw); xpt (v 11)]) (ctx_of (firstn 4 thD)) * ok_sub name T PW (list_sub [v 9; v 0; v 1; v 2; tv_ gw; v 11]) (ctx_of (firstn 6 wpD)). Proof. split; (apply (args_known _ _ []); [vmc|exact tt]). Qed.
Lemma pre_ok G l l' D : base13 G -> ok_ctx name T D -> ok_sub name T PW (list_sub l) D -> map (fun t => subst_tm t (list_sub (Row 0 13))) l = l' -> ok_sub name T G (list_sub l') D.
Proof. intros b w h <-. rewrite <- compose_list. exact (comp_ok_ _ _ _ _ _ PW_ok w b h). Qed.
Lemma more_ok G l D t A B : ok_sub name T G (list_sub l) D -> ok_tm name T G t B -> B = subst_ty A (list_sub l) -> ok_sub name T G (list_sub (l ++ [t])) (extend D A).
Proof. intros h d ->. rewrite snoc_sub. now constructor. Qed.
Lemma firsts_ok : ok_ctx name T (ctx_of (firstn 4 thD)) * ok_ctx name T (ctx_of (firstn 6 wpD)). Proof. split; apply closed_sound; vmc. Qed.
Lemma thk_ok G x y z p q : base13 G -> ok_tm name T G x Hk0 -> ok_tm name T G y Hk0 -> ok_tm name T G z Hk0 -> ok_tm name T G p (eqv Hk0 x y) -> ok_tm name T G q (eqv Hk0 y z) -> ok_tm name T G (thk x y z p q) (eqv Hk0 x z).
Proof.
  intros b hx hy hz hp hq. assert (o4 : ok_sub name T G (list_sub [v 9; v 1; xpt (tv_ gw); xpt (v 11)]) (ctx_of (firstn 4 thD))) by (refine (pre_ok _ _ _ _ b (fst firsts_ok) (fst th4_ok) _); clear; vmr).
  assert (o : ok_sub name T G (list_sub (thR x y z p q)) (ctx_of thD)).
  { refine (more_ok _ [v 9; v 1; xpt (tv_ gw); xpt (v 11); x; y; p; z] _ _ _ _ (more_ok _ [v 9; v 1; xpt (tv_ gw); xpt (v 11); x; y; p] _ _ _ _ (more_ok _ [v 9; v 1; xpt (tv_ gw); xpt (v 11); x; y] _ _ _ _ (more_ok _ [v 9; v 1; xpt (tv_ gw); xpt (v 11); x] _ _ _ _ (more_ok _ _ _ _ _ _ o4 hx _) hy _) hp _) hz _) hq _); clear; vmr. }
  refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ (fst thD_ok) o (snd thD_ok) eq_refl) _); clear; vmr.
Qed.
Lemma wpc_ok G a b' h : base13 G -> ok_tm name T G a Hw -> ok_tm name T G b' Hw -> ok_tm name T G h (eqv Hw a b') -> ok_tm name T G (wpc a b' h) (eqv Hk0 (wh_ a) (wh_ b')).
Proof.
  intros b ha hb hh. assert (o4 : ok_sub name T G (list_sub [v 9; v 0; v 1; v 2; tv_ gw; v 11]) (ctx_of (firstn 6 wpD))) by (refine (pre_ok _ _ _ _ b (snd firsts_ok) (snd th4_ok) _); clear; vmr).
  assert (o : ok_sub name T G (list_sub (wpR a b' h)) (ctx_of wpD)).
  { refine (more_ok _ [v 9; v 0; v 1; v 2; tv_ gw; v 11; a; b'] _ _ _ _ (more_ok _ [v 9; v 0; v 1; v 2; tv_ gw; v 11; a] _ _ _ _ (more_ok _ _ _ _ _ _ o4 ha _) hb _) hh _); clear; vmr. }
  refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ (fst wpD_ok) o (snd wpD_ok) eq_refl) _); clear; vmr.
Qed.
Lemma map_fixed {X} (f : X -> X) l : map f l = l -> forall t, In t l -> f t = t.
Proof. induction l as [|a l IH]; [easy|]. cbn. intros e t [<-|h]; [congruence|]. injection e as _ e. auto. Qed.
Lemma F_sub s m k r : map (fun t => subst_tm t s) (Row 0 13) = Row 0 13 -> subst_tm (Fz m k r) s = Fz (subst_tm m s) (subst_tm k s) (subst_tm r s) /\ subst_tm (Kz m k r) s = Kz (subst_tm m s) (subst_tm k s) (subst_tm r s).
Proof.
  intros h. assert (e : map (fun t => subst_tm t s) (pz m k r) = pz (subst_tm m s) (subst_tm k s) (subst_tm r s)).
  { assert (n : forall i, i < 13 -> subst_tm (v i) s = v i) by (intros i hi; apply (map_fixed _ _ h); unfold Row; apply in_map, in_seq; lia).
    unfold pz. rewrite map_app. cbn [map Row map seq List.seq app Nat.add]. rewrite !n by lia. reflexivity. }
  unfold Fz, Kz, sub_. split; (rewrite (proj1 (proj2 Syntax.assoc)) by (rewrite list_sub_len; first [exact (tm_scope name T PQ _ _ hS)|exact (tm_scope name T PQ _ _ hK)])); now rewrite compose_list, e.
Qed.
Definition kA m k ka r := Row 0 13 ++ [m; k; ka; r].
Definition Act m k r := eqv Hw F0 (Fz m k r).
Definition Sct m k ka r p := eqv (eqv Hk0 (wh_ F0) k) (thk (wh_ F0) k0 k Kf0 ka) (thk (wh_ F0) (wh_ (Fz m k r)) k (wpc F0 (Fz m k r) p) (Kz m k r)).
Lemma closed13 s : map (fun t => subst_tm t s) (Row 0 13) = Row 0 13 -> subst_ty Hw s = Hw /\ subst_ty Hk0 s = Hk0 /\ (forall a, subst_tm (wh_ a) s = wh_ (subst_tm a s)) /\ subst_tm m0 s = m0 /\ subst_tm k0 s = k0 /\ subst_tm r0 s = r0.
Proof.
  intros h. assert (w : forall A, subst_ty A (list_sub (Row 0 13)) = A -> ty_in 13 A = true -> subst_ty A s = A) by (intros A e c; rewrite <- e at 1; rewrite ty_list by exact c; now rewrite h).
  assert (t : forall x, sub_ x (Row 0 13) = x -> tm_in 13 x = true -> subst_tm x s = x) by (intros x e c; rewrite <- e at 1; unfold sub_; rewrite (proj1 (proj2 Syntax.assoc)) by exact c; now rewrite compose_list, h).
  split; [apply w; clear; vmr|]. split; [apply w; clear; vmr|]. split; [|split; [|split]; apply t; clear; vmr].
  intros a. assert (e : forall a, wh_ a = sub_ (wh_ (v 13)) (Row 0 13 ++ [a])) by (clear; intros; vmr). rewrite (e a), (e (subst_tm a s)). unfold sub_. rewrite (proj1 (proj2 Syntax.assoc)) by (clear; vmr). rewrite compose_list, map_app, h. reflexivity.
Qed.
Lemma thk_sub s x y z p q : map (fun t => subst_tm t s) (Row 0 13) = Row 0 13 -> subst_tm (thk x y z p q) s = thk (subst_tm x s) (subst_tm y s) (subst_tm z s) (subst_tm p s) (subst_tm q s).
Proof. intros h. assert (e : forall x y z p q, thk x y z p q = sub_ (thk (v 13) (v 14) (v 15) (v 16) (v 17)) (Row 0 13 ++ [x; y; z; p; q])) by (clear; intros; vmr). rewrite (e x y z p q), e. unfold sub_. rewrite (proj1 (proj2 Syntax.assoc)) by (clear; vmr). rewrite compose_list, map_app, h. reflexivity. Qed.
Lemma wpc_sub s x y z : map (fun t => subst_tm t s) (Row 0 13) = Row 0 13 -> subst_tm (wpc x y z) s = wpc (subst_tm x s) (subst_tm y s) (subst_tm z s).
Proof. intros h. assert (e : forall x y z, wpc x y z = sub_ (wpc (v 13) (v 14) (v 15)) (Row 0 13 ++ [x; y; z])) by (clear; intros; vmr). rewrite (e x y z), e. unfold sub_. rewrite (proj1 (proj2 Syntax.assoc)) by (clear; vmr). rewrite compose_list, map_app, h. reflexivity. Qed.
Lemma F0_sub s : map (fun t => subst_tm t s) (Row 0 13) = Row 0 13 -> subst_tm F0 s = F0 /\ subst_tm Kf0 s = Kf0.
Proof. intros h. destruct (closed13 s h) as [_ [_ [_ [a [b c]]]]]. destruct (F_sub s m0 k0 r0 h) as [x y]. unfold F0, Kf0. now rewrite x, y, a, b, c. Qed.
Lemma types_at s m k ka r p : map (fun t => subst_tm t s) (Row 0 13) = Row 0 13 -> subst_ty (Act m k r) s = Act (subst_tm m s) (subst_tm k s) (subst_tm r s) /\ subst_ty (Sct m k ka r p) s = Sct (subst_tm m s) (subst_tm k s) (subst_tm ka s) (subst_tm r s) (subst_tm p s).
Proof.
  intros h. destruct (closed13 s h) as [a [b [c [d [e f]]]]], (F0_sub s h) as [g i], (F_sub s m k r h) as [j l]. unfold Act, Sct. cbn [subst_ty]. fold (@subst_ty name). rewrite !thk_sub, wpc_sub, !c, a, b, g, i, j, l, e by exact h. split; reflexivity.
Qed.
Lemma b13_CA : base13 CA_. Proof. exact (snd pz_ok). Qed.
Lemma Hks_ty : ok_ty name T PW Hw * ok_ty name T PW Hk0.
Proof. destruct F0_w as [a b]. pose proof (typed_type name T _ _ _ PW_ok b) as d. split; [exact (typed_type name T _ _ _ PW_ok a)|now inversion d]. Qed.
Lemma at_G G : base13 G -> ok_tm name T G F0 Hw * ok_tm name T G Kf0 (eqv Hk0 (wh_ F0) k0) * ok_tm name T G k0 Hk0 * ok_ty name T G Hw * ok_ty name T G Hk0.
Proof.
  intros b. assert (h : map (fun t => subst_tm t (list_sub (Row 0 13))) (Row 0 13) = Row 0 13) by (clear; vmr). destruct (closed13 _ h) as [c1 [c2 [c3 [_ [c4 _]]]]]. destruct (F0_sub _ h) as [e1 e2]. destruct F0_w as [a d], Hks_ty as [t1 t2].
  assert (kk : ok_tm name T PW k0 Hk0) by (clear; apply ctm_sound; vmc).
  pose proof (Kernel.kernel_subst _ _ PW G _ _ _ PW_ok b a) as x1. pose proof (Kernel.kernel_subst _ _ PW G _ _ _ PW_ok b d) as x2. pose proof (Kernel.kernel_subst _ _ PW G _ _ _ PW_ok b kk) as x3.
  rewrite e1, c1 in x1. rewrite c4, c2 in x3. rewrite e2 in x2. cbn [subst_ty] in x2. fold (@subst_ty name) in x2. rewrite c2, c3, e1, c4 in x2.
  pose proof (ty_subst name T _ _ _ b (ctx_scope name T _ PW_ok) _ t1) as x4. pose proof (ty_subst name T _ _ _ b (ctx_scope name T _ PW_ok) _ t2) as x5. rewrite c1 in x4. rewrite c2 in x5. repeat split; assumption.
Qed.
Lemma wh_ok G a : base13 G -> ok_tm name T G a Hw -> ok_tm name T G (wh_ a) Hk0.
Proof.
  intros b d. assert (w : ok_ctx name T (extend PW Hw)) by (constructor; [exact PW_ok|exact (fst Hks_ty)]). assert (x : ok_tm name T (extend PW Hw) (wh_ (v 13)) Hk0) by (clear; apply ctm_sound; vmc).
  assert (e : sub_ (wh_ (v 13)) (Row 0 13 ++ [a]) = wh_ a) by (clear; vmr). rewrite <- e. refine (puts _ _ _ _ _ _ w (more_ok _ (Row 0 13) _ _ _ _ b d _) x _); clear; vmr.
Qed.
(* the types *)
Lemma types_ok G m k ka r : ok_ctx name T G -> base13 G -> ok_sub name T G (list_sub (pz m k r)) PQ -> ok_tm name T G k Hk0 -> ok_tm name T G ka (eqv Hk0 k0 k) -> ok_ty name T G (Act m k r) * (forall p, ok_tm name T G p (Act m k r) -> ok_ty name T G (Sct m k ka r p)).
Proof.
  intros wG b hz hk hka. destruct (at_G G b) as [[[[a1 a2] a3] a4] a5], (Fz_ok G m k r hz) as [f1 f2]. split; [now constructor|]. intros p hp.
  constructor; [constructor; [exact a5|exact (wh_ok G _ b a1)|exact hk]|apply thk_ok|apply thk_ok]; try assumption; try (apply wh_ok; assumption). now apply wpc_ok.
Qed.
Lemma Ac_Sc_ty : ok_ty name T CA_ (Act (v 13) (v 14) (v 16)) * ok_ty name T (extend CA_ (Act (v 13) (v 14) (v 16))) (Sct (v 13) (v 14) (v 15) (v 16) (v 17)).
Proof.
  assert (k1 : ok_tm name T CA_ (v 14) Hk0 * ok_tm name T CA_ (v 15) (eqv Hk0 k0 (v 14))) by (clear; split; apply ctm_sound; vmc). destruct k1 as [k1 k2].
  destruct pz_ok as [[z1 _] z3]. destruct (types_ok CA_ (v 13) (v 14) (v 15) (v 16) CA_ok_ z3 z1 k1 k2) as [t _]. split; [exact t|].
  assert (w : ok_ctx name T (extend CA_ (Act (v 13) (v 14) (v 16)))) by (constructor; [exact CA_ok_|exact t]).
  refine (snd (types_ok _ (v 13) (v 14) (v 15) (v 16) w (wk_sub_any T _ _ _ _ CA_ok_ PW_ok z3) (wk_sub_any T _ _ _ _ CA_ok_ PQ_ok z1) (wk_tm T _ _ _ _ CA_ok_ k1) (wk_tm T _ _ _ _ CA_ok_ k2)) (v 17) _). exact (last_ok T CA_ _).
Qed.
(* the claim over any context, at the arguments kA *)
Notation claimc := (pair_at (Act (v 13) (v 14) (v 16)) (Sct (v 13) (v 14) (v 15) (v 16) (v 17))).
Definition claimt G m k ka r := {p : Tm name & {q : Tm name & (ok_tm name T G p (Act m k r) * ok_tm name T G q (Sct m k ka r p))%type}}.
Lemma claim_same G m k ka r : (claimt G m k ka r -> claimc G (kA m k ka r)) * (claimc G (kA m k ka r) -> claimt G m k ka r).
Proof.
  assert (e : subst_ty (Act (v 13) (v 14) (v 16)) (list_sub (kA m k ka r)) = Act m k r) by (rewrite (fst (match types_at (list_sub (kA m k ka r)) (v 13) (v 14) (v 15) (v 16) (v 17) ltac:(clear; vmr) with conj x y => (x, y) end)); f_equal; clear; vmr).
  assert (e' : forall p, subst_ty (Sct (v 13) (v 14) (v 15) (v 16) (v 17)) (list_sub (kA m k ka r ++ [p])) = Sct m k ka r p).
  { intros p. destruct (types_at (list_sub (kA m k ka r ++ [p])) (v 13) (v 14) (v 15) (v 16) (v 17)) as [_ y]; [clear; vmr|]. rewrite y. f_equal; clear; vmr. }
  split; intros [p [q [a b]]]; exists p, q; [rewrite e, e'|rewrite e in a; rewrite e' in b]; split; assumption.
Qed.
(* at the problem of w itself *)
Definition rfk := refl_ n_cell Hk0 k0. Definition rfm := refl_ n_cell Hm m0.
Definition bqD : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; cl 0 1 4 5; wpB; eqv wpB (wpx 6) (v 7)].
Definition bqt := let tr x y z p q := trans_ n_cell (v 0) (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 3)) (comp (v 0) (v 1) (v 5) (v 2) (v 3)) x y z p q in
  let H := arr (ob 0 1) (v 4) (v 5) in let wc := subst_tm (under wpD wpB (wpx 6) (wpx 7) (Row 0 9)) (list_sub [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 6; refl_ n_cell H (v 6)]) in
  (tr (wpx 6) (v 7) (v 7) (v 8) (refl_ n_cell wpB (v 7)), tr (wpx 6) (wpx 6) (v 7) wc (v 8)).
Definition bqq := under bqD (eqv wpB (wpx 6) (v 7)) (fst bqt) (snd bqt) (Row 0 9).
Lemma bq_ok : ok_ctx name T (ctx_of bqD) * ok_tm name T (ctx_of bqD) bqq (eqv (eqv wpB (wpx 6) (v 7)) (fst bqt) (snd bqt)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma ids13 : base13 PW. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma at_self : claimt PW m0 k0 rfk r0.
Proof.
  destruct F0_w as [a b], (at_G PW ids13) as [[[_ kk] _] _]. exists (refl_ n_cell Hw F0), (sub_ bqq [v 9; v 0; v 1; v 2; tv_ gw; v 11; F0; k0; Kf0]). split.
  - exact (InductionEvery.refl_ok n_cell T (Kernel.kernel_globular _ _) (Kernel.same_head_refl _ (fun a : Empty_set => match a with end)) PW Hw F0 PW_ok (typed_type name T _ _ _ PW_ok a) eq_refl a).
  - assert (o4 : ok_sub name T PW (list_sub [v 9; v 0; v 1; v 2; tv_ gw; v 11]) (ctx_of (firstn 6 bqD))) by exact (snd th4_ok).
    refine (puts _ _ _ _ _ _ (fst bq_ok) _ (snd bq_ok) _).
    + revert a b. generalize F0 Kf0. intros f g a b. refine (more_ok _ [v 9; v 0; v 1; v 2; tv_ gw; v 11; f; k0] _ _ _ _ (more_ok _ [v 9; v 0; v 1; v 2; tv_ gw; v 11; f] _ _ _ _ (more_ok _ _ _ _ _ _ o4 a _) kk _) b _); clear; vmr.
    + unfold Sct, rfk. change (Fz m0 k0 r0) with F0. change (Kz m0 k0 r0) with Kf0. generalize F0 Kf0. clear. intros. vmr.
Qed.
Definition Brk := Brm m0 k0.
Definition zz2 := [Brm m0 (v 13); eqv (Brm m0 (v 13)) (RRw m0 rfm (v 13) (v 14)) (v 15)].
Definition zz1 := [Hk0; eqv Hk0 k0 (v 15); Brm (v 13) (v 15); eqv (Brm (v 13) (v 15)) (RRw (v 13) (v 14) (v 15) (v 16)) (v 17)].
Definition kk1 := kA (v 13) (v 15) (v 16) (v 17). Definition kk2 := kA m0 (v 13) (v 14) (v 15). Definition kk3 := kA m0 k0 rfk (v 13).
(* chi_r ≡ RR at refl *)
Definition Dch : list (Ty name) := let P i := comp (v 0) (v 1) (v i) (v 2) (v 3) in [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; cl 0 1 4 5; cl 0 1 5 6].
Definition chT := let P i := comp (v 0) (v 1) (v i) (v 2) (v 3) in let H i j := arr (ob 0 2) (P i) (P j) in let m := cc 0 1 4 5 7 6 8 in
  eqv (H 4 6) (whisker (v 0) (v 1) (v 4) (v 6) m (v 2) (v 3)) (comp2 (v 0) (v 2) (P 4) (P 5) (whisker (v 0) (v 1) (v 4) (v 5) (v 7) (v 2) (v 3)) (P 6) (whisker (v 0) (v 1) (v 5) (v 6) (v 8) (v 2) (v 3))).
Definition cht := under Dch chT (chi_r n_cell (v 0) (v 1) (v 4) (v 5) (v 7) (v 6) (v 8) (v 2) (v 3))
  (let P i := comp (v 0) (v 1) (v i) (v 2) (v 3) in let m := cc 0 1 4 5 7 6 8 in let k := whisker (v 0) (v 1) (v 5) (v 6) (v 8) (v 2) (v 3) in RR [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7; v 8; m; refl_ n_cell (cl 0 1 4 6) m; k; refl_ n_cell (arr (ob 0 2) (P 5) (P 6)) k])
  [v 9; v 0; v 1; v 2; rtc gR (v 9) (v 10) 4; tv_ gw; v 11; rlw gR (v 9) (v 10); v 12].
Definition ro3 := let B := eqv (cl 0 1 2 3) (v 4) (v 5) in under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; B; B; eqv B (v 6) (v 7); B; eqv B (v 7) (v 9)] B (v 6) (v 9)
  [v 9; v 1; xpt (rtc gR (v 9) (v 10) 4); xpt (v 11); rwh gR (v 9) (rtc gR (v 9) (v 10) 4) (v 11) m0; comp2 (v 9) (v 1) (xpt (rtc gR (v 9) (v 10) 4)) (xpt (tv_ gw)) (rA gw gR) (xpt (v 11)) k0; r0; RRw m0 rfm k0 rfk; cht; v 13; v 14].
Lemma jc_ok : ok_ctx name T (jD PWl Hm m0 zz1) * ok_ctx name T (jD PWl Hk0 k0 zz2) * ok_ctx name T (jD PWl Brk r0 []). Proof. split; [split|]; apply closed_sound; vmc. Qed.
Lemma jb_is : jB PWl Hm m0 zz1 = jD PWl Hk0 k0 zz2 /\ jB PWl Hk0 k0 zz2 = ctx_of (PWl ++ [Brk; eqv Brk (RRw m0 rfm k0 rfk) (v 13)]) /\ jB PWl Brk r0 [] = PW. Proof. split; [|split]; vmr. Qed.
Lemma ja_ok : ok_tm name T PW m0 Hm * ok_tm name T PW k0 Hk0 * ok_tm name T PW r0 Brk. Proof. split; [split|]; apply ctm_sound; vmc. Qed.
Lemma jk_ok : ok_sub name T (jD PWl Hm m0 zz1) (list_sub kk1) CA_ * ok_sub name T (jD PWl Hk0 k0 zz2) (list_sub kk2) CA_ * ok_sub name T (jD PWl Brk r0 []) (list_sub kk3) CA_ *
  ok_sub name T (ctx_of (PWl ++ [Brk; eqv Brk (RRw m0 rfm k0 rfk) (v 13)])) (list_sub (Row 0 13 ++ [v 13; ro3])) (jD PWl Brk r0 []) * ok_sub name T (jD PWl Hk0 k0 zz2) (list_sub (Row 0 17)) (jD PWl Hk0 k0 zz2).
Proof. split; [split; [split; [split|]|]|]; (apply (args_known _ _ []); [vmc|exact tt]). Qed.
Lemma jm_is : map (fun t => subst_tm t (later_kap n_cell (ctx_of PWl) Hm m0 (rev zz1))) kk1 = map (fun t => subst_tm t (list_sub (Row 0 17))) kk2 /\
  map (fun t => subst_tm t (later_kap n_cell (ctx_of PWl) Hk0 k0 (rev zz2))) kk2 = map (fun t => subst_tm t (list_sub (Row 0 13 ++ [v 13; ro3]))) kk3 /\
  map (fun t => subst_tm t (later_kap n_cell (ctx_of PWl) Brk r0 (rev []))) kk3 = kA m0 k0 rfk r0. Proof. split; [|split]; vmr. Qed.
Lemma jg_is : last_gaps Hm = true /\ last_gaps Hk0 = true /\ last_gaps Brk = true /\ last_gaps (Act (v 13) (v 14) (v 16)) = true /\ last_gaps (Sct (v 13) (v 14) (v 15) (v 16) (v 17)) = true. Proof. split; [|split; [|split; [|split]]]; vmr. Qed.
Lemma jl_is : 19 = len (jD PWl Hm m0 zz1) /\ 17 = len (jD PWl Hk0 k0 zz2) /\ 15 = len (jD PWl Brk r0 []) /\ forallb (tm_in 19) kk1 = true /\ forallb (tm_in 17) kk2 = true /\ forallb (tm_in 15) kk3 = true. Proof. split; [|split; [|split; [|split; [|split]]]]; vmr. Qed.
Definition stp_ P B a zs kl m := step CA_ (Act (v 13) (v 14) (v 16)) (Sct (v 13) (v 14) (v 15) (v 16) (v 17)) CA_ok_ (fst Ac_Sc_ty) (snd Ac_Sc_ty) eq_refl eq_refl (proj1 (proj2 (proj2 (proj2 jg_is)))) (proj2 (proj2 (proj2 (proj2 jg_is)))) P B a zs kl m.
Lemma lens3 : length kk1 = len CA_ /\ length kk2 = len CA_ /\ length kk3 = len CA_. Proof. split; [|split]; vmr. Qed.
Theorem to_solution : forall G s, ok_sub name T G s (jD PWl Hm m0 zz1) -> claimc G (map (fun t => subst_tm t s) kk1).
Proof.
  destruct jc_ok as [[c1 c2] c3], jb_is as [b1 [b2 b3]], ja_ok as [[a1 a2] a3], jk_ok as [[[[k1 k2] k3] i2] i1], jm_is as [m1 [m2 m3]], jg_is as [g1 [g2 [g3 _]]], jl_is as [l1 [l2 [l3 [s1 [s2 s3]]]]], lens3 as [n1 [n2 n3]].
  assert (x3 : forall G s, ok_sub name T G s (jD PWl Brk r0 []) -> claimc G (map (fun t => subst_tm t s) kk3)).
  { refine (stp_ PWl Brk r0 [] kk3 15 l3 n3 s3 PW_ok (typed_type name T _ _ _ PW_ok a3) a3 g3 c3 k3 _). rewrite b3, m3. exact (fst (claim_same _ _ _ _ _) at_self). }
  assert (x2 : forall G s, ok_sub name T G s (jD PWl Hk0 k0 zz2) -> claimc G (map (fun t => subst_tm t s) kk2)).
  { refine (stp_ PWl Hk0 k0 zz2 kk2 17 l2 n2 s2 PW_ok (typed_type name T _ _ _ PW_ok a2) a2 g2 c2 k2 _). rewrite b2, m2. exact (x3 _ _ i2). }
  refine (stp_ PWl Hm m0 zz1 kk1 19 l1 n1 s1 PW_ok (typed_type name T _ _ _ PW_ok a1) a1 g1 c1 k1 _). rewrite b1, m1. exact (x2 _ _ i1).
Qed.
(* The same at any factorisation w in place of v 12 *)
Definition fix12 s := map (fun t => subst_tm t s) (Row 0 12) = Row 0 12.
Definition atw x w := sub_ x (Row 0 12 ++ [w]).
Definition m0w := atw m0. Definition k0w := atw k0. Definition r0w := atw r0.
Definition F0w w := Fz (m0w w) (k0w w) (r0w w). Definition K0w w := Kz (m0w w) (k0w w) (r0w w).
Lemma F_sub12 s m k r : fix12 s -> subst_tm (Fz m k r) s = Fz (subst_tm m s) (subst_tm k s) (subst_tm r s) /\ subst_tm (Kz m k r) s = Kz (subst_tm m s) (subst_tm k s) (subst_tm r s).
Proof.
  intros h. assert (e : map (fun t => subst_tm t s) (pz m k r) = pz (subst_tm m s) (subst_tm k s) (subst_tm r s)).
  { assert (n : forall i, i < 12 -> subst_tm (v i) s = v i) by (intros i hi; apply (map_fixed _ _ h); unfold Row; apply in_map, in_seq; lia).
    unfold pz. rewrite map_app. cbn [map Row map seq List.seq app Nat.add]. rewrite !n by lia. reflexivity. }
  unfold Fz, Kz, sub_. split; (rewrite (proj1 (proj2 Syntax.assoc)) by (rewrite list_sub_len; first [exact (tm_scope name T PQ _ _ hS)|exact (tm_scope name T PQ _ _ hK)])); now rewrite compose_list, e.
Qed.
Lemma closed12 s : fix12 s -> subst_ty Hw s = Hw /\ subst_ty Hk0 s = Hk0 /\ (forall a, subst_tm (wh_ a) s = wh_ (subst_tm a s)) /\ subst_tm m0 s = m0w (subst_tm (v 12) s) /\ subst_tm k0 s = k0w (subst_tm (v 12) s) /\ subst_tm r0 s = r0w (subst_tm (v 12) s).
Proof.
  intros h. assert (w : forall A, subst_ty A (list_sub (Row 0 12)) = A -> ty_in 12 A = true -> subst_ty A s = A) by (intros A e c; rewrite <- e at 1; rewrite ty_list by exact c; now rewrite h).
  assert (t : forall x, sub_ x (Row 0 13) = x -> tm_in 13 x = true -> subst_tm x s = atw x (subst_tm (v 12) s)).
  { intros x e c. rewrite <- e at 1. unfold atw, sub_. rewrite (proj1 (proj2 Syntax.assoc)) by exact c. rewrite compose_list. change (Row 0 13) with (Row 0 12 ++ [v 12]). now rewrite map_app, h. }
  split; [apply w; clear; vmr|]. split; [apply w; clear; vmr|]. split; [|split; [|split]; apply t; clear; vmr].
  intros a. assert (e : forall a, wh_ a = sub_ (wh_ (v 12)) (Row 0 12 ++ [a])) by (clear; intros; vmr). rewrite (e a), (e (subst_tm a s)). unfold sub_. rewrite (proj1 (proj2 Syntax.assoc)) by (clear; vmr). rewrite compose_list, map_app, h. reflexivity.
Qed.
Lemma thk_sub12 s x y z p q : fix12 s -> subst_tm (thk x y z p q) s = thk (subst_tm x s) (subst_tm y s) (subst_tm z s) (subst_tm p s) (subst_tm q s).
Proof. intros h. assert (e : forall x y z p q, thk x y z p q = sub_ (thk (v 12) (v 13) (v 14) (v 15) (v 16)) (Row 0 12 ++ [x; y; z; p; q])) by (clear; intros; vmr). rewrite (e x y z p q), e. unfold sub_. rewrite (proj1 (proj2 Syntax.assoc)) by (clear; vmr). rewrite compose_list, map_app, h. reflexivity. Qed.
Lemma wpc_sub12 s x y z : fix12 s -> subst_tm (wpc x y z) s = wpc (subst_tm x s) (subst_tm y s) (subst_tm z s).
Proof. intros h. assert (e : forall x y z, wpc x y z = sub_ (wpc (v 12) (v 13) (v 14)) (Row 0 12 ++ [x; y; z])) by (clear; intros; vmr). rewrite (e x y z), e. unfold sub_. rewrite (proj1 (proj2 Syntax.assoc)) by (clear; vmr). rewrite compose_list, map_app, h. reflexivity. Qed.
Definition Sw w m k ka r p := eqv (eqv Hk0 (wh_ (F0w w)) k) (thk (wh_ (F0w w)) (k0w w) k (K0w w) ka) (thk (wh_ (F0w w)) (wh_ (Fz m k r)) k (wpc (F0w w) (Fz m k r) p) (Kz m k r)).
Lemma J1_ok : ok_ctx name T (jD PWl Hm m0 zz1). Proof. exact (fst (fst jc_ok)). Qed.
Lemma one_solution G w m mu k ka r rh : ok_sub name T G (list_sub (Row 0 12 ++ [w; m; mu; k; ka; r; rh])) (jD PWl Hm m0 zz1) ->
  {p : Tm name & {q : Tm name & (ok_tm name T G p (eqv Hw (F0w w) (Fz m k r)) * ok_tm name T G q (Sw w m k ka r p))%type}}.
Proof.
  intros hs. assert (i : ok_sub name T (jD PWl Hm m0 zz1) (list_sub (Row 0 19)) (jD PWl Hm m0 zz1)) by (clear; apply (args_known _ _ []); [vmc|exact tt]).
  pose proof (to_solution _ _ i) as c. assert (e : map (fun t => subst_tm t (list_sub (Row 0 19))) kk1 = kk1) by (clear; vmr). rewrite e in c. apply claim_same in c. destruct c as [p [q [hp hq]]].
  set (s := list_sub (Row 0 12 ++ [w; m; mu; k; ka; r; rh])) in *. assert (f : fix12 s) by (unfold s; clear; vmr).
  assert (es : subst_tm (v 12) s = w /\ subst_tm (v 13) s = m /\ subst_tm (v 15) s = k /\ subst_tm (v 16) s = ka /\ subst_tm (v 17) s = r) by (unfold s; clear; split; [|split; [|split; [|split]]]; vmr). destruct es as [e1 [e2 [e3 [e4 e5]]]].
  destruct (closed12 s f) as [a [b [c [d [g h]]]]]. rewrite e1 in d, g, h.
  assert (f0 : subst_tm F0 s = F0w w /\ subst_tm Kf0 s = K0w w) by (unfold F0, Kf0; destruct (F_sub12 s m0 k0 r0 f) as [x y]; rewrite x, y, d, g, h; split; reflexivity). destruct f0 as [f0 f1].
  destruct (F_sub12 s (v 13) (v 15) (v 17) f) as [x y]. rewrite e2, e3, e5 in x, y.
  exists (subst_tm p s), (subst_tm q s). split.
  - refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ G _ _ _ J1_ok hs hp) _). unfold Act. cbn [subst_ty]. fold (@subst_ty name). now rewrite a, f0, x.
  - refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ G _ _ _ J1_ok hs hq) _). unfold Sct, Sw. cbn [subst_ty]. fold (@subst_ty name). now rewrite !thk_sub12, wpc_sub12, !c, b, f0, f1, x, y, g, e3, e4 by exact f.
Qed.
End Control.
