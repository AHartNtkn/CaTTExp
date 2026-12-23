(* The total space E of the universal cover of S¹ is a point.

     [glue_is]          the cell up ; ι_B ≡ leg ; ι_C calculated in Core/CoverPoints.v is the one of the glued
                        object, because the two are equal at the two points (Core/CellsByPoints.v)
     [total_is_point]   so ! ; z′ : E → ⊤ → E is a map out of the glued object with the same cone as 1, and
                        ! ; z′ ≡ 1, in the empty context *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 6. The two cells up ; ι_B ≡ leg ; ι_C, the calculated one and glue, are equal: they are equal at the two points *)
Definition fQ := tm (cmp zup zB). Definition gQ := tm (cmp zlg zCc).
Definition TL := [v 0; v 15; fQ; gQ; pf PEq; v 18; atQ 0; atQ 1].
Definition TZ := map (fun t => sub_ t Qz) TL.
Definition AP := is_ (pre_ (mp (v 0) (v 1) (v 3)) (eqn (v 1) (v 2) (v 4) (v 5) (v 6))) (pre_ (mp (v 0) (v 1) (v 3)) (eqn (v 1) (v 2) (v 4) (v 5) (v 7))).
Definition TTL := [star; star; HU0; HU0; eqv HU0 (v 2) (v 3); eqv HU0 (v 2) (v 3); eqv (aTT 0 (v 2) (v 3)) (pto 0 (v 2) (v 3) (v 4)) (pto 0 (v 2) (v 3) (v 5)); eqv (aTT 1 (v 2) (v 3)) (pto 1 (v 2) (v 3) (v 4)) (pto 1 (v 2) (v 3) (v 5))].
Definition Lt i := [C0 i; U0; v 1; tm (r0 i); v 2; v 3; v 4; v 5]. Definition Lp i t := [zC i; zU; zE; v (7 + i); fQ; gQ; t; v 18].
Lemma APt i : i < 2 -> nth (6 + i) TTL star = subst_ty AP (list_sub (Lt i)). Proof. intros l. destruct i as [|[|i]]; [| |lia]; vm_compute; reflexivity. Qed.
Lemma APp i t : i < 2 -> is_ (pre_ (zr i) (eqn zU zE fQ gQ t)) (pre_ (zr i) zgl) = subst_ty AP (list_sub (Lp i t)). Proof. intros l. destruct i as [|[|i]]; [| |lia]; vm_compute; reflexivity. Qed.
Lemma APin l r : length l = 8 -> subst_ty (subst_ty AP (list_sub l)) (list_sub r) = subst_ty AP (compose (list_sub l) (list_sub r)).
Proof. intros e. do 9 (destruct l as [|? l]; try discriminate). apply (proj1 Syntax.assoc). vm_compute. reflexivity. Qed.
(* the ends, at the real cover *)
Lemma gen3 rl0 rl1 sr0 sr1 e1 e2 e3 e4 b x : let Q := Qgen rl0 rl1 sr0 sr1 e1 e2 e3 e4 ++ [b; x] in
  (sub_ (v 0) Q = Z_) * (sub_ (v 15) Q = e1) * (sub_ (v 2) Q = sub_ U0 [Z_]) * (sub_ (zC 0) Q = sub_ (C0 0) [Z_]) * (sub_ (zC 1) Q = sub_ (C0 1) [Z_]) * (sub_ (v 7) Q = sub_ (tm (r0 0)) [Z_]) * (sub_ (v 8) Q = sub_ (tm (r0 1)) [Z_]).
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma real : (sub_ (v 0) Qz = Z_) * (sub_ (v 15) Qz = zE_) * (sub_ (v 2) Qz = sub_ U0 [Z_]) * (sub_ (zC 0) Qz = sub_ (C0 0) [Z_]) * (sub_ (zC 1) Qz = sub_ (C0 1) [Z_]) * (sub_ (v 7) Qz = sub_ (tm (r0 0)) [Z_]) * (sub_ (v 8) Qz = sub_ (tm (r0 1)) [Z_]).
Proof.
  pose proof (gen3 (rl_ 0) (rl_ 1) (az (pf (cSr 0))) (az (pf (cSr 1))) (nt cE_ 0) (nt cE_ 1) (nt cE_ 2) (nt cE_ 3) (sub_ bV Bargs) (sub_ agV Bargs)) as g. cbv zeta in g. rewrite <- Qa_gen in g. exact g.
Qed.
Lemma lk_ i B A : lookup Qc i = Some A -> subst_ty A (list_sub Qz) = B -> ok_tm name T empty (sub_ (v i) Qz) B.
Proof. intros l e. exact (puts _ _ _ _ _ _ Qc_ok Qz_ok (ok_var _ _ _ _ _ l) e). Qed.
Lemma fgQ_ok : ok_tm name T Qc fQ (hom zU zE) * ok_tm name T Qc gQ (hom zU zE). Proof. split; apply ctm_sound; vmc. Qed.
Lemma eq_eta (e : eq_ (K := name)) : e = eqn (from e) (to e) (lhs e) (rhs e) (pf e). Proof. now destruct e. Qed.
Lemma PEq_ends : PEq = eqn zU zE fQ gQ (pf PEq).
Proof.
  rewrite (eq_eta PEq) at 1. assert (a : from PEq = zU) by (vm_compute; reflexivity). assert (b : to PEq = zE) by (vm_compute; reflexivity). assert (c : lhs PEq = fQ) by (vm_compute; reflexivity). assert (d : rhs PEq = gQ) by (vm_compute; reflexivity).
  now rewrite a, b, c, d.
Qed.
Definition Le i a b f g p p' := [sub_ (C0 i) [a]; sub_ U0 [a]; b; sub_ (tm (r0 i)) [a]; f; g; p; p'].
Lemma tt23 a b : subst_ty HU0 (list_sub [a; b]) = hom (sub_ U0 [a]) b. Proof. vm_compute. reflexivity. Qed.
Lemma tt45 a b f g l : length l <= 1 -> subst_ty (eqv HU0 (v 2) (v 3)) (list_sub ([a; b; f; g] ++ l)) = eqv (hom (sub_ U0 [a]) b) f g.
Proof. intros h. destruct l as [|x [|y l]]; [| |cbn in h; lia]; vm_compute; reflexivity. Qed.
Lemma tt67 i a b f g p p' : i < 2 -> list_sub (map (fun t => sub_ t [a; b; f; g; p; p']) (Lt i)) = list_sub (Le i a b f g p p'). Proof. intros l. destruct i as [|[|i]]; [| |lia]; vm_compute; reflexivity. Qed.
Lemma tt6 i a b f g p p' : i < 2 -> subst_ty (nth (6 + i) TTL star) (list_sub [a; b; f; g; p; p']) = subst_ty AP (list_sub (Le i a b f g p p')).
Proof. intros l. rewrite (APt i l), (APin (Lt i)) by reflexivity. unfold Lt. rewrite comp8. now rewrite <- (tt67 i) by exact l. Qed.
Lemma tt7 a b f g p p' q : subst_ty (nth 7 TTL star) (list_sub [a; b; f; g; p; p'; q]) = subst_ty (nth 7 TTL star) (list_sub [a; b; f; g; p; p']).
Proof. change (list_sub [a; b; f; g; p; p'; q]) with (sub_extend (list_sub [a; b; f; g; p; p']) q). apply (proj1 unused). vm_compute. reflexivity. Qed.
Lemma atZ i : i < 2 -> ok_tm name T empty (sub_ (atQ i) Qz) (subst_ty (nth (6 + i) TTL star) (list_sub (map (fun t => sub_ t Qz) [v 0; v 15; fQ; gQ; pf PEq; v 18]))).
Proof.
  intros l. refine (puts _ _ _ _ _ _ Qc_ok Qz_ok (at_points i l) _). rewrite PEq_ends at 1. rewrite (APp i _ l), (APin (Lp i _)) by reflexivity. unfold Lp. rewrite comp8. cbn [map]. rewrite (tt6 i) by exact l.
  destruct real as [[[[[[h0 h1] h2] h3] h4] h5] h6]. unfold Le. rewrite h0. apply (f_equal (fun s => subst_ty AP (list_sub s))).
  destruct i as [|[|i]]; [| |lia]; change (7 + 0) with 7; change (7 + 1) with 8; change zU with (v 2); change zE with (v 15); rewrite h2, ?h3, ?h4, ?h5, ?h6; reflexivity.
Qed.
Lemma TZ_ok : ok_sub name T empty (list_sub TZ) TT.
Proof.
  pose proof real as [[[[[[h0 h1] h2] _] _] _] _]. pose proof (atZ 0 ltac:(lia)) as a0. pose proof (atZ 1 ltac:(lia)) as a1. destruct fgQ_ok as [df dg].
  assert (eh : subst_ty (hom zU zE) (list_sub Qz) = hom (sub_ U0 [Z_]) (sub_ (v 15) Qz)) by (rewrite <- h2; reflexivity).
  pose proof (puts _ _ _ _ _ _ Qc_ok Qz_ok df eh) as f_ok. pose proof (puts _ _ _ _ _ _ Qc_ok Qz_ok dg eh) as g_ok.
  assert (ee : subst_ty (eqv (hom zU zE) fQ gQ) (list_sub Qz) = eqv (hom (sub_ U0 [Z_]) (sub_ (v 15) Qz)) (sub_ fQ Qz) (sub_ gQ Qz)) by (rewrite <- h2; reflexivity).
  pose proof (puts _ _ _ _ _ _ Qc_ok Qz_ok PEq_ok ee) as p_ok.
  pose proof (lk_ 18 _ _ eq_refl ee) as q_ok.
  pose proof (lk_ 0 star star eq_refl eq_refl) as z_ok. pose proof (lk_ 15 star star eq_refl eq_refl) as e_ok.
  unfold TZ, TL. cbn [map] in *.
  pose proof (tt23 (sub_ (v 0) Qz) (sub_ (v 15) Qz)) as t2. pose proof (tt45 (sub_ (v 0) Qz) (sub_ (v 15) Qz) (sub_ fQ Qz) (sub_ gQ Qz) [] ltac:(cbn; lia)) as t4.
  pose proof (tt45 (sub_ (v 0) Qz) (sub_ (v 15) Qz) (sub_ fQ Qz) (sub_ gQ Qz) [sub_ (pf PEq) Qz] ltac:(cbn; lia)) as t5.
  apply (args_known empty TT [0; 1; 2; 3; 4; 5; 6; 7]); [reflexivity|]. rewrite <- h0 in f_ok, g_ok, p_ok, q_ok.
  assert (t3 : subst_ty HU0 (list_sub [sub_ (v 0) Qz; sub_ (v 15) Qz; sub_ fQ Qz]) = hom (sub_ U0 [sub_ (v 0) Qz]) (sub_ (v 15) Qz)) by (rewrite <- t2; exact (proj1 unused HU0 (list_sub [sub_ (v 0) Qz; sub_ (v 15) Qz]) _ eq_refl)).
  repeat split; unfold typ.
  - exact z_ok.
  - exact e_ok.
  - exact (eq_rect_r (ok_tm name T empty _) f_ok t2).
  - exact (eq_rect_r (ok_tm name T empty _) g_ok t3).
  - exact (eq_rect_r (ok_tm name T empty _) p_ok t4).
  - exact (eq_rect_r (ok_tm name T empty _) q_ok t5).
  - exact a0.
  - exact (eq_rect_r (ok_tm name T empty _) a1 (tt7 _ _ _ _ _ _ _)).
Qed.
Theorem glue_is : ok_tm name T empty (sub_ twoT TZ) (subst_ty (is_ PEq zgl) (list_sub Qz)).
Proof.
  refine (puts _ _ _ _ _ _ TT_ok TZ_ok cells_by_points _).
  assert (t : forall a b f g p p' q0 q1, subst_ty (eqv (eqv HU0 (v 2) (v 3)) (v 4) (v 5)) (list_sub [a; b; f; g; p; p'; q0; q1]) = eqv (eqv (hom (sub_ U0 [a]) b) f g) p p') by (intros; vm_compute; reflexivity).
  unfold TZ, TL. cbn [map]. rewrite t. destruct real as [[[[[[h0 h1] h2] _] _] _] _]. rewrite PEq_ends at 2. rewrite h0, <- h2. reflexivity.
Qed.
Definition Qe := Qz ++ [sub_ twoT TZ].
Lemma Qe_ok : ok_sub name T empty (list_sub Qe) Qt.
Proof. assert (e : list_sub Qe = sub_extend (list_sub Qz) (sub_ twoT TZ)) by reflexivity. rewrite e. exact (ok_snoc _ _ _ _ _ _ _ Qz_ok glue_is). Qed.
Definition cQ := se_ (eqn zE zE (tm cE) (tm cE) (v 0)) OmA. Definition cQt := lhs cQ.
Definition ML := [zU; zZ; zZ; v 3; v 4; zE; v 16; v 17; v 18; zE; v 16; v 17; v 18; cQt; pf (usQ 0); pf (usQ 1); KKq].
Lemma ML_ok : ok_sub name T Qt (list_sub ML) MS.
Proof. apply (args_sound Qt MS [] ML); [vmc|discriminate]. Qed.
(* 7. The map from the total space to ⊤ and back is the identity *)
Definition psq := [zU; zZ; zZ; v 3; v 4]. Definition sgq := [zE; v 16; v 17; v 18]. Definition rcq := recS psq sgq.
Definition fuq := sub_ (pf SFv) ML.
Lemma fuq_ok : ok_tm name T Qt fuq (eqv (hom (push_ psq) zE) (tm (cmp (mp (push_ psq) zE rcq) (mp zE zE cQt))) rcq).
Proof. refine (puts _ _ _ _ _ _ (fst push_fuse) ML_ok (snd push_fuse) _). vm_compute. reflexivity. Qed.
Definition F0 := sub_ fuq Qe. Definition rE := sub_ rcq Qe. Definition cT := sub_ cQt Qe.
Lemma F0_ok : ok_tm name T empty F0 (subst_ty (eqv (hom (push_ psq) zE) (tm (cmp (mp (push_ psq) zE rcq) (mp zE zE cQt))) rcq) (list_sub Qe)).
Proof. exact (puts _ _ _ _ _ _ Qt_ok Qe_ok fuq_ok eq_refl). Qed.
(* the entries of Qe that these use *)
Lemma gen4 rl0 rl1 sr0 sr1 e1 e2 e3 e4 b x g : let Q := Qgen rl0 rl1 sr0 sr1 e1 e2 e3 e4 ++ [b; x; g] in
  (list_sub (map (fun t => sub_ t Q) psq) = list_sub psZ) * (list_sub (map (fun t => sub_ t Q) sgq) = list_sub [e1; e2; e3; e4]).
Proof. split; vm_compute; reflexivity. Qed.
Lemma list_inj (l l' : list (Tm name)) : length l = length l' -> list_sub l = list_sub l' -> l = l'.
Proof. revert l'. induction l as [|x l IH] using rev_ind; intros l' e h. - now destruct l'. - destruct l' as [|y l' _] using rev_ind; [rewrite length_app in e; cbn in e; lia|]. rewrite !length_app in e. cbn in e. unfold list_sub in h. rewrite !fold_left_app in h. cbn in h. injection h as h1 ->. rewrite (IH l'); [reflexivity|lia|exact h1]. Qed.
Definition P5 : Ctx name := ctx_of [star; star; star; ob 0 1; ob 0 2].
Lemma P5_ok : ok_ctx name T P5. Proof. apply closed_sound. vmc. Qed.
Lemma u5_ok : ok_tm name T P5 (uniS ps_) (eqv (hom Sp Sp) (recS ps_ uS) (unit_ star Sp)). Proof. apply ctm_sound. vmc. Qed.
Lemma u5_at a b c d e : let l := [a; b; c; d; e] in subst_ty (eqv (hom Sp Sp) (recS ps_ uS) (unit_ star Sp)) (list_sub l) = eqv (hom (push_ l) (push_ l)) (recS l (upsS l)) (unit_ star (push_ l)). Proof. vm_compute. reflexivity. Qed.
Lemma ups_at a b c d e : asl (upsS [a; b; c; d; e]) = upsS (asl [a; b; c; d; e]). Proof. vm_compute. reflexivity. Qed.
Lemma cE_as : cE_ = upsS psZ. Proof. exact (ups_at UA A_ A_ (tm cUp) (tm cLg)). Qed.
Lemma zE_as : zE_ = push_ psZ. Proof. unfold zE_. rewrite cE_as. reflexivity. Qed.
Lemma in4 : (list_sub (map (fun t => sub_ t Qe) psq) = list_sub psZ) * (list_sub (map (fun t => sub_ t Qe) sgq) = list_sub cE_).
Proof.
  pose proof (gen4 (rl_ 0) (rl_ 1) (az (pf (cSr 0))) (az (pf (cSr 1))) (nt cE_ 0) (nt cE_ 1) (nt cE_ 2) (nt cE_ 3) (sub_ bV Bargs) (sub_ agV Bargs) (sub_ twoT TZ)) as g. cbv zeta in g. unfold Qe, Qz. rewrite <- !app_assoc. rewrite <- Qa_gen in g. exact g.
Qed.
Lemma psq_ok : ok_sub name T Qt (list_sub psq) P5. Proof. apply (args_sound Qt P5 [] psq); [vmc|discriminate]. Qed.
Definition uE := sub_ (sub_ (uniS ps_) psq) Qe.
Lemma uE_ok : ok_tm name T empty uE (eqv (hom zE_ zE_) (recS psZ cE_) (unit_ star zE_)).
Proof.
  refine (puts _ _ _ _ _ _ Qt_ok Qe_ok (puts _ _ _ _ _ _ P5_ok psq_ok u5_ok eq_refl) _).
  rewrite (proj1 Syntax.assoc) by (vm_compute; reflexivity). change (compose (list_sub psq) (list_sub Qe)) with (list_sub (map (fun t => sub_ t Qe) psq)). rewrite (fst in4), zE_as, cE_as. exact (u5_at (az UA) Z_ Z_ (az (tm cUp)) (az (tm cLg))).
Qed.
(* c ≡ 1 ; c ≡ r ; c ≡ r ≡ 1 *)
Definition Fc : Ctx name := ctx_of [star; ob 0 0; ob 0 0; eqv (ob 0 0) (comp (v 0) (v 0) (v 1) (v 0) (v 2)) (v 1); eqv (ob 0 0) (v 1) (unit_ star (v 0))].
Definition fin := let o := v 0 in let r := mpv 0 0 1 in let c := mpv 0 0 2 in let u := eqn o o (v 1) (unit_ star o) (v 4) in path (turn (one_l c)) [post_ (turn u) c; eqn o o (tm (cmp r c)) (v 1) (v 3); u].
Lemma Fc_ok : ok_ctx name T Fc. Proof. apply closed_sound. vmc. Qed.
Lemma fin_ok : ok_tm name T Fc (pf fin) (eqv (ob 0 0) (v 2) (unit_ star (v 0))). Proof. apply ctm_sound. vmc. Qed.
Lemma rec_at a b c d e f g h i r : sub_ (recS [a; b; c; d; e] [f; g; h; i]) r = recS (map (fun t => sub_ t r) [a; b; c; d; e]) (map (fun t => sub_ t r) [f; g; h; i]). Proof. vm_compute. reflexivity. Qed.
Lemma push_at a b c d e r : sub_ (push_ [a; b; c; d; e]) r = push_ (map (fun t => sub_ t r) [a; b; c; d; e]). Proof. vm_compute. reflexivity. Qed.
Lemma fu_at P E R C r : subst_ty (eqv (hom P E) (tm (cmp (mp P E R) (mp E E C))) R) (list_sub r) = eqv (hom (sub_ P r) (sub_ E r)) (comp (sub_ P r) (sub_ E r) (sub_ R r) (sub_ E r) (sub_ C r)) (sub_ R r). Proof. vm_compute. reflexivity. Qed.
Lemma psq_at : map (fun t => sub_ t Qe) psq = psZ. Proof. apply list_inj; [reflexivity|exact (fst in4)]. Qed.
Lemma sgq_at : map (fun t => sub_ t Qe) sgq = cE_. Proof. apply list_inj; [reflexivity|exact (snd in4)]. Qed.
Lemma F0_as : subst_ty (eqv (hom (push_ psq) zE) (tm (cmp (mp (push_ psq) zE rcq) (mp zE zE cQt))) rcq) (list_sub Qe) = eqv (hom zE_ zE_) (comp zE_ zE_ (recS psZ cE_) zE_ cT) (recS psZ cE_).
Proof.
  rewrite fu_at. assert (a : sub_ (push_ psq) Qe = zE_) by (unfold psq; rewrite push_at; fold psq; rewrite psq_at; exact (eq_sym zE_as)).
  assert (b : sub_ rcq Qe = recS psZ cE_) by (unfold rcq, psq, sgq; rewrite rec_at; fold psq sgq; now rewrite psq_at, sgq_at).
  assert (c : sub_ zE Qe = zE_) by exact (f_equal (fun l => nth 0 l (v 0)) sgq_at). now rewrite a, b, c.
Qed.
Lemma gen5 rl0 rl1 sr0 sr1 e1 e2 e3 e4 b x g : sub_ cQt (Qgen rl0 rl1 sr0 sr1 e1 e2 e3 e4 ++ [b; x; g]) = comp e1 top_ (bang_ e1) e1 (tm (cmp ptZ (mp Z_ e1 e2))).
Proof. vm_compute. reflexivity. Qed.
Definition roundE := comp zE_ top_ (bang_ zE_) zE_ (tm zpt_).
Lemma cT_as : cT = roundE.
Proof.
  pose proof (gen5 (rl_ 0) (rl_ 1) (az (pf (cSr 0))) (az (pf (cSr 1))) (nt cE_ 0) (nt cE_ 1) (nt cE_ 2) (nt cE_ 3) (sub_ bV Bargs) (sub_ agV Bargs) (sub_ twoT TZ)) as g. unfold cT, Qe, Qz. rewrite <- !app_assoc. rewrite <- Qa_gen in g. exact g.
Qed.
Lemma cQt_ok : ok_tm name T Qt cQt (hom zE zE). Proof. apply ctm_sound. vmc. Qed.
Lemma fin_at a b c d e : subst_ty (eqv (ob 0 0) (v 2) (unit_ star (v 0))) (list_sub [a; b; c; d; e]) = eqv (hom a a) c (unit_ star a). Proof. vm_compute. reflexivity. Qed.
Definition Fl := [zE_; recS psZ cE_; roundE; F0; uE].
Lemma Fl_ok : ok_sub name T empty (list_sub Fl) Fc.
Proof.
  assert (e0 : sub_ zE Qe = zE_) by exact (f_equal (fun l => nth 0 l (v 0)) sgq_at).
  assert (dE : ok_tm name T empty zE_ star) by exact (at_ 15 star star eq_refl eq_refl).
  assert (dc : ok_tm name T empty roundE (hom zE_ zE_)) by (rewrite <- cT_as; refine (puts _ _ _ _ _ _ Qt_ok Qe_ok cQt_ok _); rewrite <- e0; reflexivity).
  pose proof F0_ok as d3. rewrite F0_as, cT_as in d3. pose proof uE_ok as d4.
  assert (dr : ok_tm name T empty (recS psZ cE_) (hom zE_ zE_)).
  { pose proof (typed_type name T _ _ _ (ok_empty _ _) d4) as h. now inversion h. }
  apply (args_known empty Fc [0; 1; 2; 3; 4]); [reflexivity|]. repeat split; [exact dE|exact dr|exact dc|exact d3|exact d4].
Qed.
Theorem total_is_point : ok_tm name T empty (sub_ (pf fin) Fl) (eqv (hom zE_ zE_) roundE (unit_ star zE_)).
Proof. exact (puts _ _ _ _ _ _ Fc_ok Fl_ok fin_ok (fin_at _ _ _ _ _)). Qed.
Print Assumptions total_is_point.
