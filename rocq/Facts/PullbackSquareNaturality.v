(* A morphism of pullback cones carries the square by pasting its two leg comparisons. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConePartsSubstitution ConeSubstitution PasteSubstitution
  Presupposition PullConeSubstitution RunSound SelfPullDataSubstitution SourceSubstitution StructureSourceSubstitution
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition prefix E S := Sg Last
  [field (mapT (v 1) (wk 2 S)) [Some 1]; field (mapT (v 0) (wk 1 E)) [Some 1]; carrier].
Local Definition part E S X p t W a b z n := part_at (pull_sg E S X p t) [z; b; a; W] n.
Local Definition on W X z := thenm W W X (id_ob W) z.
Local Definition first_type E S X p t W a b z U e k :=
  eqm W E (carried_ (part E S X p t W a b z 1) [k; U]) (thenm W U E k e).
Local Definition second_type E S X p t W a b z U e x k h :=
  eqm W S (carried_ (part E S X p t W a b z 2) [h; k; e; U]) (thenm W U S k x).

Local Definition left_comparison W Y X p a c h d d_unit :=
  let f := thenm W Y X a p in let A := on W X f in
  let d' := glue (mH W Y) [c; on W Y a; a] [(0, 1, h); (1, 2, unit_l W Y a)] 0 2 in
  let L1 := Lc W W Y X (id_ob W) a p c a h d in
  let L2 := Lc W W Y X (id_ob W) a p c a h d' in
  let F := let w := wk 1 in Lc (w W) (w W) (w Y) (w X) (id_ob (w W))
    (w a) (w p) (w c) (w a) (w h) (v 0) in
  let H := Hm W X A f in
  glue H [L1; L2; unit_l W X f]
    [(0, 1, cong H F false (eqm W Y c a) d d' d_unit); (1, 2, L_one W Y X a p c h)] 0 2.

Definition pullback_square_paste E S X p t W a b z U e x k h j :=
  let D1 := part E S X p t W a b z 1 in let D2 := part E S X p t W a b z 2 in
  let s1 := [k; U] in let s2 := [h; k; e; U] in
  let A := thenm W U X k (thenm U E X e p) in let B := thenm W U X k (thenm U S X x t) in
  let l := Lc W U E X k e p (carried_ D1 s1) a h (drop_ D1 s1) in
  let r := Lc W U S X k x t (carried_ D2 s2) b j (drop_ D2 s2) in
  three (mH W X) A (thenm W E X a p) (thenm W S X b t) B l z r.

Definition pullback_square_naturality_type E S X p t W a b z U e x k h j :=
  let A := thenm W U X k (thenm U E X e p) in let B := thenm W U X k (thenm U S X x t) in
  eqq W X A B (carried_ (part E S X p t W a b z 3) [j; h; k; x; e; U])
    (pullback_square_paste E S X p t W a b z U e x k h j).

Local Definition point E S X p t W a b z :=
  let D1 := part E S X p t W a b z 1 in
  let D2 := part E S X p t W a b z 2 in
  let D3 := part E S X p t W a b z 3 in
  let k := id_ob W in let h := carried_one D1 in let j := carried_one D2 in
  let s1 := [k; W] in let s2 := [h; k; a; W] in let s3 := [j; h; k; b; a; W] in
  let c1 := carried_ D1 s1 in let d1 := drop_ D1 s1 in
  let c2 := carried_ D2 s2 in let d2 := drop_ D2 s2 in
  let f := thenm W E X a p in let g := thenm W S X b t in
  let A := on W X f in let B := on W X g in
  let l := Lc W W E X k a p c1 a h d1 in
  let r := Lc W W S X k b t c2 b j d2 in
  let l_unit := left_comparison W E X p a c1 h d1 (drop_one D1) in
  let r_unit := left_comparison W S X t b c2 j d2 (drop_one D2) in
  let u := unit_l W X f in let v' := unit_l W X g in
  let H := Hm W X A B in let q := carried_ D3 s3 in
  let moved l r := three (mH W X) A f g B l z r in
  let F1 := let w := wk 1 in three (mH (w W) (w X)) (w A) (w f) (w g) (w B) (v 0) (w z) (w v') in
  let F2 := let w := wk 1 in three (mH (w W) (w X)) (w A) (w f) (w g) (w B) (w l) (w z) (v 0) in
  glue H [q; wh W W X k f g z; moved u v'; moved l v'; moved l r]
    [(0, 1, carried_one D3); (1, 2, one_whisk W X f g z);
     (2, 3, cong H F1 true (eqm W X A f) u l l_unit);
     (3, 4, cong H F2 true (eqm W X B g) v' r r_unit)] 0 4.

Definition pullback_square_naturality E S X p t W a b z U e x k h j :=
  let w := wk 6 in
  con (ordinary_motive (eMor (prefix E S) [b; a; W]))
    (pullback_square_naturality_type (w E) (w S) (w X) (w p) (w t) (w W) (w a) (w b) (w z)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (point E S X p t W a b z) [j; h; k; x; e; U].

Local Definition parameters :=
  [second_type (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0);
   first_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 0);
   mapT (v 6) (v 2); mapT (v 1) (v 9); mapT (v 0) (v 9); star;
   eqm (v 2) (v 5) (thenm (v 2) (v 7) (v 5) (v 1) (v 4)) (thenm (v 2) (v 6) (v 5) (v 0) (v 3));
   mapT (v 1) (v 5); mapT (v 0) (v 5); star; mapT (v 2) (v 1); mapT (v 2) (v 0); star; star; star].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma parameters_formed : derivable [] (j_ctx parameters).
Proof. apply (run_sound [] 65 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma naturality_template :
  derivable [] (j_tm parameters
    (pullback_square_naturality (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (pullback_square_naturality_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof. apply (run_sound [] 78 _ _ parameters_formed). vm_compute. reflexivity. Qed.

Local Lemma part_substitution f E S X p t W a b z n : 0 < n < 4 ->
  cone_part_substituted f (part E S X p t W a b z n)
    (part (sub f E) (sub f S) (sub f X) (sub f p) (sub f t) (sub f W) (sub f a) (sub f b) (sub f z) n).
Proof.
  intro in_range. apply pull_part_at_substitution; [reflexivity|exact in_range].
Qed.

Local Lemma first_type_substitution f E S X p t W a b z U e k :
  sub_ty f (first_type E S X p t W a b z U e k) =
  first_type (sub f E) (sub f S) (sub f X) (sub f p) (sub f t) (sub f W) (sub f a) (sub f b) (sub f z)
    (sub f U) (sub f e) (sub f k).
Proof.
  unfold first_type. rewrite subst_eqm, subst_thenm.
  rewrite (carried_substitution _ _ _ (part_substitution f E S X p t W a b z 1 ltac:(lia))).
  reflexivity.
Qed.

Local Lemma second_type_substitution f E S X p t W a b z U e x k h :
  sub_ty f (second_type E S X p t W a b z U e x k h) =
  second_type (sub f E) (sub f S) (sub f X) (sub f p) (sub f t) (sub f W) (sub f a) (sub f b) (sub f z)
    (sub f U) (sub f e) (sub f x) (sub f k) (sub f h).
Proof.
  unfold second_type. rewrite subst_eqm, subst_thenm.
  rewrite (carried_substitution _ _ _ (part_substitution f E S X p t W a b z 2 ltac:(lia))).
  reflexivity.
Qed.

Local Lemma paste_substitution f E S X p t W a b z U e x k h j :
  sub f (pullback_square_paste E S X p t W a b z U e x k h j) =
  pullback_square_paste (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f W) (sub f a) (sub f b) (sub f z) (sub f U) (sub f e) (sub f x) (sub f k) (sub f h) (sub f j).
Proof.
  unfold pullback_square_paste. cbv zeta.
  rewrite subst_three, subst_mH, !subst_Lc, !subst_thenm.
  pose proof (part_substitution f E S X p t W a b z 1 ltac:(lia)) as first.
  pose proof (part_substitution f E S X p t W a b z 2 ltac:(lia)) as second.
  rewrite (carried_substitution _ _ _ first), (drop_substitution _ _ _ first).
  rewrite (carried_substitution _ _ _ second), (drop_substitution _ _ _ second).
  reflexivity.
Qed.

Local Lemma naturality_type_substitution f E S X p t W a b z U e x k h j :
  sub_ty f (pullback_square_naturality_type E S X p t W a b z U e x k h j) =
  pullback_square_naturality_type (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f W) (sub f a) (sub f b) (sub f z) (sub f U) (sub f e) (sub f x) (sub f k) (sub f h) (sub f j).
Proof.
  unfold pullback_square_naturality_type. rewrite subst_eqq, !subst_thenm, paste_substitution.
  rewrite (carried_substitution _ _ _ (part_substitution f E S X p t W a b z 3 ltac:(lia))).
  reflexivity.
Qed.

Local Lemma on_substitution f W X z : sub f (on W X z) = on (sub f W) (sub f X) (sub f z).
Proof. reflexivity. Qed.

Local Lemma left_comparison_substitution f W Y X p a c h d d_unit :
  sub f (left_comparison W Y X p a c h d d_unit) =
  left_comparison (sub f W) (sub f Y) (sub f X) (sub f p) (sub f a) (sub f c) (sub f h) (sub f d) (sub f d_unit).
Proof.
  unfold left_comparison. rewrite subst_glue, subst_hm. cbn [sub_args map].
  rewrite subst_cong, subst_eqm, !subst_Lc, !subst_glue, !subst_mH.
  rewrite !subst_identity, !subst_thenm, !on_substitution, !subst_thenm.
  repeat rewrite sub_wk_ambient. reflexivity.
Qed.

Local Lemma point_substitution f E S X p t W a b z :
  sub f (point E S X p t W a b z) =
  point (sub f E) (sub f S) (sub f X) (sub f p) (sub f t) (sub f W) (sub f a) (sub f b) (sub f z).
Proof.
  pose proof (part_substitution f E S X p t W a b z 1 ltac:(lia)) as first.
  pose proof (part_substitution f E S X p t W a b z 2 ltac:(lia)) as second.
  pose proof (part_substitution f E S X p t W a b z 3 ltac:(lia)) as third.
  unfold point. cbv beta iota zeta.
  rewrite subst_glue, subst_hm. cbn [sub_args map].
  rewrite !subst_cong, !subst_eqm, !subst_three, !subst_mH, !subst_Lc.
  rewrite !subst_identity, !subst_thenm, !on_substitution, !subst_thenm.
  rewrite !PasteSubstitution.subst_one_whisk, !subst_wh, !subst_identity, !subst_thenm, !subst_unit_l.
  repeat rewrite sub_wk_ambient.
  rewrite !subst_hm, !subst_Lc, !subst_unit_l, !on_substitution, !subst_identity, !subst_thenm.
  rewrite !left_comparison_substitution.
  rewrite !(carried_substitution _ _ _ first), !(carried_substitution _ _ _ second),
    !(carried_substitution _ _ _ third).
  rewrite !(drop_substitution _ _ _ first), !(drop_substitution _ _ _ second).
  rewrite (drop_one_substitution _ _ _ first), (drop_one_substitution _ _ _ second).
  cbn [sub_args map]. rewrite !(carried_one_substitution _ _ _ first),
    !(carried_one_substitution _ _ _ second), !(carried_one_substitution _ _ _ third).
  now rewrite !subst_identity.
Qed.

Local Lemma prefix_substitution f E S : sub_sg f (prefix E S) = prefix (sub f E) (sub f S).
Proof.
  unfold prefix.
  change (Sg Last [field (maps [v 1] (sub (up_sub 2 f) (wk 2 S))) [Some 1];
    field (maps [v 0] (sub (up_sub 1 f) (wk 1 E))) [Some 1]; carrier] =
    Sg Last [field (maps [v 1] (wk 2 (sub f S))) [Some 1]; field (maps [v 0] (wk 1 (sub f E))) [Some 1]; carrier]).
  now rewrite !sub_wk_ambient.
Qed.

Local Lemma naturality_substitution f E S X p t W a b z U e x k h j :
  sub f (pullback_square_naturality E S X p t W a b z U e x k h j) =
  pullback_square_naturality (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f W) (sub f a) (sub f b) (sub f z) (sub f U) (sub f e) (sub f x) (sub f k) (sub f h) (sub f j).
Proof.
  unfold pullback_square_naturality.
  rewrite subst_mor_con, prefix_substitution, point_substitution.
  change (sg_size (prefix E S) + sg_mor (prefix E S)) with 6.
  rewrite naturality_type_substitution, !sub_wk_ambient. reflexivity.
Qed.

Theorem pullback_square_naturality_typed Σ Γ E S X p t W a b z U e x k h j :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ b (mapT W S)) ->
  derivable Σ (j_tm Γ z (eqm W X (thenm W E X a p) (thenm W S X b t))) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ e (mapT U E)) ->
  derivable Σ (j_tm Γ x (mapT U S)) -> derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ h (first_type E S X p t W a b z U e k)) ->
  derivable Σ (j_tm Γ j (second_type E S X p t W a b z U e x k h)) ->
  derivable Σ (j_tm Γ (pullback_square_naturality E S X p t W a b z U e x k h j)
    (pullback_square_naturality_type E S X p t W a b z U e x k h j)).
Proof.
  intros checked E_type S_type X_type p_type t_type W_type a_type b_type z_type U_type e_type x_type k_type h_type j_type.
  pose proof (derivable_registry_extension [] Σ _ naturality_template) as template.
  set (args := [j; h; k; x; e; U; z; b; a; W; t; p; X; S; E]).
  assert (input : derivable Σ (j_sub Γ args parameters)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    apply arguments_ext_iff. split; [|now rewrite second_type_substitution].
    apply arguments_ext_iff. split; [|now rewrite first_type_substitution].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ E_type). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ input template) as instance.
  now rewrite naturality_substitution, naturality_type_substitution in instance.
Qed.
