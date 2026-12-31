(* The directed comparison in a two-legged lax-comma cone. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConePartsSubstitution ConeSubstitution
  DirectedIdentityMove FibrationSubstitution PasteSubstitution Presupposition PullConeSubstitution RunSound
  SignatureOverCellPartsSubstitution StructureSourceSubstitution SelfPullDataSubstitution
  SourceSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition prefix E X := Sg Last
  [field (mapT (v 1) (wk 2 X)) [Some 1]; field (mapT (v 0) (wk 1 E)) [Some 1]; carrier].
Local Definition part variance side E X p W e x z n :=
  part_at (comma_sg variance side E X p) [z; x; e; W] n.
Local Definition on W X z := thenm W W X (id_ob W) z.
Local Definition drop_identity W X z c h :=
  glue (mH W X) [c; on W X z; z] [(0, 1, h); (1, 2, unit_l W X z)] 0 2.

Local Definition first_type variance side E X p W e x z U t k :=
  eqm W E (carried_ (part variance side E X p W e x z 1) [k; U]) (thenm W U E k t).
Local Definition second_type variance side E X p W e x z U t u k h :=
  eqm W X (carried_ (part variance side E X p W e x z 2) [h; k; t; U]) (thenm W U X k u).

Local Definition move_lax variance side W X a b A B l r z :=
  match variance with
  | Cocart => move_unary_arrow (gap_at side) W X a b A B l r z
  | Cart => move_unary_arrow (gap_at side) W X b a B A r l z
  end.

Definition lax_comma_moved_arrow variance side E X p W e x z U t u k h j :=
  let D1 := part variance side E X p W e x z 1 in
  let D2 := part variance side E X p W e x z 2 in
  let s1 := [k; U] in let s2 := [h; k; t; U] in
  let a := thenm W E X e p in let A := thenm W U X k (thenm U E X t p) in
  let B := thenm W U X k u in
  let L := Lc W U E X k t p (carried_ D1 s1) e h (drop_ D1 s1) in
  let R := span (mH W X) (carried_ D2 s2) B x j (drop_ D2 s2) in
  move_lax variance side W X a x A B L R z.

Definition lax_comma_moved_arrow_type variance side E X p W e x z U t u k h j :=
  let A := thenm W U X k (thenm U E X t p) in let B := thenm W U X k u in
  eqT (arrv variance side W X A B)
    (carried_ (part variance side E X p W e x z 3) [j; h; k; u; t; U])
    (lax_comma_moved_arrow variance side E X p W e x z U t u k h j).

Local Definition left_comparison W E X p e c h d d_unit :=
  let A := on W X (thenm W E X e p) in let a := thenm W E X e p in
  let L1 := Lc W W E X (id_ob W) e p c e h d in
  let L2 := Lc W W E X (id_ob W) e p c e h (drop_identity W E e c h) in
  let F := let w := wk 1 in Lc (w W) (w W) (w E) (w X) (id_ob (w W))
    (w e) (w p) (w c) (w e) (w h) (v 0) in
  let H := Hm W X A a in
  glue H [L1; L2; unit_l W X a]
    [(0, 1, cong H F false (eqm W E c e) d (drop_identity W E e c h) d_unit);
     (1, 2, L_one W E X e p c h)] 0 2.

Local Definition right_unit W X x c h :=
  let B := on W X x in
  let d := drop_identity W X x c h in
  gencoh [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 3) (on (v 0) (v 1) (v 2))]
    (let r := on (v 0) (v 1) (v 2) in
     eqq (v 0) (v 1) r (v 2)
       (span (mH (v 0) (v 1)) (v 3) r (v 2) (v 4)
          (drop_identity (v 0) (v 1) (v 2) (v 3) (v 4)))
       (unit_l (v 0) (v 1) (v 2))) [W; X; x; c; h].

Local Definition right_comparison W X x c h d d_unit :=
  let B := on W X x in
  let D := drop_identity W X x c h in
  let R1 := span (mH W X) c B x h d in
  let R2 := span (mH W X) c B x h D in
  let F := let w := wk 1 in span (mH (w W) (w X)) (w c) (w B) (w x) (w h) (v 0) in
  let H := Hm W X B x in
  glue H [R1; R2; unit_l W X x]
    [(0, 1, cong H F false (eqm W X c x) d D d_unit);
     (1, 2, right_unit W X x c h)] 0 2.

Local Definition point variance side E X p W e x z :=
  let D1 := part variance side E X p W e x z 1 in
  let D2 := part variance side E X p W e x z 2 in
  let D3 := part variance side E X p W e x z 3 in
  let k := id_ob W in let h := carried_one D1 in let j := carried_one D2 in
  let s1 := [k; W] in let s2 := [h; k; e; W] in let s3 := [j; h; k; x; e; W] in
  let c1 := carried_ D1 s1 in let d1 := drop_ D1 s1 in
  let c2 := carried_ D2 s2 in let d2 := drop_ D2 s2 in
  let a := thenm W E X e p in let A := on W X a in let B := on W X x in
  let L := Lc W W E X k e p c1 e h d1 in let R := span (mH W X) c2 B x j d2 in
  let l := left_comparison W E X p e c1 h d1 (drop_one D1) in
  let r := right_comparison W X x c2 j d2 (drop_one D2) in
  let q := carried_ D3 s3 in let q_id := carried_one D3 in
  match variance with
  | Cocart => directed_identity_move side W X a x z L R l r q q_id
  | Cart => directed_identity_move side W X x a z R L r l q q_id
  end.

Definition lax_comma_natural_arrow variance side E X p W e x z U t u k h j :=
  let w := wk 6 in
  con (ordinary_motive (eMor (prefix E X) [x; e; W]))
    (lax_comma_moved_arrow_type variance side (w E) (w X) (w p) (w W) (w e) (w x) (w z)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (point variance side E X p W e x z) [j; h; k; u; t; U].

Local Definition parameters variance side :=
  [second_type variance side (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0);
   first_type variance side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 0);
   mapT (v 6) (v 2); mapT (v 1) (v 7); mapT (v 0) (v 7); star;
   arrv variance side (v 2) (v 4) (thenm (v 2) (v 5) (v 4) (v 1) (v 3)) (v 0);
   mapT (v 1) (v 3); mapT (v 0) (v 3); star; mapT (v 1) (v 0); star; star].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma parameters_formed variance side : derivable [] (j_ctx (parameters variance side)).
Proof.
  apply (run_sound [] 65 [] _ empty_context). destruct variance, side; vm_compute; reflexivity.
Qed.

Local Lemma natural_arrow_template variance side :
  derivable [] (j_tm (parameters variance side)
    (lax_comma_natural_arrow variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (lax_comma_moved_arrow_type variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  apply (run_sound [] 74 _ _ (parameters_formed variance side)).
  destruct variance, side.
  - abstract (vm_compute; reflexivity).
  - abstract (vm_compute; reflexivity).
  - abstract (vm_compute; reflexivity).
  - abstract (vm_compute; reflexivity).
Qed.

Local Lemma part_substitution f variance side E X p W e x z n : 0 < n < 4 ->
  cone_part_substituted f (part variance side E X p W e x z n)
    (part variance side (sub f E) (sub f X) (sub f p) (sub f W) (sub f e) (sub f x) (sub f z) n).
Proof.
  intro in_range. unfold part. rewrite <- comma_sig_substitution.
  change [sub f z; sub f x; sub f e; sub f W] with (sub_args f [z; x; e; W]).
  apply PullConeSubstitution.part_at_carrier_cone_substitution.
  - apply SignatureOverCellPartsSubstitution.comma_signature_carrier_cone.
  - now destruct variance, side.
  - now destruct variance, side.
Qed.

Local Lemma first_type_substitution f variance side E X p W e x z U t k :
  sub_ty f (first_type variance side E X p W e x z U t k) =
  first_type variance side (sub f E) (sub f X) (sub f p) (sub f W) (sub f e) (sub f x) (sub f z)
    (sub f U) (sub f t) (sub f k).
Proof.
  unfold first_type. rewrite subst_eqm, subst_thenm.
  rewrite (carried_substitution _ _ _ (part_substitution f variance side E X p W e x z 1 ltac:(lia))).
  reflexivity.
Qed.

Local Lemma second_type_substitution f variance side E X p W e x z U t u k h :
  sub_ty f (second_type variance side E X p W e x z U t u k h) =
  second_type variance side (sub f E) (sub f X) (sub f p) (sub f W) (sub f e) (sub f x) (sub f z)
    (sub f U) (sub f t) (sub f u) (sub f k) (sub f h).
Proof.
  unfold second_type. rewrite subst_eqm, subst_thenm.
  rewrite (carried_substitution _ _ _ (part_substitution f variance side E X p W e x z 2 ltac:(lia))).
  reflexivity.
Qed.

Local Lemma move_lax_substitution f variance side W X a b A B l r z :
  sub f (move_lax variance side W X a b A B l r z) =
  move_lax variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f A) (sub f B)
    (sub f l) (sub f r) (sub f z).
Proof. destruct variance; apply move_unary_arrow_substitution. Qed.

Local Lemma moved_arrow_substitution f variance side E X p W e x z U t u k h j :
  sub f (lax_comma_moved_arrow variance side E X p W e x z U t u k h j) =
  lax_comma_moved_arrow variance side (sub f E) (sub f X) (sub f p) (sub f W) (sub f e) (sub f x) (sub f z)
    (sub f U) (sub f t) (sub f u) (sub f k) (sub f h) (sub f j).
Proof.
  unfold lax_comma_moved_arrow. cbv zeta.
  rewrite move_lax_substitution, subst_Lc, SelfPullDataSubstitution.subst_span, subst_mH, !subst_thenm.
  pose proof (part_substitution f variance side E X p W e x z 1 ltac:(lia)) as first.
  pose proof (part_substitution f variance side E X p W e x z 2 ltac:(lia)) as second.
  rewrite (carried_substitution _ _ _ first), (drop_substitution _ _ _ first).
  rewrite (carried_substitution _ _ _ second), (drop_substitution _ _ _ second).
  reflexivity.
Qed.

Local Lemma moved_arrow_type_substitution f variance side E X p W e x z U t u k h j :
  sub_ty f (lax_comma_moved_arrow_type variance side E X p W e x z U t u k h j) =
  lax_comma_moved_arrow_type variance side (sub f E) (sub f X) (sub f p) (sub f W) (sub f e) (sub f x) (sub f z)
    (sub f U) (sub f t) (sub f u) (sub f k) (sub f h) (sub f j).
Proof.
  unfold lax_comma_moved_arrow_type. rewrite subst_eqT, moved_arrow_substitution.
  rewrite (carried_substitution _ _ _ (part_substitution f variance side E X p W e x z 3 ltac:(lia))).
  destruct variance; cbn [arrv cellT sub_ty tr_ty]; fold sub; now rewrite !subst_thenm.
Qed.

Local Lemma on_substitution f W X z : sub f (on W X z) = on (sub f W) (sub f X) (sub f z).
Proof. reflexivity. Qed.

Local Lemma drop_identity_substitution f W X z c h :
  sub f (drop_identity W X z c h) = drop_identity (sub f W) (sub f X) (sub f z) (sub f c) (sub f h).
Proof. unfold drop_identity. now rewrite subst_glue, subst_mH. Qed.

Local Lemma left_comparison_substitution f W E X p e c h d d_unit :
  sub f (left_comparison W E X p e c h d d_unit) =
  left_comparison (sub f W) (sub f E) (sub f X) (sub f p) (sub f e) (sub f c) (sub f h) (sub f d) (sub f d_unit).
Proof.
  unfold left_comparison. rewrite subst_glue, subst_hm. cbn [sub_args map].
  rewrite subst_cong, subst_eqm, !subst_Lc, !drop_identity_substitution.
  rewrite !subst_identity, !subst_thenm, !on_substitution, !subst_thenm.
  repeat rewrite sub_wk_ambient. reflexivity.
Qed.

Local Lemma right_comparison_substitution f W X x c h d d_unit :
  sub f (right_comparison W X x c h d d_unit) =
  right_comparison (sub f W) (sub f X) (sub f x) (sub f c) (sub f h) (sub f d) (sub f d_unit).
Proof.
  unfold right_comparison. rewrite subst_glue, subst_hm. cbn [sub_args map].
  rewrite subst_cong, subst_eqm, !SelfPullDataSubstitution.subst_span, !subst_mH, !on_substitution, !drop_identity_substitution.
  repeat rewrite sub_wk_ambient. reflexivity.
Qed.

Local Lemma directed_identity_move_substitution f side W X a b z l r u_l u_r q q_id :
  sub f (directed_identity_move side W X a b z l r u_l u_r q q_id) =
  directed_identity_move side (sub f W) (sub f X) (sub f a) (sub f b) (sub f z)
    (sub f l) (sub f r) (sub f u_l) (sub f u_r) (sub f q) (sub f q_id).
Proof. reflexivity. Qed.

Local Lemma point_substitution f variance side E X p W e x z :
  sub f (point variance side E X p W e x z) =
  point variance side (sub f E) (sub f X) (sub f p) (sub f W) (sub f e) (sub f x) (sub f z).
Proof.
  pose proof (part_substitution f variance side E X p W e x z 1 ltac:(lia)) as first.
  pose proof (part_substitution f variance side E X p W e x z 2 ltac:(lia)) as second.
  pose proof (part_substitution f variance side E X p W e x z 3 ltac:(lia)) as third.
  unfold point. destruct variance; cbv beta iota zeta.
  all: rewrite directed_identity_move_substitution, !subst_thenm, !subst_Lc, !SelfPullDataSubstitution.subst_span,
    !subst_mH, !on_substitution.
  all: rewrite left_comparison_substitution, right_comparison_substitution.
  all: rewrite !(carried_substitution _ _ _ first), !(carried_substitution _ _ _ second),
    !(carried_substitution _ _ _ third).
  all: rewrite !(drop_substitution _ _ _ first), !(drop_substitution _ _ _ second).
  all: rewrite (drop_one_substitution _ _ _ first), (drop_one_substitution _ _ _ second).
  all: cbn [sub_args map]; rewrite !(carried_one_substitution _ _ _ first),
    !(carried_one_substitution _ _ _ second), !(carried_one_substitution _ _ _ third).
  all: reflexivity.
Qed.

Local Lemma prefix_substitution f E X : sub_sg f (prefix E X) = prefix (sub f E) (sub f X).
Proof.
  unfold prefix.
  change (Sg Last [field (maps [v 1] (sub (up_sub 2 f) (wk 2 X))) [Some 1];
    field (maps [v 0] (sub (up_sub 1 f) (wk 1 E))) [Some 1]; carrier] =
    Sg Last [field (maps [v 1] (wk 2 (sub f X))) [Some 1]; field (maps [v 0] (wk 1 (sub f E))) [Some 1]; carrier]).
  now rewrite !sub_wk_ambient.
Qed.

Local Lemma natural_arrow_substitution f variance side E X p W e x z U t u k h j :
  sub f (lax_comma_natural_arrow variance side E X p W e x z U t u k h j) =
  lax_comma_natural_arrow variance side (sub f E) (sub f X) (sub f p) (sub f W) (sub f e) (sub f x) (sub f z)
    (sub f U) (sub f t) (sub f u) (sub f k) (sub f h) (sub f j).
Proof.
  unfold lax_comma_natural_arrow.
  rewrite subst_mor_con, prefix_substitution, point_substitution.
  change (sg_size (prefix E X) + sg_mor (prefix E X)) with 6.
  rewrite moved_arrow_type_substitution, !sub_wk_ambient. reflexivity.
Qed.

Theorem lax_comma_natural_arrow_typed Σ Γ variance side E X p W e x z U t u k h j :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ e (mapT W E)) -> derivable Σ (j_tm Γ x (mapT W X)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X (thenm W E X e p) x)) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ t (mapT U E)) ->
  derivable Σ (j_tm Γ u (mapT U X)) -> derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ h (first_type variance side E X p W e x z U t k)) ->
  derivable Σ (j_tm Γ j (second_type variance side E X p W e x z U t u k h)) ->
  derivable Σ (j_tm Γ (lax_comma_natural_arrow variance side E X p W e x z U t u k h j)
    (lax_comma_moved_arrow_type variance side E X p W e x z U t u k h j)).
Proof.
  intros checked E_type X_type p_type W_type e_type x_type z_type U_type t_type u_type k_type h_type j_type.
  pose proof (natural_arrow_template variance side) as template.
  apply (derivable_registry_extension [] Σ) in template.
  set (args := [j; h; k; u; t; U; z; x; e; W; p; X; E]).
  assert (input : derivable Σ (j_sub Γ args (parameters variance side))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    apply arguments_ext_iff. split; [|now rewrite second_type_substitution].
    apply arguments_ext_iff. split; [|now rewrite first_type_substitution].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ E_type). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ input template) as instance.
  now rewrite natural_arrow_substitution, moved_arrow_type_substitution in instance.
Qed.
