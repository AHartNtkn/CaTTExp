(* Rebase the directed comma cell along a map of its source (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FullStarCommaPoint FamilyCommaTransportTemplate
  TransportDirectedCoherences UnaryArrowTransport.
From CaTTExp.Facts Require Import ConeSubstitution Def19FamilyBoundaryActions FibrationSubstitution
  DirectedArrowEquality NamedTermSubstitution PasteSubstitution Presupposition PullbackPairProjection
  RenamingSound ResultTypeFormation SourceSubstitution SquareResultCongruence TypedRenaming PullbackSquarePastingLaws SubstitutionJudgment.
Import ListNotations.

Definition move_oriented v s W X a b A B l r z :=
  match v with
  | Cocart => move_unary_arrow (gap_at s) W X a b A B l r z
  | Cart => move_unary_arrow (gap_at s) W X b a B A r l z
  end.

Definition prefix_oriented v s W M X k a b r :=
  term (pre W k (celv v s M X a b r)).

Definition full_star_changed_source_type v s W M S_ X k d u w z square r q h z' j :=
  let old_left := thenm W M X k z in
  let old_right := thenm W M X k (thenm M S_ X d w) in
  let new_right := thenm W S_ X q w in
  let bridge := base_end W M S_ X k d q h w in
  let start := reverse_map_equality W X old_left z' j in
  let finish := reverse_map_equality W X old_right new_right bridge in
  let phi := full_star_comma_point_arrow v s M S_ X d z u w square r in
  let old := prefix_oriented v s W M X k z (thenm M S_ X d w) phi in
  let square' := changed_source_square W M S_ X k d u z square q h z' j in
  eqT (arrv v s W X z' new_right)
    (move_oriented v s W X old_left old_right z' new_right start finish old)
    (full_star_comma_point_arrow v s W S_ X q z' u w square' r).

Local Definition source_parameters v s :=
  [star; star; star; star;
   maps [var 0] (var 1); maps [var 1] (var 2);
   maps [var 2] (var 3); maps [var 2] (var 3); maps [var 1] (var 3);
   eqm (var 1) (var 3) (var 8) (thenm (var 1) (var 2) (var 3) (var 5) (var 6));
   oriented_map_cell To v s (var 2) (var 3) (var 6) (var 7);
   maps [var 0] (var 2);
   eqm (var 0) (var 2) (thenm (var 0) (var 1) (var 2) (var 4) (var 5)) (var 11);
   maps [var 0] (var 3);
   eqm (var 0) (var 3) (thenm (var 0) (var 1) (var 3) (var 4) (var 8)) (var 13)].

Definition full_star_change_source v s W M S_ X k d u w z square r q h z' j :=
  let i := var in
  gencoh (source_parameters v s)
    (full_star_changed_source_type v s (i 0) (i 1) (i 2) (i 3) (i 4) (i 5)
      (i 6) (i 7) (i 8) (i 9) (i 10) (i 11) (i 12) (i 13) (i 14))
    [W; M; S_; X; k; d; u; w; z; square; r; q; h; z'; j].

Lemma point_arrow_substitution f v s P S_ X z ep u w c r :
  sub f (full_star_comma_point_arrow v s P S_ X z ep u w c r) =
  full_star_comma_point_arrow v s (sub f P) (sub f S_) (sub f X) (sub f z)
    (sub f ep) (sub f u) (sub f w) (sub f c) (sub f r).
Proof. unfold full_star_comma_point_arrow. now rewrite subst_gencoh. Qed.

Local Lemma changed_source_square_substitution f W M S_ X k d u z square q h z' j :
  sub f (changed_source_square W M S_ X k d u z square q h z' j) =
  changed_source_square (sub f W) (sub f M) (sub f S_) (sub f X) (sub f k)
    (sub f d) (sub f u) (sub f z) (sub f square) (sub f q) (sub f h) (sub f z') (sub f j).
Proof.
  unfold changed_source_square. cbn zeta.
  rewrite subst_glue, filler_h1_substitution. cbn [sub_args map].
  now rewrite filler_base_end_substitution, subst_wh, !subst_thenm.
Qed.

Local Lemma changed_source_type_substitution f v s W M S_ X k d u w z square r q h z' j :
  sub_ty f (full_star_changed_source_type v s W M S_ X k d u w z square r q h z' j) =
  full_star_changed_source_type v s (sub f W) (sub f M) (sub f S_) (sub f X) (sub f k)
    (sub f d) (sub f u) (sub f w) (sub f z) (sub f square) (sub f r) (sub f q)
    (sub f h) (sub f z') (sub f j).
Proof.
  unfold full_star_changed_source_type, move_oriented, prefix_oriented. cbn zeta.
  rewrite subst_eqT.
  pose proof (f_equal term (pre_celv_substitution f v s W k M X z (thenm M S_ X d w)
    (full_star_comma_point_arrow v s M S_ X d z u w square r))) as prefix.
  change (sub f (term (pre W k (celv v s M X z (thenm M S_ X d w)
    (full_star_comma_point_arrow v s M S_ X d z u w square r)))) =
    term (pre (sub f W) (sub f k) (celv v s (sub f M) (sub f X) (sub f z)
      (sub f (thenm M S_ X d w)) (sub f (full_star_comma_point_arrow v s M S_ X d z u w square r))))) in prefix.
  destruct v; rewrite move_unary_arrow_substitution, prefix,
    !reverse_map_equality_substitution, filler_base_end_substitution,
    !point_arrow_substitution, changed_source_square_substitution, !subst_thenm; reflexivity.
Qed.

Local Definition source_template_type v s :=
  full_star_changed_source_type v s (var 14) (var 13) (var 12) (var 11)
    (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma source_template_formed v s :
  Check.run [] 40 [] (j_ty (tel_ctx (source_parameters v s)) (source_template_type v s)) = Check.fine.
Proof. destruct v, s; vm_compute; reflexivity. Qed.

Local Lemma source_template_coherent v s :
  Decide.coherent_b 30 (tel_ctx (source_parameters v s)) (source_template_type v s) = true.
Proof. destruct v, s; vm_compute; reflexivity. Qed.

Theorem full_star_change_source_typed Σ Γ v s W M S_ X k d u w z square r q h z' j :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ M star) ->
  derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W M)) -> derivable Σ (j_tm Γ d (mapT M S_)) ->
  derivable Σ (j_tm Γ u (mapT S_ X)) -> derivable Σ (j_tm Γ w (mapT S_ X)) ->
  derivable Σ (j_tm Γ z (mapT M X)) ->
  derivable Σ (j_tm Γ square (eqm M X z (thenm M S_ X d u))) ->
  derivable Σ (j_tm Γ r (oriented_map_cell To v s S_ X u w)) ->
  derivable Σ (j_tm Γ q (mapT W S_)) ->
  derivable Σ (j_tm Γ h (eqm W S_ (thenm W M S_ k d) q)) ->
  derivable Σ (j_tm Γ z' (mapT W X)) ->
  derivable Σ (j_tm Γ j (eqm W X (thenm W M X k z) z')) ->
  derivable Σ (j_tm Γ (full_star_change_source v s W M S_ X k d u w z square r q h z' j)
    (full_star_changed_source_type v s W M S_ X k d u w z square r q h z' j)).
Proof.
  intros W_type M_type S_type X_type k_type d_type u_type w_type z_type square_type r_type
    q_type h_type z'_type j_type.
  set (A := source_template_type v s).
  set (args := [j; z'; h; q; r; square; z; w; u; d; k; X; S_; M; W]).
  assert (result : A[^args] = full_star_changed_source_type v s W M S_ X k d u w z square r q h z' j).
  { unfold A, source_template_type. now rewrite changed_source_type_substitution. }
  rewrite <- result.
  assert (displayed : full_star_change_source v s W M S_ X k d u w z square r q h z' j =
    coh (tel_ctx (source_parameters v s)) A args).
  { unfold full_star_change_source, gencoh.
    change (coh (tel_ctx (source_parameters v s))
      (lower_ty 15 (full_star_changed_source_type v s (var 0) (var 1) (var 2) (var 3)
        (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14)))
      args = coh (tel_ctx (source_parameters v s)) A args).
    unfold lower_ty. rewrite Substitution.ren_ty_as_sub, changed_source_type_substitution. reflexivity. }
  rewrite displayed. apply (checked_pasting_coherence _ _ _ _ _ 40 30).
  - apply source_template_formed.
  - apply source_template_coherent.
  - unfold args, source_parameters. destruct v, s;
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

(* Congruence of the comma arrow in its pullback square. This is the
   projected contraction used by transport source change. *)
Definition full_star_comma_square_congruence_type v s W S_ X d z u w square square' r :=
  eqT (arrv v s W X z (thenm W S_ X d w))
    (full_star_comma_point_arrow v s W S_ X d z u w square r)
    (full_star_comma_point_arrow v s W S_ X d z u w square' r).

Definition full_star_comma_square_congruence v s W S_ X d z u w square square' r comparison :=
  let A := eqm W X z (thenm W S_ X d u) in
  let B := arrv v s W X z (thenm W S_ X d w) in
  let shift := wk 1 in
  projected_congruence A B square
    (full_star_comma_point_arrow v s (shift W) (shift S_) (shift X) (shift d)
      (shift z) (shift u) (shift w) (var 0) (shift r))
    square' comparison.

Theorem full_star_comma_square_congruence_typed Σ Γ v s W S_ X d z u w square square' r comparison :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ S_ star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ d (mapT W S_)) ->
  derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ u (mapT S_ X)) -> derivable Σ (j_tm Γ w (mapT S_ X)) ->
  derivable Σ (j_tm Γ square (eqm W X z (thenm W S_ X d u))) ->
  derivable Σ (j_tm Γ square' (eqm W X z (thenm W S_ X d u))) ->
  derivable Σ (j_tm Γ r (oriented_map_cell To v s S_ X u w)) ->
  derivable Σ (j_tm Γ comparison (eqT (eqm W X z (thenm W S_ X d u)) square square')) ->
  derivable Σ (j_tm Γ (full_star_comma_square_congruence v s W S_ X d z u w square square' r comparison)
    (full_star_comma_square_congruence_type v s W S_ X d z u w square square' r)).
Proof.
  intros checked W_type S_type X_type d_type z_type u_type w_type square_type square'_type r_type comparison_type.
  set (A := eqm W X z (thenm W S_ X d u)).
  set (B := arrv v s W X z (thenm W S_ X d w)).
  set (body := full_star_comma_point_arrow v s (wk 1 W) (wk 1 S_) (wk 1 X) (wk 1 d)
    (wk 1 z) (wk 1 u) (wk 1 w) (var 0) (wk 1 r)).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked square_type)) as A_type.
  pose proof (full_star_comma_point_arrow_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type S_type X_type d_type z_type u_type w_type square_type r_type) as arrow_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked arrow_type)) as B_type.
  assert (ctx : derivable Σ (j_ctx (A :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  assert (body_type : derivable Σ (j_tm (A :: Γ) body (wk_ty 1 B))).
  { pose proof (variable_derivable Σ _ 0 A ctx eq_refl) as input.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked ctx W_type) as W'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked ctx S_type) as S'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked ctx X_type) as X'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked ctx d_type) as d'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked ctx z_type) as z'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked ctx u_type) as u'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked ctx w_type) as w'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked ctx r_type) as r'.
    destruct v.
    - exact (full_star_comma_point_arrow_typed Σ (A :: Γ) Cocart s _ _ _ _ _ _ _ _ _
        W' S' X' d' z' u' w' input r').
    - exact (full_star_comma_point_arrow_typed Σ (A :: Γ) Cart s _ _ _ _ _ _ _ _ _
        W' S' X' d' z' u' w' input r'). }
  assert (gap : derivable Σ (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side; cbn; auto|constructor]).
  assert (reflexive : forall t, derivable Σ (j_tm Γ t B) -> derivable Σ (j_tm Γ (reflT B t) (eqT B t t))).
  { intros t t_type. exact (DirectedArrowEquality.directed_arrow_refl_typed Σ Γ v s W X z
      (thenm W S_ X d w) t checked t_type). }
  pose proof (constant_result_congruence_typed Σ Γ 1 A B body square square' comparison checked A_type B_type
    gap reflexive body_type square_type square'_type comparison_type) as image.
  unfold body in image. rewrite !point_arrow_substitution in image.
  pose proof (SourceSubstitution.subst_args_cancel_wk [square]) as at_square.
  pose proof (SourceSubstitution.subst_args_cancel_wk [square']) as at_square'.
  cbn [length] in at_square, at_square'. rewrite !at_square, !at_square' in image.
  exact image.
Qed.
