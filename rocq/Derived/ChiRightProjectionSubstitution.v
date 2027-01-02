(* Substitution in the cone projected through a pullback of a fibration. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PullbackArrowProjectionSubstitution ConeSubstitution DirectedArrowEquality DirectedArrowPrecomposition
  DirectedPostcompositionPair FibrationSubstitution FibrationUnaryWhiskering LaxCommaProjectionTransport
  NamedTermSubstitution PasteSubstitution PullbackLiftTotalArrow PullbackRebasedArrowProjection UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution ChiRightConeRebase ChiRightProjectionFrame.

Local Opaque thenm postc pre glue pull_sg cone_beta.

Local Lemma map_type_substitution f W E :
  sub_ty f (mapT W E) = mapT (sub f W) (sub f E).
Proof. reflexivity. Qed.

Local Lemma post_pair_substitution f v s W U X j a b c m k :
  sub f (postcompose_directed_pair v s W U X j a b c m k) =
  postcompose_directed_pair v s (sub f W) (sub f U) (sub f X) (sub f j) (sub f a) (sub f b)
    (sub f c) (sub f m) (sub f k).
Proof. reflexivity. Qed.

Local Lemma arrow_transport_substitution f v s W X a b c A B C l m n z u k x y r p q :
  sub f (precompose_directed_transport v s W X a b c A B C l m n z u k x y r p q) =
  precompose_directed_transport v s (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f A) (sub f B) (sub f C)
    (sub f l) (sub f m) (sub f n) (sub f z) (sub f u) (sub f k) (sub f x) (sub f y) (sub f r) (sub f p) (sub f q).
Proof. reflexivity. Qed.

Local Lemma post_equation_substitution f v s W E X p a b z m k :
  sub f (post_lift_arrow_equation v s W E X p a b z m k) =
  post_lift_arrow_equation v s (sub f W) (sub f E) (sub f X) (sub f p)
    (sub f a) (sub f b) (sub f z) (sub f m) (sub f k).
Proof. unfold post_lift_arrow_equation. rewrite subst_gencoh. reflexivity. Qed.

Local Lemma projection_chain_substitution f v s W X a b z m k u l :
  sub f (LaxCommaProjectionTransport.chain v s W X a b z m k u l) =
  LaxCommaProjectionTransport.chain v s (sub f W) (sub f X) (sub f a) (sub f b)
    (sub f z) (sub f m) (sub f k) (sub f u) (sub f l).
Proof.
  unfold LaxCommaProjectionTransport.chain.
  rewrite subst_gencoh.
  reflexivity.
Qed.

Local Lemma projected_arrow_substitution f v s E S X p t V u uE src W h z m :
  sub f (pullback_chi_projected_cone_arrow v s E S X p t V u uE src W h z m) =
  pullback_chi_projected_cone_arrow v s (sub f E) (sub f S) (sub f X) (sub f p) (sub f t) (sub f V)
    (sub f u) (sub f uE) (sub f src) (sub f W) (sub f h) (sub f z) (sub f m).
Proof.
  cbv [pullback_chi_projected_cone_arrow ChiRightProjectionFrame.source_change ChiRightProjectionFrame.huE_on_cone ChiRightProjectionFrame.hu ChiRightProjectionFrame.zE_on_cone ChiRightProjectionFrame.U ChiRightProjectionFrame.P ChiRightProjectionFrame.e].
  rewrite move_arrow_substitution, source_change_substitution, UnaryWhiskeringEquations.post_lift_cell_substitution,
    subst_reflT, !map_type_substitution, !subst_thenm, !generator_substitution.
  reflexivity.
Qed.

Local Lemma right_change_shape W E S X p t b B r :
  PullbackRebasedArrowProjection.right W E S X p t b B r = PullbackRebasedArrowProjection.left W E S X p t b B r.
Proof.
  cbv [PullbackRebasedArrowProjection.right PullbackRebasedArrowProjection.left PullbackRebasedArrowProjection.square_right
    PullbackRebasedArrowProjection.square_left PullbackRebasedArrowProjection.left_square
    PullbackRebasedArrowProjection.right_square PullbackRebasedArrowProjection.aE PullbackRebasedArrowProjection.bE
    PullbackRebasedArrowProjection.aS PullbackRebasedArrowProjection.bS PullbackRebasedArrowProjection.l'
    PullbackRebasedArrowProjection.r'].
  reflexivity.
Qed.

Local Lemma right_square_change_substitution f W E S X p t b B r :
  sub f (PullbackRebasedArrowProjection.right W E S X p t b B r) =
  PullbackRebasedArrowProjection.right (sub f W) (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f b) (sub f B) (sub f r).
Proof.
  rewrite (right_change_shape W E S X p t b B r),
    (right_change_shape (sub f W) (sub f E) (sub f S) (sub f X) (sub f p) (sub f t) (sub f b) (sub f B) (sub f r)).
  apply pullback_left_square_change_substitution.
Qed.

Local Lemma projected_base_substitution f v s E S X p t V a aE dst W h z k :
  sub f (pullback_chi_projected_cone_base v s E S X p t V a aE dst W h z k) =
  pullback_chi_projected_cone_base v s (sub f E) (sub f S) (sub f X) (sub f p) (sub f t) (sub f V)
    (sub f a) (sub f aE) (sub f dst) (sub f W) (sub f h) (sub f z) (sub f k).
Proof.
  cbv [pullback_chi_projected_cone_base ChiRightProjectionFrame.onU ChiRightProjectionFrame.onS ChiRightProjectionFrame.onE ChiRightProjectionFrame.ha_on_cone ChiRightProjectionFrame.haE_on_cone ChiRightProjectionFrame.zE_on_cone ChiRightProjectionFrame.midpoint ChiRightProjectionFrame.finish ChiRightProjectionFrame.kX
    ChiRightProjectionFrame.refl_Z ChiRightProjectionFrame.lift_change_on_cone ChiRightProjectionFrame.post_t ChiRightProjectionFrame.U ChiRightProjectionFrame.P ChiRightProjectionFrame.e ChiRightProjectionFrame.q].
  rewrite move_arrow_substitution, !right_square_change_substitution, source_change_substitution,
    UnaryWhiskeringEquations.post_lift_cell_substitution, subst_reflT, !map_type_substitution, !subst_thenm, !generator_substitution.
  reflexivity.
Qed.

Local Lemma directed_pair_sequence_substitution f v s W X a b c m k :
  sub f (DirectedPostcompositionPair.seq_ v s W X a b c m k) =
  DirectedPostcompositionPair.seq_ v s (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f m) (sub f k).
Proof. apply ChiRightConeRebase.prefix_compose_substitution. Qed.

Local Lemma rebased_arrow_substitution f v s W E S X p t a b A B l r z :
  sub f (PullbackRebasedArrowProjection.rebased v s W E S X p t a b A B l r z) =
  PullbackRebasedArrowProjection.rebased v s (sub f W) (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f z).
Proof.
  cbv [PullbackRebasedArrowProjection.rebased PullbackRebasedArrowProjection.square_rebased PullbackRebasedArrowProjection.aE
    PullbackRebasedArrowProjection.bE PullbackRebasedArrowProjection.zE PullbackRebasedArrowProjection.U
    PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.P].
  rewrite move_arrow_substitution, UnaryWhiskeringEquations.post_lift_cell_substitution.
  now rewrite !subst_thenm, !generator_substitution.
Qed.

Local Lemma projected_equation_substitution f v s E S X p t V u a ell uE aE ellE src dst cmp W h z m k r :
  sub f (pullback_chi_projected_cone_equation v s E S X p t V u a ell uE aE ellE src dst cmp W h z m k r) =
  pullback_chi_projected_cone_equation v s (sub f E) (sub f S) (sub f X) (sub f p) (sub f t) (sub f V)
    (sub f u) (sub f a) (sub f ell) (sub f uE) (sub f aE) (sub f ellE) (sub f src) (sub f dst) (sub f cmp)
    (sub f W) (sub f h) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  cbv [pullback_chi_projected_cone_equation ChiRightProjectionFrame.eq_old ChiRightProjectionFrame.eq_m ChiRightProjectionFrame.eq_prefix ChiRightProjectionFrame.proj_p ChiRightProjectionFrame.posted_readback ChiRightProjectionFrame.prefix_readback
    ChiRightProjectionFrame.composite_S ChiRightProjectionFrame.posted_composite ChiRightProjectionFrame.composed_X ChiRightProjectionFrame.post_r ChiRightProjectionFrame.post_pair ChiRightProjectionFrame.good_m ChiRightProjectionFrame.good_prefix ChiRightProjectionFrame.rebased_prefix ChiRightProjectionFrame.projected_prefix
    ChiRightProjectionFrame.moved_prefix ChiRightProjectionFrame.old_m ChiRightProjectionFrame.old_prefix ChiRightProjectionFrame.old_lift ChiRightProjectionFrame.new_prefix ChiRightProjectionFrame.mX ChiRightProjectionFrame.pX ChiRightProjectionFrame.kX ChiRightProjectionFrame.onU ChiRightProjectionFrame.onS ChiRightProjectionFrame.onE ChiRightProjectionFrame.post_t ChiRightProjectionFrame.post_q ChiRightProjectionFrame.start ChiRightProjectionFrame.midpoint ChiRightProjectionFrame.finish
    ChiRightProjectionFrame.source_change ChiRightProjectionFrame.lift_change_on_cone ChiRightProjectionFrame.refl_Z ChiRightProjectionFrame.hu ChiRightProjectionFrame.ha_on_cone ChiRightProjectionFrame.huE_on_cone ChiRightProjectionFrame.haE_on_cone ChiRightProjectionFrame.zE_on_cone ChiRightProjectionFrame.U ChiRightProjectionFrame.P ChiRightProjectionFrame.e ChiRightProjectionFrame.q ChiRightProjectionFrame.seq].
  rewrite arrow_transport_substitution, arrow_chain_substitution, projection_chain_substitution.
  rewrite !rebased_projection_substitution, !post_equation_substitution, post_pair_substitution, prefix_projection_substitution.
  rewrite !rebased_arrow_substitution.
  rewrite !move_arrow_substitution, !right_square_change_substitution, !source_change_substitution.
  rewrite !directed_pair_sequence_substitution, !UnaryWhiskeringEquations.post_lift_cell_substitution.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution, !projected_arrow_substitution.
  rewrite !directed_pair_sequence_substitution.
  rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  rewrite !rebased_arrow_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution, !source_change_substitution.
  rewrite !subst_reflT, !map_type_substitution.
  rewrite !subst_thenm, !generator_substitution.
  reflexivity.
Qed.

Theorem pullback_projected_right_cone_substitution f v s E S X p t V u a ell uE aE ellE src dst cmp W h z m k r :
  sub f (pullback_chi_project_cone v s E S X p t V u a ell uE aE ellE src dst cmp W h z m k r) =
  pullback_chi_project_cone v s (sub f E) (sub f S) (sub f X) (sub f p) (sub f t) (sub f V)
    (sub f u) (sub f a) (sub f ell) (sub f uE) (sub f aE) (sub f ellE) (sub f src) (sub f dst) (sub f cmp)
    (sub f W) (sub f h) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  unfold pullback_chi_project_cone, ChiRightProjectionFrame.projected_right_signature, ChiRightProjectionFrame.projected_right_args.
  cbn [sub tr_tm map]. fold sub sub_sg.
  rewrite rsg_substitution, projected_equation_substitution, projected_base_substitution, projected_arrow_substitution.
  cbv [ChiRightProjectionFrame.zE_on_cone ChiRightProjectionFrame.U ChiRightProjectionFrame.P ChiRightProjectionFrame.e]. now rewrite subst_thenm, !generator_substitution.
Qed.
