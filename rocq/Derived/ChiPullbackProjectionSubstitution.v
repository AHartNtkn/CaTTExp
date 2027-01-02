(* Substitution in the component comparisons along a pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DirectedArrowEquality
  DirectedEndpointSpanCancellation DirectedEndpointTransportLaws DirectedEndpointTransportPasting DirectedEndpointTransportComposition
  DirectedLiftTransportComposition DirectedPostcompositionEquality
  FibrationSubstitution FibrationUnaryWhiskering LiftArrowTransformEquations LaxCommaProjectionTransport
  MovedArrowPostcomposition MovedArrowPrecomposition NamedTermSubstitution PasteSubstitution
  PullConeSubstitution PullbackArrowProjectionAgreement PullbackChiPrefixProjection PullbackLiftTotalArrow PullbackRebasedArrowProjection
  CylinderEvaluationPostcomposition PullbackConeBaseNaturality PullbackSquareAt SelfPullDataSubstitution UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations UnaryWhiskeringInterchange.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution.

Lemma source_change_substitution f W V U E h a b e cmp :
  sub f (pullback_chi_source_change W V U E h a b e cmp) =
  pullback_chi_source_change (sub f W) (sub f V) (sub f U) (sub f E) (sub f h) (sub f a) (sub f b) (sub f e) (sub f cmp).
Proof.
  unfold pullback_chi_source_change, unary_map_span.
  cbn [sub tr_tm map]. fold sub.
  now rewrite subst_wh, reverse_map_equality_substitution, subst_assoc3, !subst_thenm.
Qed.

Local Lemma transport_equation_substitution f v s W X a b A B l r z m k :
  sub f (lift_transport_arrow_equation v s W X a b A B l r z m k) =
  lift_transport_arrow_equation v s (sub f W) (sub f X) (sub f a) (sub f b) (sub f A) (sub f B)
    (sub f l) (sub f r) (sub f z) (sub f m) (sub f k).
Proof.
  unfold lift_transport_arrow_equation, directed_endpoint_transport_congruence.
  rewrite subst_gencoh. cbn [sub_args map].
  now rewrite !subst_reflT, !subst_eqm.
Qed.

Local Lemma whisk_interchange_substitution f v s W U E X h a b z p :
  sub f (lift_arrow_whiskering_interchange v s W U E X h a b z p) =
  lift_arrow_whiskering_interchange v s (sub f W) (sub f U) (sub f E) (sub f X)
    (sub f h) (sub f a) (sub f b) (sub f z) (sub f p).
Proof.
  destruct v; unfold lift_arrow_whiskering_interchange, unary_whiskering_interchange;
    rewrite subst_gencoh; reflexivity.
Qed.

Local Lemma moved_before_substitution f v s W U E h a b A B l r z :
  sub f (moved_arrow_precomposition v s W U E h a b A B l r z) =
  moved_arrow_precomposition v s (sub f W) (sub f U) (sub f E) (sub f h)
    (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f z).
Proof.
  unfold moved_arrow_precomposition. rewrite subst_gencoh. reflexivity.
Qed.

Local Lemma span_cancel_substitution f v s W X a b c d A B l r m n z :
  sub f (directed_endpoint_span_cancellation v s W X a b c d A B l r m n z) =
  directed_endpoint_span_cancellation v s (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f d)
    (sub f A) (sub f B) (sub f l) (sub f r) (sub f m) (sub f n) (sub f z).
Proof. reflexivity. Qed.

Local Lemma pre_arrow_equation_substitution f v s W U E h a b z m k :
  sub f (pre_lift_arrow_equation v s W U E h a b z m k) =
  pre_lift_arrow_equation v s (sub f W) (sub f U) (sub f E) (sub f h)
    (sub f a) (sub f b) (sub f z) (sub f m) (sub f k).
Proof. unfold pre_lift_arrow_equation. rewrite subst_gencoh. reflexivity. Qed.

Lemma prefix_projection_substitution f v s W V U E h e a b A B l r z Z k :
  sub f (pullback_chi_prefix_projection v s W V U E h e a b A B l r z Z k) =
  pullback_chi_prefix_projection v s (sub f W) (sub f V) (sub f U) (sub f E) (sub f h) (sub f e)
    (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f z) (sub f Z) (sub f k).
Proof.
  cbv [pullback_chi_prefix_projection PullbackChiPrefixProjection.chain PullbackChiPrefixProjection.step0
    PullbackChiPrefixProjection.step1 PullbackChiPrefixProjection.step2 PullbackChiPrefixProjection.step3
    PullbackChiPrefixProjection.e0 PullbackChiPrefixProjection.e1 PullbackChiPrefixProjection.e2 PullbackChiPrefixProjection.e3
    PullbackChiPrefixProjection.move_comparison PullbackChiPrefixProjection.move_assoc PullbackChiPrefixProjection.move_end
    PullbackChiPrefixProjection.moved_old PullbackChiPrefixProjection.first PullbackChiPrefixProjection.second
    PullbackChiPrefixProjection.third PullbackChiPrefixProjection.old PullbackChiPrefixProjection.left PullbackChiPrefixProjection.right
    PullbackChiPrefixProjection.la PullbackChiPrefixProjection.lb PullbackChiPrefixProjection.wa PullbackChiPrefixProjection.wb
    PullbackChiPrefixProjection.on PullbackChiPrefixProjection.raw_a PullbackChiPrefixProjection.raw_b
    PullbackChiPrefixProjection.ha PullbackChiPrefixProjection.hb PullbackChiPrefixProjection.aE PullbackChiPrefixProjection.bE
    PullbackChiPrefixProjection.projected PullbackChiPrefixProjection.moved PullbackChiPrefixProjection.pre
    PullbackChiPrefixProjection.post PullbackChiPrefixProjection.move].
  rewrite !arrow_chain_substitution.
  rewrite !transport_equation_substitution, whisk_interchange_substitution,
    pre_arrow_equation_substitution, moved_before_substitution, span_cancel_substitution.
  rewrite !move_arrow_substitution.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution, !UnaryWhiskeringEquations.post_lift_cell_substitution.
  rewrite !move_arrow_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  rewrite !source_change_substitution, !subst_wh, !subst_assoc3, !subst_thenm.
  reflexivity.
Qed.

Lemma generator_substitution f E S X p t i :
  sub f (gen (pull_sg E S X p t) i) = gen (pull_sg (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)) i.
Proof.
  change (gen (sub_sg f (pull_sg E S X p t)) i =
    gen (pull_sg (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)) i).
  now rewrite subst_pull_sg.
Qed.

Local Lemma square_substitution f W U E S X a e q p t sq :
  sub f (pullback_square_at W U E S X a e q p t sq) =
  pullback_square_at (sub f W) (sub f U) (sub f E) (sub f S) (sub f X)
    (sub f a) (sub f e) (sub f q) (sub f p) (sub f t) (sub f sq).
Proof.
  unfold pullback_square_at. cbv zeta.
  now rewrite subst_three, subst_mH, subst_wh, !subst_assoc3, !subst_thenm.
Qed.

Local Lemma associate_projection_substitution f reverse v s W U E X a b z p q :
  sub f (directed_postcomposition_associativity reverse v s W U E X a b z p q) =
  directed_postcomposition_associativity reverse v s (sub f W) (sub f U) (sub f E) (sub f X)
    (sub f a) (sub f b) (sub f z) (sub f p) (sub f q).
Proof. reflexivity. Qed.

Local Lemma change_projection_substitution f v s W U X a b z p q k :
  sub f (directed_postcomposition_equality v s W U X a b z p q k) =
  directed_postcomposition_equality v s (sub f W) (sub f U) (sub f X) (sub f a) (sub f b)
    (sub f z) (sub f p) (sub f q) (sub f k).
Proof. reflexivity. Qed.

Local Lemma paste_transport_substitution f v s W X a b c d A B C D l m n p q r z :
  sub f (directed_endpoint_transport_pasting v s W X a b c d A B C D l m n p q r z) =
  directed_endpoint_transport_pasting v s (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f d)
    (sub f A) (sub f B) (sub f C) (sub f D) (sub f l) (sub f m) (sub f n) (sub f p) (sub f q) (sub f r) (sub f z).
Proof. reflexivity. Qed.

Local Lemma agreement_substitution f v s W E S X p t a b z :
  sub f (pullback_arrow_projection_agreement v s W E S X p t a b z) =
  pullback_arrow_projection_agreement v s (sub f W) (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f a) (sub f b) (sub f z).
Proof.
  cbv [pullback_arrow_projection_agreement PullbackArrowProjectionAgreement.chain
    PullbackArrowProjectionAgreement.eq1 PullbackArrowProjectionAgreement.eq2 PullbackArrowProjectionAgreement.eq3
    PullbackArrowProjectionAgreement.eq4 PullbackArrowProjectionAgreement.reversed PullbackArrowProjectionAgreement.lifted
    PullbackArrowProjectionAgreement.E_arrow PullbackArrowProjectionAgreement.S_arrow PullbackArrowProjectionAgreement.ep_arrow
    PullbackArrowProjectionAgreement.qt_arrow PullbackArrowProjectionAgreement.step1 PullbackArrowProjectionAgreement.step2
    PullbackArrowProjectionAgreement.step3 PullbackArrowProjectionAgreement.result PullbackArrowProjectionAgreement.move_l
    PullbackArrowProjectionAgreement.move_m PullbackArrowProjectionAgreement.move_r PullbackArrowProjectionAgreement.sq_at
    PullbackArrowProjectionAgreement.left PullbackArrowProjectionAgreement.mid PullbackArrowProjectionAgreement.right
    PullbackArrowProjectionAgreement.right_rev PullbackArrowProjectionAgreement.endE PullbackArrowProjectionAgreement.endS
    PullbackArrowProjectionAgreement.endEP PullbackArrowProjectionAgreement.endQT PullbackArrowProjectionAgreement.onE
    PullbackArrowProjectionAgreement.onS PullbackArrowProjectionAgreement.ep PullbackArrowProjectionAgreement.qt
    PullbackArrowProjectionAgreement.post PullbackArrowProjectionAgreement.move
    PullbackArrowProjectionAgreement.U PullbackArrowProjectionAgreement.e PullbackArrowProjectionAgreement.q
    PullbackArrowProjectionAgreement.sq PullbackArrowProjectionAgreement.P].
  rewrite !arrow_chain_substitution, !transport_equation_substitution, !associate_projection_substitution,
    change_projection_substitution, paste_transport_substitution.
  rewrite !move_arrow_substitution, !square_substitution, !reverse_map_equality_substitution.
  rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution, !subst_assoc3, !subst_wh, !subst_thenm, !generator_substitution.
  reflexivity.
Qed.

Local Lemma chain_substitution f W X a b c h k :
  sub f (cylinder_endpoint_chain W X a b c h k) =
  cylinder_endpoint_chain (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f h) (sub f k).
Proof.
  unfold cylinder_endpoint_chain.
  now rewrite subst_glue, subst_mH.
Qed.

Local Lemma compose_endpoint_transport_substitution f v s W X a b A B C D z l r p q :
  sub f (lift_endpoint_transport_composition v s W X a b A B C D z l r p q) =
  lift_endpoint_transport_composition v s (sub f W) (sub f X) (sub f a) (sub f b) (sub f A) (sub f B)
    (sub f C) (sub f D) (sub f z) (sub f l) (sub f r) (sub f p) (sub f q).
Proof.
  destruct v; unfold lift_endpoint_transport_composition, directed_endpoint_transport_composition;
    rewrite subst_gencoh; reflexivity.
Qed.

Lemma rebased_projection_substitution f v s W E S X p t a b A B l r z :
  sub f (pullback_rebased_arrow_projection v s W E S X p t a b A B l r z) =
  pullback_rebased_arrow_projection v s (sub f W) (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f z).
Proof.
  cbv [pullback_rebased_arrow_projection PullbackRebasedArrowProjection.chain PullbackRebasedArrowProjection.projected
    PullbackRebasedArrowProjection.eq1 PullbackRebasedArrowProjection.eq2 PullbackRebasedArrowProjection.eq3
    PullbackRebasedArrowProjection.step1 PullbackRebasedArrowProjection.step2 PullbackRebasedArrowProjection.result
    PullbackRebasedArrowProjection.rebased PullbackRebasedArrowProjection.middle PullbackRebasedArrowProjection.final_move
    PullbackRebasedArrowProjection.move PullbackRebasedArrowProjection.left PullbackRebasedArrowProjection.right
    PullbackRebasedArrowProjection.X_arrow_E PullbackRebasedArrowProjection.X_arrow_S PullbackRebasedArrowProjection.left_square
    PullbackRebasedArrowProjection.right_square PullbackRebasedArrowProjection.zE PullbackRebasedArrowProjection.zS
    PullbackRebasedArrowProjection.onE PullbackRebasedArrowProjection.onS PullbackRebasedArrowProjection.aE
    PullbackRebasedArrowProjection.bE PullbackRebasedArrowProjection.aS PullbackRebasedArrowProjection.bS
    PullbackRebasedArrowProjection.U PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.q PullbackRebasedArrowProjection.P].
  rewrite !arrow_chain_substitution, transport_equation_substitution, compose_endpoint_transport_substitution,
    agreement_substitution, moved_arrow_post_substitution.
  rewrite !move_arrow_substitution, !chain_substitution, !square_substitution, !UnaryWhiskeringEquations.post_lift_cell_substitution.
  rewrite !move_arrow_substitution, !UnaryWhiskeringEquations.post_lift_cell_substitution.
  cbv [PullbackRebasedArrowProjection.l' PullbackRebasedArrowProjection.r' PullbackRebasedArrowProjection.aE
    PullbackRebasedArrowProjection.bE PullbackRebasedArrowProjection.U PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.P].
  rewrite !PullbackConeBaseNaturality.unary_post_path_substitution.
  rewrite !subst_thenm, !generator_substitution.
  reflexivity.
Qed.

Lemma pullback_left_square_change_substitution f W E S X p t a A l :
  sub f (PullbackRebasedArrowProjection.left W E S X p t a A l) =
  PullbackRebasedArrowProjection.left (sub f W) (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f a) (sub f A) (sub f l).
Proof.
  cbv [PullbackRebasedArrowProjection.left PullbackRebasedArrowProjection.onE PullbackRebasedArrowProjection.onS
    PullbackRebasedArrowProjection.aE PullbackRebasedArrowProjection.aS PullbackRebasedArrowProjection.left_square
    PullbackRebasedArrowProjection.U PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.q PullbackRebasedArrowProjection.P].
  cbv [PullbackRebasedArrowProjection.l' PullbackRebasedArrowProjection.aE
    PullbackRebasedArrowProjection.U PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.P].
  rewrite chain_substitution, square_substitution, PullbackConeBaseNaturality.unary_post_path_substitution.
  now rewrite !subst_thenm, !generator_substitution.
Qed.
