(* The inverse moved-prefix comparison is natural under postcomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationUnaryWhiskering LaxCommaProjectionTransport
  LiftArrowTransformEquations NamedTermSubstitution PasteSubstitution Presupposition PullbackConeBaseNaturality
  PullbackEndpointProjectionPasting SubstitutionJudgment TermFormation UnaryArrowTransport UnaryWhiskeringEquations.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition.
From CaTTExp.Derived Require Import ChiPostReturnLoops ChiRestrictionEquation ChiRestrictionTermSubstitution
  ChiRightReturnFields.
From CaTTExp.Derived Require Export ChiPostPrefixInverseFormation.
Import ListNotations.
Local Abbreviation parameters := ChiPostPrefixInverseFormation.parameters.
Local Abbreviation template := ChiPostPrefixInverseFormation.template.

Local Lemma post_prefix_inverse_substitution f variance side W E A a l d B b r D X p rest orig forward
    source_a source_b posted_a posted_b :
  sub_ty f (post_prefix_inverse_type variance side W E A a l d B b r D X p rest orig forward
    source_a source_b posted_a posted_b) =
  post_prefix_inverse_type variance side (sub f W) (sub f E) (sub f A) (sub f a) (sub f l) (sub f d)
    (sub f B) (sub f b) (sub f r) (sub f D) (sub f X) (sub f p) (sub f rest) (sub f orig) (sub f forward)
    (sub f source_a) (sub f source_b) (sub f posted_a) (sub f posted_b).
Proof.
  unfold post_prefix_inverse_type. cbv zeta.
  rewrite !subst_eqT, !FibrationUnaryWhiskering.whisker_type_substitution.
  rewrite !ChiRightReturnFields.inverse_readout_substitution.
  unfold ChiRestrictionEquation.prefix_comparison, LaxCommaProjectionTransport.chain.
  unfold ChiRestrictionEquation.post_arrow, ChiRestrictionEquation.on, ChiRestrictionEquation.old_base,
    ChiRestrictionEquation.new_base, ChiRestrictionEquation.moved_arrow, ChiRestrictionEquation.moved_base,
    ChiRestrictionEquation.l', ChiRestrictionEquation.r', ChiRestrictionEquation.image_path,
    post_lift_arrow_equation.
  repeat first [progress rewrite subst_gencoh
    | progress rewrite ChiRightReturnFields.inverse_readout_substitution
    | progress rewrite moved_arrow_post_substitution
    | progress rewrite UnaryWhiskeringEquations.post_lift_cell_substitution
    | progress rewrite move_arrow_substitution
    | progress cbn [sub_args map]].
  unfold ChiPostReturnLoops.back, cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path, ChiRestrictionEquation.on.
  unfold ChiRestrictionEquation.old_base, ChiRestrictionEquation.post_arrow.
  rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution.
  repeat first [progress rewrite PullbackConeBaseNaturality.unary_post_path_substitution
    | progress rewrite subst_glue
    | progress rewrite subst_mH
    | progress rewrite reverse_map_equality_substitution
    | progress rewrite subst_thenm
    | progress cbn [sub_args map]].
  reflexivity.
Qed.

Theorem post_prefix_inverse_typed Sigma Gamma variance side W E A a l d e B b r D F X p rest orig forward
    source_a cmp_a source_b cmp_b posted_a cmp_posted_a posted_b cmp_posted_b :
  derivable Sigma (j_args Gamma [cmp_posted_b; posted_b; cmp_posted_a; posted_a; cmp_b; source_b; cmp_a; source_a;
    forward; orig; rest; p; X; F; D; r; b; B; e; d; l; a; A; E; W] (tel_ctx (parameters variance side))) ->
  derivable Sigma (j_tm Gamma (post_prefix_inverse variance side W E A a l d e B b r D F X p rest orig forward
    source_a cmp_a source_b cmp_b posted_a cmp_posted_a posted_b cmp_posted_b)
    (post_prefix_inverse_type variance side W E A a l d B b r D X p rest orig forward source_a source_b posted_a posted_b)).
Proof.
  intro typed_args.
  set (args := [cmp_posted_b; posted_b; cmp_posted_a; posted_a; cmp_b; source_b; cmp_a; source_a;
    forward; orig; rest; p; X; F; D; r; b; B; e; d; l; a; A; E; W]).
  assert (instance : (template variance side)[^ args] =
    post_prefix_inverse_type variance side W E A a l d B b r D X p rest orig forward source_a source_b posted_a posted_b).
  { unfold template. rewrite post_prefix_inverse_substitution. reflexivity. }
  rewrite <- instance.
  unfold post_prefix_inverse.
  assert (formed : derivable Sigma (j_ty (tel_ctx (parameters variance side)) (template variance side))).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension. exact (template_formed variance side). }
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 184). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|exact typed_args].
Qed.
