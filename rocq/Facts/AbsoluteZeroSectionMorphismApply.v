(* Form the directed components of the native level-zero endomorphism. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteZeroConeDirected
  AbsoluteZeroSectionArrow AbsoluteZeroGlue CompleteSubstitution ContractionReflexivityTyping SubstitutionJudgment TypedSubstitutionLaws SignatureContractionSubstitution SubstitutionInduction SignatureContextSubstitution MorphismContextSubstitution PlacesAmbientSyntax DirectedEndpointTransportLaws Presupposition ResultTypeFormation TermFormation EqualityTelescopeFormation RunSound UnaryArrowTransport.
From CaTTExp.Facts Require Import AbsoluteZeroSectionMorphism.
From CaTTExp.Facts Require Import AbsoluteZeroSectionMorphismFirst.
From CaTTExp.Facts Require Import AbsoluteZeroSectionMorphismPrefix AbsoluteZeroSectionMorphismSecondAfter AbsoluteZeroSectionMorphismSecondBefore.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma section_morphism_after_template :
  derivable [] (j_args (source_context After) (all_components After) (abstract_morphism_ctx After)).
Proof.
  unfold all_components.
  assert (args : derivable [] (j_sub (source_context After)
    (second_component_plug After (first_component After)) (second_component_frame After))).
  { apply substitution_iff. split; [exact second_after_context|].
    apply arguments_ext_iff. split.
    - apply substitution_iff.
      exact (typed_substitution_identity [] no_definitions _ (arguments_context _ _ _ _ lower_components_after)).
    - unfold second_component_plug.
      rewrite (typed_ty_identity [] no_definitions _ _
        (Logic.proj2 (term_presupposition _ _ _ _ no_definitions first_component_after))).
      exact first_component_after. }
  pose proof (substitute_complete_term [] no_definitions _ _ _ _ _ args second_component_after) as image.
  assert (form : abstract_morphism_ctx After =
    hd star (abstract_morphism_ctx After) ::
    nth 1 (abstract_morphism_ctx After) star ::
    skipn 2 (abstract_morphism_ctx After)).
  { assert (width : length (abstract_morphism_ctx After) = 5).
    { unfold abstract_morphism_ctx. rewrite RuleWidths.mor_ctx_length. reflexivity. }
    destruct (abstract_morphism_ctx After) as [|u [|w D]]; try discriminate.
    reflexivity. }
  rewrite form at 1. apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split; [exact lower_components_after|exact first_component_after].
  - exact image.
Qed.

Local Lemma section_morphism_before_template :
  derivable [] (j_args (source_context Before) (all_components Before) (abstract_morphism_ctx Before)).
Proof.
  unfold all_components.
  assert (args : derivable [] (j_sub (source_context Before)
    (second_component_plug Before (first_component Before)) (second_component_frame Before))).
  { apply substitution_iff. split; [exact second_before_context|].
    apply arguments_ext_iff. split.
    - apply substitution_iff.
      exact (typed_substitution_identity [] no_definitions _ (arguments_context _ _ _ _ lower_components_before)).
    - unfold second_component_plug.
      rewrite (typed_ty_identity [] no_definitions _ _
        (Logic.proj2 (term_presupposition _ _ _ _ no_definitions first_component_before))).
      exact first_component_before. }
  pose proof (substitute_complete_term [] no_definitions _ _ _ _ _ args second_component_before) as image.
  assert (form : abstract_morphism_ctx Before =
    hd star (abstract_morphism_ctx Before) ::
    nth 1 (abstract_morphism_ctx Before) star ::
    skipn 2 (abstract_morphism_ctx Before)).
  { assert (width : length (abstract_morphism_ctx Before) = 5).
    { unfold abstract_morphism_ctx. rewrite RuleWidths.mor_ctx_length. reflexivity. }
    destruct (abstract_morphism_ctx Before) as [|u [|w D]]; try discriminate.
    reflexivity. }
  rewrite form at 1. apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split; [exact lower_components_before|exact first_component_before].
  - exact image.
Qed.

Theorem zero_section_native_morphism_typed Sigma Gamma side W X a b z t h p alpha zc tc :
  definitions_ok Sigma ->
  let g := gap_at side in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps [W] X)) -> derivable Sigma (j_tm Gamma b (maps [W] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g W X a b)) ->
  derivable Sigma (j_tm Gamma t (unary_arrow g W X a b)) ->
  derivable Sigma (j_tm Gamma h (maps [W] W)) ->
  derivable Sigma (j_tm Gamma p (eqT (maps [W] X) a b)) ->
  derivable Sigma (j_tm Gamma alpha (eqT (maps [W] X) (thenm W W X h a) a)) ->
  derivable Sigma (j_tm Gamma zc (unary_arrow_eq g W X a b z (moved_native_identity g W X a b p))) ->
  derivable Sigma (j_tm Gamma tc (unary_arrow_eq g W X a b t (moved_native_identity g W X a b p))) ->
  let P := parallel_sg g 2 X in let σ := [t;z;b;a;W] in
  derivable Sigma (j_args Gamma (zero_section_native_morphism side W X a b z t h p alpha zc tc)
    (mor_ctx P σ σ (one_mor Last (entries P) σ))).
Proof.
  intros checked g Wt Xt atype bt zt tt ht pt alphat zct tct P σ.
  assert (abstract : derivable [] (j_args (source_context side) (all_components side) (abstract_morphism_ctx side))).
  { destruct side; [exact section_morphism_after_template|exact section_morphism_before_template]. }
  pose proof (derivable_registry_extension [] Sigma _ abstract) as templ.
  set (s := [tc;zc;alpha;p;h;t;z;b;a;X;W]).
  assert (args : derivable Sigma (j_sub Gamma s (source_context side))).
  { apply substitution_iff. split; [exact (arguments_context _ _ _ _ templ)|].
    unfold s.
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt). }
  pose proof (derivable_substitution_aligned Sigma checked _ templ
    (source_context side) Gamma [] (at_ s) eq_refl (complete_substitution_action Sigma _ _ _ args)) as image.
  change (derivable Sigma (j_args Gamma (sub_args (up_sub 0 (at_ s)) (all_components side))
    (sub_ctx (up_sub 0 (at_ s)) (abstract_morphism_ctx side)))) in image.
  rewrite (CompleteSubstitution.sub_arguments_ext _ _ _ (SignatureContextSubstitution.up_sub_zero (at_ s))),
    (CompleteSubstitution.sub_context_ext _ _ _ (SignatureContextSubstitution.up_sub_zero (at_ s))) in image.
  assert (placement : all_entries LastOnly [] [] None (entries (parallel_sg g 2 (v 9)))).
  { assert (covar : cov [] [] None (v 9)).
    { apply cov_fixed, fixed_over. now exists (v 9). }
    pose proof (absolute_parallel_placed [] g 2 (v 9) covar) as placed.
    inversion placed; subst; assumption. }
  change (derivable Sigma (j_args Gamma (sub_args (at_ s) (all_components side))
    (sub_ctx (at_ s) (mor_ctx (Sg Last (entries (parallel_sg g 2 (v 9))))
      (abstract_model side) (abstract_model side)
      (one_mor Last (entries (parallel_sg g 2 (v 9))) (abstract_model side)))))) in image.
  rewrite (lift_mor_context_placed_substitution (at_ s) LastOnly Last
      (entries (parallel_sg g 2 (v 9))) (abstract_model side) (abstract_model side) placement) in image by reflexivity.
  change (sub_sg (at_ s) (Sg Last (entries (parallel_sg g 2 (v 9))))) with
    (sub_sg (at_ s) (parallel_sg g 2 (v 9))) in image.
  rewrite absolute_parallel_substitution in image.
  change (sub_args (at_ s) (abstract_model side)) with σ in image.
  change (sub (at_ s) (v 9)) with X in image.
  change (substitute_entries (at_ s) (entries (parallel_sg g 2 (v 9)))) with
    (entries (sub_sg (at_ s) (parallel_sg g 2 (v 9)))) in image.
  rewrite absolute_parallel_substitution in image.
  exact image.
Qed.
