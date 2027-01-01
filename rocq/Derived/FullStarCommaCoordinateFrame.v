(* The generic arguments of a checked comma morphism frame (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationSubstitution JudgmentPresentations MorphismPrefixFormation
  MorphismTelescopeFormation OrdinaryMorphismFormation Presupposition RecordedSignatureSyntax RenamingSound
  RuleWidths SignaturePlacedContextSubstitution SourceSubstitution SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiConeStructures FibrationCommaTyping.
Import ListNotations.

Local Lemma comma_signature_weaken k v s E X p :
  wk_sg k (comma_sg v s E X p) = comma_sg v s (wk k E) (wk k X) (wk k p).
Proof.
  rewrite ConeSubstitution.wk_sg_as_sub, comma_sig_substitution.
  now rewrite <- !wk_as_sub.
Qed.

Theorem comma_morphism_frame_generic_arguments Σ Γ v s E X p σ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let J := comma_sg v s E X p in
  derivable Σ (j_args Γ σ (sg_ctx (entries J))) ->
  let frame := morphism_frame J σ in
  derivable Σ (j_ctx (frame ++ Γ)) ->
  let JJ := wk_sg 8 J in let ss := map (wk 8) σ in
  derivable Σ (j_args (frame ++ Γ) ss (sg_ctx (entries JJ))) /\
  derivable Σ (j_args (frame ++ Γ) (vs 4 4) (sg_ctx (entries JJ))) /\
  derivable Σ (j_args (frame ++ Γ) (ids 4)
    (mor_ctx JJ ss (vs 4 4) (one_mor Last (entries JJ) ss))).
Proof.
  intros checked E_type X_type p_type J source frame frame_type JJ ss.
  set (J4 := wk_sg 4 J).
  set (D := sg_ctx (entries J)).
  set (σ4 := map (wk 4) σ).
  set (τ4 := vs 0 4).
  set (H := mor_ctx J4 σ4 τ4 (one_mor Last (entries J4) σ4)).
  assert (J_shape : Sg Last (entries J) = J) by (unfold J; destruct v, s; reflexivity).
  assert (J4_shape : Sg Last (entries J4) = J4).
  { unfold J4, J. rewrite comma_signature_weaken. destruct v, s; reflexivity. }
  assert (J_size : sg_size J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (J_mors : sg_mor J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (J4_size : sg_size J4 = 4).
  { unfold J4, J. rewrite comma_signature_weaken. destruct v, s; reflexivity. }
  assert (J4_mors : sg_mor J4 = 4).
  { unfold J4. now rewrite RuleWidths.wk_signature_mor_length, J_mors. }
  assert (width_D : length D = 4) by (unfold D; now rewrite sg_ctx_length).
  assert (widthσ : length σ = 4) by (rewrite (arguments_length _ _ _ _ source); exact width_D).
  pose proof (lax_comma_signature_formed Σ Γ v s E X p checked E_type X_type p_type) as signed.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last (entries J)) signed) as sg_checked.
  pose proof (Forall_inv (Forall_inv_tail sg_checked)) as context.
  pose proof (identity_chi_left_operations v s X E p) as ops.
  destruct (operation_signature_scopes Σ Γ Last (entries J) checked ops context) as (placed & scoped & display).
  pose proof (weakened_morphism_identity_at_placement (length Γ) Last (entries J) 4 σ placed scoped display) as identity.
  rewrite J_shape in identity.
  specialize (identity (eq_trans widthσ (eq_sym J_size))).
  assert (frame_H : frame = H ++ D).
  { unfold frame, morphism_frame. cbv zeta. rewrite ?J_size.
    change (mor_ctx J4 σ4 τ4 (map (wk 4) (one_mor Last (entries J) σ)) ++ D = H ++ D).
    now rewrite <- identity. }
  assert (formed : derivable Σ (j_ctx (H ++ (D ++ Γ)))) by (rewrite app_assoc, <- frame_H; exact frame_type).
  pose proof (fun t A typed => weaken_typed_term_aligned Σ Γ D t A checked context typed) as weaken.
  rewrite width_D in weaken.
  pose proof (weaken _ _ E_type) as EE.
  pose proof (weaken _ _ X_type) as XX.
  pose proof (weaken _ _ p_type) as pp.
  change (derivable Σ (j_tm (D ++ Γ) (wk 4 p) (mapT (wk 4 E) (wk 4 X)))) in pp.
  pose proof (lax_comma_signature_formed Σ (D ++ Γ) v s (wk 4 E) (wk 4 X) (wk 4 p) checked EE XX pp) as signed4.
  assert (J4_image : J4 = comma_sg v s (wk 4 E) (wk 4 X) (wk 4 p)) by apply comma_signature_weaken.
  rewrite <- J4_image in signed4.
  pose proof (Logic.proj1 (signature_over_iff Σ (D ++ Γ) Last (entries J4)) signed4) as sg_checked4.
  pose proof (Forall_inv (Forall_inv_tail sg_checked4)) as context4.
  pose proof (identity_chi_left_operations v s (wk 4 X) (wk 4 E) (wk 4 p)) as ops4.
  change (operation_entries (entries (comma_sg v s (wk 4 E) (wk 4 X) (wk 4 p)))) in ops4.
  rewrite <- J4_image in ops4.
  destruct (operation_signature_scopes Σ (D ++ Γ) Last (entries J4) checked ops4 context4) as (placed4 & scoped4 & display4).
  assert (widthσ4 : length σ4 = sg_size J4) by (unfold σ4; now rewrite length_map, widthσ, J4_size).
  assert (widthτ4 : length τ4 = sg_size J4) by (unfold τ4; now rewrite telescope_variables_length, J4_size).
  assert (bound : 4 <= total mor_size (entries J4)) by (change (4 <= sg_mor J4); now rewrite J4_mors).
  pose proof (generic_morphism_prefix_arguments Σ (D ++ Γ) AnySignature None Last (entries J4) σ4 τ4 4
    checked placed4 scoped4 display4 widthσ4 widthτ4 bound) as generic.
  cbv zeta in generic. rewrite J4_shape in generic.
  assert (prefix_H : morphism_prefix J4 σ4 τ4 (one_mor Last (entries J4) σ4) 4 = H).
  { unfold H. change (morphism_prefix J4 σ4 τ4 (one_mor Last (entries J4) σ4) 4 =
      morphism_prefix J4 σ4 τ4 (one_mor Last (entries J4) σ4) (sg_mor J4)). now rewrite J4_mors. }
  rewrite prefix_H in generic. specialize (generic formed).
  assert (weakened_twice : wk_sg 4 J4 = JJ).
  { unfold J4, JJ, J. rewrite !comma_signature_weaken. now rewrite !wk_add. }
  assert (source_twice : map (wk 4) σ4 = ss).
  { unfold σ4, ss. rewrite map_map. apply map_ext. intro t. apply wk_add. }
  rewrite app_assoc, <- frame_H, weakened_twice, source_twice in generic.
  assert (mors_JJ : sg_mor JJ = 4) by (unfold JJ; now rewrite RuleWidths.wk_signature_mor_length, J_mors).
  pose proof (placed_signature_context_action (shift_variables 8) Last AnySignature [] [] None
      (entries J) placed [] (entries J) eq_refl) as context_image.
  change (sg_ctx (entries (sub_sg (shift_variables 8) (Sg Last (entries J)))) =
    sub_ctx (shift_variables 8) D) in context_image.
  unfold shift_variables at 1 in context_image.
  rewrite <- ConeSubstitution.wk_sg_as_sub, J_shape in context_image.
  split.
  { pose proof (weaken_relative_arguments Σ Γ frame σ D checked frame_type source) as source8.
    assert (frame_width : length frame = 8).
    { unfold frame. now rewrite morphism_frame_width, J_size, J_mors. }
    rewrite frame_width, <- context_image in source8. exact source8. }
  split.
  - pose proof (variables_of_weakened_telescope Σ Γ D H formed) as variables.
    assert (H_width : length H = 4).
    { unfold H. now rewrite mor_ctx_length, J4_mors. }
    rewrite H_width, width_D, app_assoc, <- frame_H in variables.
    change (derivable Σ (j_args (frame ++ Γ) (vs 4 4) (sub_ctx (shift_variables 8) D))) in variables.
    now rewrite <- context_image in variables.
  - unfold mor_ctx. rewrite mors_JJ. exact generic.
Qed.
