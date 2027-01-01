(* Transport formal frame formation to an arbitrary ambient context. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import RunSound CompleteSubstitution FibrationSubstitution JudgmentPresentations LiftRenaming
  PlacesAmbientSyntax Presupposition RecordedSignatureSyntax SignatureContractionSubstitution SignatureContextSubstitution SubstitutionInduction SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiCommaEndomorphism ChiCommaProjectionMotive ChiConeStructures ChiCommaProjectionFormalFrame.
From CaTTExp.Derived Require Import ChiCommaProjectionMotiveChange.
Import ChiCommaProjectionMotiveAmbient.
Import ListNotations.
Local Abbreviation v := var.
Local Lemma context_instance variance side V E a W u y g :
  sub_ctx (at_ [g;y;u;W;a;E;V])
    (comma_morphism_context variance side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)) =
  comma_morphism_context variance side V E a W u y g.
Proof.
  set (J := comma_sg variance side (v 6) (v 5) (v 4)).
  set (f := at_ [g;y;u;W;a;E;V]).
  assert (ops : operation_entries (entries J)) by
    exact (identity_chi_left_operations variance side (v 5) (v 6) (v 4)).
  pose proof (Logic.proj2 (Logic.proj2 (Logic.proj2 (RecordedSignatureSyntax.operation_entry_properties [] _ ops)))) as placed.
  assert (direction : Sg Last (entries J) = J) by (destruct variance, side; reflexivity).
  assert (width : total entry_size (entries J) = 4) by (destruct variance, side; reflexivity).
  change (sub_ctx f (mor_ctx (Sg Last (entries J))
    [v 0;v 1;v 2;v 3] (gens J) (one_mor Last (entries J) [v 0;v 1;v 2;v 3])) = comma_morphism_context variance side V E a W u y g).
  rewrite (lift_mor_context_placed_substitution f AnySignature Last (entries J) _ _ placed)
    by (rewrite width; reflexivity).
  rewrite direction, LiftRenaming.gens_substitution.
  assert (rows : substitute_entries f (entries J) = entries (sub_sg f J)).
  { symmetry. apply substitute_entries_direction. }
  rewrite rows. unfold J. rewrite comma_sig_substitution.
  reflexivity.
Qed.

Local Lemma comma_parameters_arguments Sigma Gamma variance side V E a W u y g :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) ->
  derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_sub Gamma [g;y;u;W;a;E;V] (tel_ctx (ChiCommaProjectionFormalFrame.parameters variance side))).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type.
  set (D := tel_ctx (ChiCommaProjectionFormalFrame.parameters variance side)).
  set (args := [g;y;u;W;a;E;V]).
  assert (source : derivable Sigma (j_ctx D)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension. apply ChiCommaProjectionFormalFrame.parameters_formed. }
  apply substitution_iff. split; [exact source|].
    unfold D, args. repeat (apply arguments_ext_iff; split); try assumption.
    - apply arguments_empty_iff. exact (term_context _ _ _ _ V_type).
    - destruct variance, side; exact g_type.
Qed.

Local Lemma transfer_frame_type Sigma D Gamma F F' args C C' :
  definitions_ok Sigma ->
  derivable Sigma (j_ty (F ++ D) C) ->
  derivable Sigma (j_sub Gamma args D) ->
  sub_ctx (at_ args) F = F' ->
  sub_ty (up_sub (length F) (at_ args)) C = C' ->
  derivable Sigma (j_ty (F' ++ Gamma) C').
Proof.
  intros registry formed input context_image type_image.
  pose proof (derivable_substitution_aligned Sigma registry _ formed D Gamma F (at_ args)
    eq_refl (complete_substitution_action Sigma D Gamma args input)) as image.
  change (derivable Sigma (j_ty (sub_ctx (at_ args) F ++ Gamma)
    (sub_ty (up_sub (length F) (at_ args)) C))) in image.
  now rewrite context_image, type_image in image.
Qed.

Theorem comma_projection_motive_formed Sigma Gamma variance side V E a W u y g :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) ->
  derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_ty (comma_morphism_context variance side V E a W u y g ++ Gamma)
    (comma_projection_motive variance side V E a W u y g)).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type.
  set (D := tel_ctx (ChiCommaProjectionFormalFrame.parameters variance side)).
  set (F := comma_morphism_context variance side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [g;y;u;W;a;E;V]).
  eapply (transfer_frame_type Sigma D Gamma F _ args (ChiCommaProjectionFormalFrame.template variance side)).
  - exact registry.
  - change Sigma with ([] ++ Sigma). apply derivable_registry_extension. apply comma_projection_frame_formed.
  - exact (comma_parameters_arguments Sigma Gamma variance side V E a W u y g registry
      V_type E_type a_type W_type u_type y_type g_type).
  - apply context_instance.
  - assert (width : length F = 4) by (destruct variance, side; reflexivity).
    rewrite width. unfold ChiCommaProjectionFormalFrame.template.
    rewrite comma_projection_motive_substitution. reflexivity.
Qed.
