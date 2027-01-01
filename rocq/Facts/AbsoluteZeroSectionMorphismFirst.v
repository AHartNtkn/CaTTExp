(* Form the directed components of the native level-zero endomorphism. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteZeroConeDirected
  AbsoluteZeroSectionArrow AbsoluteZeroGlue CompleteSubstitution ContractionReflexivityTyping SubstitutionJudgment TypedSubstitutionLaws SignatureContractionSubstitution SubstitutionInduction SignatureContextSubstitution MorphismContextSubstitution PlacesAmbientSyntax DirectedEndpointTransportLaws Presupposition ResultTypeFormation TermFormation EqualityTelescopeFormation RunSound UnaryArrowTransport.
From CaTTExp.Facts Require Import AbsoluteZeroSectionMorphism.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma after_context : derivable [] (j_ctx (source_context After)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 70 [] _ empty); vm_compute; reflexivity.
Qed.

Lemma lower_components_after :
  derivable [] (j_args (source_context After) (lower_components After)
    (skipn 2 (abstract_morphism_ctx After))).
Proof.
  apply (run_sound [] 85 (source_context After) _ after_context); vm_compute; reflexivity.
Qed.

Lemma first_carry_path_after : derivable [] (fst (fst (first_paths After))).
Proof. apply (run_sound [] 90 (source_context After) _ after_context); vm_compute; reflexivity. Qed.

Lemma first_alignment_path_after : derivable [] (snd (fst (first_paths After))).
Proof. apply (run_sound [] 90 (source_context After) _ after_context); vm_compute; reflexivity. Qed.

Lemma first_last_path_after : derivable [] (snd (first_paths After)).
Proof. apply (run_sound [] 90 (source_context After) _ after_context); vm_compute; reflexivity. Qed.

Lemma first_component_after :
  derivable [] (j_tm (source_context After) (first_component After) (first_component_type After)).
Proof.
  change (derivable [] (j_tm (source_context After) (first_component After)
    (first_component_type After))).
  unfold first_component.
  unfold section_first_component.
  cbv zeta.
  apply unary_glue3_typed.
  - constructor.
  - now right.
  - exact first_carry_path_after.
  - exact first_alignment_path_after.
  - exact first_last_path_after.
Qed.

Local Lemma before_context : derivable [] (j_ctx (source_context Before)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 70 [] _ empty); vm_compute; reflexivity.
Qed.

Lemma lower_components_before :
  derivable [] (j_args (source_context Before) (lower_components Before)
    (skipn 2 (abstract_morphism_ctx Before))).
Proof.
  apply (run_sound [] 85 (source_context Before) _ before_context); vm_compute; reflexivity.
Qed.

Lemma first_carry_path_before : derivable [] (fst (fst (first_paths Before))).
Proof. apply (run_sound [] 90 (source_context Before) _ before_context); vm_compute; reflexivity. Qed.

Lemma first_alignment_path_before : derivable [] (snd (fst (first_paths Before))).
Proof. apply (run_sound [] 90 (source_context Before) _ before_context); vm_compute; reflexivity. Qed.

Lemma first_last_path_before : derivable [] (snd (first_paths Before)).
Proof. apply (run_sound [] 90 (source_context Before) _ before_context); vm_compute; reflexivity. Qed.

Lemma first_component_before :
  derivable [] (j_tm (source_context Before) (first_component Before) (first_component_type Before)).
Proof.
  change (derivable [] (j_tm (source_context Before) (first_component Before)
    (first_component_type Before))).
  unfold first_component.
  unfold section_first_component.
  cbv zeta.
  apply unary_glue3_typed.
  - constructor.
  - now left.
  - exact first_carry_path_before.
  - exact first_alignment_path_before.
  - exact first_last_path_before.
Qed.
