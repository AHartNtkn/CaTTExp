(* Form the directed components of the native level-zero endomorphism. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteZeroConeDirected
  AbsoluteZeroSectionArrow AbsoluteZeroGlue CompleteSubstitution ContractionReflexivityTyping SubstitutionJudgment TypedSubstitutionLaws SignatureContractionSubstitution SubstitutionInduction SignatureContextSubstitution MorphismContextSubstitution PlacesAmbientSyntax DirectedEndpointTransportLaws Presupposition ResultTypeFormation TermFormation EqualityTelescopeFormation RunSound UnaryArrowTransport.
From CaTTExp.Facts Require Import AbsoluteZeroSectionMorphism.
From CaTTExp.Facts Require Import AbsoluteZeroSectionMorphismFirst AbsoluteZeroSectionMorphismPrefix.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma second_drop_path_after : derivable [] (fst (fst (fst (second_paths After)))).
Proof. apply (run_sound [] 95 (second_component_frame After) _ second_after_context); vm_compute; reflexivity. Qed.

Local Lemma second_alignment_path_after : derivable [] (snd (fst (second_paths After))).
Proof.
  pose proof (substitute_complete_term [] no_definitions _ _ _ _ _ swap_arrows_after_typed
     first_alignment_path_after) as image.
  exact image.
Qed.

Local Lemma second_last_path_after : derivable [] (snd (second_paths After)).
Proof.
  pose proof (substitute_complete_term [] no_definitions _ _ _ _ _ swap_arrows_after_typed
     first_last_path_after) as image.
  exact image.
Qed.

Lemma second_component_after :
  derivable [] (j_tm (second_component_frame After) (second_component_open After) (second_component_type After)).
Proof.
  unfold second_component_open,section_second_component.
  cbv zeta.
  apply unary_glue4_typed.
  - constructor.
  - now right.
  - exact second_drop_path_after.
  - exact second_carry_path_after.
  - exact second_alignment_path_after.
  - exact second_last_path_after.
Qed.
