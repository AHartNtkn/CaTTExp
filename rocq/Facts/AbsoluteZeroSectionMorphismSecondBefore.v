(* Form the directed components of the native level-zero endomorphism. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteZeroConeDirected
  AbsoluteZeroSectionArrow AbsoluteZeroGlue CompleteSubstitution ContractionReflexivityTyping SubstitutionJudgment TypedSubstitutionLaws SignatureContractionSubstitution SubstitutionInduction SignatureContextSubstitution MorphismContextSubstitution PlacesAmbientSyntax DirectedEndpointTransportLaws Presupposition ResultTypeFormation TermFormation EqualityTelescopeFormation RunSound UnaryArrowTransport.
From CaTTExp.Facts Require Import AbsoluteZeroSectionMorphism.
From CaTTExp.Facts Require Import AbsoluteZeroSectionMorphismFirst AbsoluteZeroSectionMorphismPrefix.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma second_drop_path_before_check :
  run [] 24 (second_component_frame Before) (fst (fst (fst (second_paths Before)))) = fine.
Proof. vm_compute. reflexivity. Qed.

Local Lemma second_drop_path_before : derivable [] (fst (fst (fst (second_paths Before)))).
Proof.
  exact (run_sound [] 24 (second_component_frame Before) (fst (fst (fst (second_paths Before))))
    second_before_context second_drop_path_before_check).
Qed.

Local Lemma second_alignment_path_before : derivable [] (snd (fst (second_paths Before))).
Proof.
  pose proof (substitute_complete_term [] no_definitions _ _ _ _ _ swap_arrows_before_typed
     first_alignment_path_before) as image.
  exact image.
Qed.

Local Lemma second_last_path_before : derivable [] (snd (second_paths Before)).
Proof.
  pose proof (substitute_complete_term [] no_definitions _ _ _ _ _ swap_arrows_before_typed
     first_last_path_before) as image.
  exact image.
Qed.

Lemma second_component_before :
  derivable [] (j_tm (second_component_frame Before) (second_component_open Before) (second_component_type Before)).
Proof.
  unfold second_component_open,section_second_component.
  cbv zeta.
  apply unary_glue4_typed.
  - constructor.
  - now left.
  - exact second_drop_path_before.
  - exact second_carry_path_before.
  - exact second_alignment_path_before.
  - exact second_last_path_before.
Qed.
