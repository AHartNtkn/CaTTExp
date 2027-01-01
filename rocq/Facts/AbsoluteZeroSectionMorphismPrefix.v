(* Reuse the first-field transport under a swap of the directed inputs. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AbsoluteZeroSectionMorphism AbsoluteZeroSectionMorphismFirst
  CompleteSubstitution ContractionReflexivityTyping ResultTypeFormation RunSound.
Import ListNotations.
Local Abbreviation v := var.


Lemma second_after_context : derivable [] (j_ctx (second_component_frame After)).
Proof.
  apply reflexivity_context_extend.
  exact (Logic.proj2 (term_presupposition _ _ _ _ (no_definitions) first_component_after)).
Qed.

Lemma swap_arrows_after_typed :
  derivable [] (j_sub (second_component_frame After) swap_arrows (source_context After)).
Proof.
  apply (run_sound [] 60 (second_component_frame After) _ second_after_context).
  vm_compute. reflexivity.
Qed.

Lemma second_carry_path_after : derivable [] (snd (fst (fst (second_paths After)))).
Proof.
  pose proof (substitute_complete_term [] no_definitions _ _ _ _ _ swap_arrows_after_typed
     first_carry_path_after) as image.
  exact image.
Qed.

Lemma second_before_context : derivable [] (j_ctx (second_component_frame Before)).
Proof.
  apply reflexivity_context_extend.
  exact (Logic.proj2 (term_presupposition _ _ _ _ (no_definitions) first_component_before)).
Qed.

Lemma swap_arrows_before_typed :
  derivable [] (j_sub (second_component_frame Before) swap_arrows (source_context Before)).
Proof.
  apply (run_sound [] 60 (second_component_frame Before) _ second_before_context).
  vm_compute. reflexivity.
Qed.

Lemma second_carry_path_before : derivable [] (snd (fst (fst (second_paths Before)))).
Proof.
  pose proof (substitute_complete_term [] no_definitions _ _ _ _ _ swap_arrows_before_typed
     first_carry_path_before) as image.
  exact image.
Qed.
