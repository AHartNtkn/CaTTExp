(* Def 21 (§6–7). Projection comparisons for the first-gap templates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyCommaTransportTemplate RunSound.
Import ListNotations.

Lemma cocart_before_comparison_template_typed k :
  let T := transport_template k Cocart Before in
  derivable [] (j_tm (transport_parameters k Cocart Before) (snd_ T) (ty_at (pS T) (fst_ T))).
Proof.
  intro T. apply (run_sound [] 55 (transport_parameters k Cocart Before)); [apply transport_parameters_formed|].
  destruct k; vm_compute; reflexivity.
Qed.

Lemma cart_before_comparison_template_typed k :
  let T := transport_template k Cart Before in
  derivable [] (j_tm (transport_parameters k Cart Before) (snd_ T) (ty_at (pS T) (fst_ T))).
Proof.
  intro T. apply (run_sound [] 55 (transport_parameters k Cart Before)); [apply transport_parameters_formed|].
  destruct k; vm_compute; reflexivity.
Qed.
