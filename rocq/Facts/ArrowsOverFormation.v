(* Formation and generators of the ordinary arrow object over a map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaGeneratorsTyping CommaObjectFormation PlacesAmbientComma.
Import ListNotations.

Lemma arrows_over_substitution f X L p :
  sub_sg f (arrows_over X L p) = arrows_over (sub f X) (sub f L) (sub f p).
Proof. unfold arrows_over. apply comma_ob_sg_ambient_substitution. Qed.

Theorem arrows_over_signature_formed Σ Γ X L p :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  last_signature_over Σ Γ (entries (arrows_over X L p)).
Proof.
  intros checked X_typed L_typed p_typed.
  unfold arrows_over. apply comma_signature_formed; try assumption; exact (le_n 1).
Qed.

Theorem arrows_over_generators_typed Σ Γ X L p :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  let Q := arrows_over X L p in let H := gen Q 0 in let a := gen Q 1 in let b := gen Q 2 in let g := gen Q 3 in
  derivable Σ (j_tm Γ H star) /\
  derivable Σ (j_tm Γ a (maps [H] X)) /\
  derivable Σ (j_tm Γ b (maps [H] X)) /\
  derivable Σ (j_tm Γ g (cell To 1 (maps [H] L) (thenm H X L a p) (thenm H X L b p))).
Proof.
  intros checked X_typed L_typed p_typed.
  exact (comma_generators_typed Σ Γ 1 X X L p p checked (le_n 1)
    X_typed X_typed L_typed p_typed p_typed).
Qed.
