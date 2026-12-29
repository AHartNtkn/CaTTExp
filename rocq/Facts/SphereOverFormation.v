(* Formation and generators of the ordinary sphere comma over a map to N. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CommaGeneratorsTyping CommaObjectFormation FiniteSubstitution
  NaturalNumberFormation PlacesAmbientComma Presupposition SphereTowerFormation Substitution TypingScope.
Import ListNotations.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Lemma sphere_generator_substitution f i : sub f (gen S_sg i) = gen S_sg i.
Proof.
  pose proof (sphere_tower_object_typed [] [] no_definitions empty_context) as object.
  destruct (checked_term_scope [] no_definitions _ _ _ object) as (_ & scoped & _).
  change (scoped_sg 0 S_sg) in scoped.
  transitivity (sub var (gen S_sg i)).
  - apply (sub_tm_agree _ 0); [exact scoped|intros j impossible; lia].
  - exact (sub_tm_identity (gen S_sg i) var (fun _ => eq_refl)).
Qed.

Lemma S_over_substitution f W j : sub_sg f (S_over W j) = S_over (sub f W) (sub f j).
Proof.
  unfold S_over. rewrite comma_ob_sg_ambient_substitution, !sphere_generator_substitution. reflexivity.
Qed.

Lemma S_over_generator_substitution f W j i :
  sub f (gen (S_over W j) i) = gen (S_over (sub f W) (sub f j)) i.
Proof.
  change (gen (sub_sg f (S_over W j)) i = gen (S_over (sub f W) (sub f j)) i).
  now rewrite S_over_substitution.
Qed.

Theorem S_over_signature_formed Σ Γ W j :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ j (maps [W] N_)) ->
  last_signature_over Σ Γ (entries (S_over W j)).
Proof.
  intros checked W_typed j_typed.
  pose proof (term_context Σ Γ W star W_typed) as context.
  unfold S_over. apply comma_signature_formed; try assumption.
  - exact (le_n 1).
  - exact (sphere_tower_object_typed Σ Γ checked context).
  - exact (N_typed Σ Γ checked context).
  - exact (sphere_tower_projection_typed Σ Γ checked context).
Qed.

Theorem S_over_generators_typed Σ Γ W j :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ j (maps [W] N_)) ->
  let P := S_over W j in let R := gen P 0 in let s := gen P 1 in let q := gen P 2 in
  derivable Σ (j_tm Γ R star) /\
  derivable Σ (j_tm Γ s (maps [R] (gen S_sg 0))) /\
  derivable Σ (j_tm Γ q (maps [R] W)) /\
  derivable Σ (j_tm Γ (gen P 3) (cell To 1 (maps [R] N_)
    (thenm R (gen S_sg 0) N_ s (gen S_sg 1)) (thenm R W N_ q j))).
Proof.
  intros checked W_typed j_typed.
  pose proof (term_context Σ Γ W star W_typed) as context.
  exact (comma_generators_typed Σ Γ 1 (gen S_sg 0) W N_ (gen S_sg 1) j checked (le_n 1)
    (sphere_tower_object_typed Σ Γ checked context) W_typed (N_typed Σ Γ checked context)
    (sphere_tower_projection_typed Σ Γ checked context) j_typed).
Qed.
