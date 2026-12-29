(* A dependent map declaration under a protected prefix. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import PlacesAmbientPlacement RenamingSound SubstitutionInduction
  SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Lemma extend_formed Γ A :
  derivable [] (j_ty Γ A) -> derivable [] (j_ctx (A :: Γ)).
Proof. intros formed. eapply derive; [apply r_ext|now constructor]. Qed.

Local Lemma point_context : derivable [] (j_ctx [star]).
Proof.
  apply extend_formed. eapply derive; [apply r_star|].
  constructor; [eapply derive; [apply r_empty|constructor]|constructor].
Qed.

Local Lemma endomorphism_type Γ i :
  derivable [] (j_ctx Γ) -> nth_error Γ i = Some star ->
  derivable [] (j_ty Γ (maps [var i] (var i))).
Proof.
  intros formed found. pose proof (variable_derivable [] Γ i star formed found) as point.
  eapply derive; [apply r_maps|].
  constructor; [exact formed|]. constructor; [exact point|].
  now constructor.
Qed.

Local Definition source := [maps [var 0] (var 0); star].
Local Definition target := [maps [var 1] (var 1); maps [var 0] (var 0); star].
Local Definition prefix := [maps [var 1] (var 1)].
Local Definition args := [var 1; var 2].

Local Lemma source_context : derivable [] (j_ctx source).
Proof. apply extend_formed, endomorphism_type; [apply point_context|reflexivity]. Qed.

Local Lemma target_context : derivable [] (j_ctx target).
Proof. apply extend_formed, endomorphism_type; [apply source_context|reflexivity]. Qed.

Local Lemma dependent_substitution : derivable [] (j_sub target args source).
Proof.
  apply substitution_iff. split; [exact source_context|].
  apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split.
    + now apply arguments_empty_iff, target_context.
    + exact (variable_derivable [] target 2 star target_context eq_refl).
  - exact (variable_derivable [] target 1 (maps [var 0] (var 0)) target_context eq_refl).
Qed.

Local Lemma source_prefix : derivable [] (j_ctx (prefix ++ source)).
Proof. apply extend_formed, endomorphism_type; [apply source_context|reflexivity]. Qed.

Local Lemma target_prefix : derivable [] (j_ctx (sub_ctx (at_ args) prefix ++ target)).
Proof. apply extend_formed, endomorphism_type; [apply target_context|reflexivity]. Qed.

Example substitution_keeps_bound_variable (slices : aligned_slice_ambient_transport) :
  derivable [] (j_tm (sub_ctx (at_ args) prefix ++ target) (var 0) (maps [var 3] (var 3))).
Proof.
  exact (substitute_variable_under_prefix slices [] source target prefix args 0
    (maps [var 2] (var 2)) [j_ctx (prefix ++ source)]
    (no_definitions) dependent_substitution source_prefix target_prefix eq_refl).
Qed.

Example substitution_weakens_dependent_image (slices : aligned_slice_ambient_transport) :
  derivable [] (j_tm (sub_ctx (at_ args) prefix ++ target) (var 2) (maps [var 3] (var 3))).
Proof.
  exact (substitute_variable_under_prefix slices [] source target prefix args 1
    (maps [var 2] (var 2)) [j_ctx (prefix ++ source)]
    (no_definitions) dependent_substitution source_prefix target_prefix eq_refl).
Qed.
