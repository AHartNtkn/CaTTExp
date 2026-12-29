(* The generator and protected naturality rows use the same slice transport. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import RenamingInduction
  RenamingNaturalPremises SignatureInversePremises SignaturePlacedContextSubstitution
  PlacesAmbientPlacement.

Theorem rename_generator_aligned (slices : aligned_slice_ambient_transport) Σ Ω P i A ps :
  rule_tm Σ Ω (gen P i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (gen P i) A).
Proof.
  destruct P as [d es]. intros row _ IH.
  apply (rename_generator_from_context_action Σ Ω d es i A ps row IH).
  - intros ρ checked. apply (placed_signature_context_action _ d
      (match d with First => FirstOnly | Last => LastOnly end) [] [] None).
    unfold first_or_last in checked. now inversion checked.
  - intro ρ. apply first_or_last_ambient_substitution. exact slices.
Qed.

Theorem rename_natural_aligned (slices : aligned_slice_ambient_transport) Σ Ω P C fs :
  natural P C fs ->
  Forall (derivable Σ) (families_ok Ω fs) ->
  Forall (renaming_preserves_at Σ) (families_ok Ω fs) ->
  renaming_preserves_at Σ (j_natural Ω P C).
Proof.
  destruct (covariance_and_star_terms_ambient slices) as [covariance star_terms].
  now apply rename_natural_at.
Qed.
