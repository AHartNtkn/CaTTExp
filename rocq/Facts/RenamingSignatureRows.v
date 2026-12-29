(* The generator and protected naturality rows use the same slice transport. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import RenamingInduction GeneratorRenaming
  RenamingNaturalPremises SignatureInversePremises SignaturePlacedContextSubstitution
  PlacesAmbientPlacement.

Theorem rename_generator_aligned (slices : aligned_slice_ambient_transport) Σ Ω P i A ps :
  rule_tm Σ Ω (gen P i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (gen P i) A).
Proof.
  destruct P as [d es]. intros row premises IH.
  assert (checked : first_or_last (Sg d es)).
  { cbn [rule_tm] in row. destruct (i <? sg_size (Sg d es)); [|discriminate].
    injection row as <- _.
    exact (derivable_side_holds Σ (s_signature (Sg d es)) (Forall_inv premises)). }
  assert (entries_ok :
    all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { unfold first_or_last in checked. now inversion checked. }
  apply (rename_generator_at Σ Ω d es i A ps); [exact row|exact IH| | |].
  - intro ρ. eapply placed_signature_context_action. exact entries_ok.
  - intro ρ. eapply signature_entry_action_from_checked_entries. exact entries_ok.
  - intros ρ placed. now apply first_or_last_ambient_substitution.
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
