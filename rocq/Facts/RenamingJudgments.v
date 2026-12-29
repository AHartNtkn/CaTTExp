(* Ambient renaming for the context-indexed judgments of Def 4.
   The contraction action renames its annotation, displayed context and point
   from the premises of the contraction itself. *)
From CaTTExp.Kernel Require Import Judgments Renaming.
From CaTTExp.Facts Require Import RenamingSound RenamingContractions RenamingSignatureContractions
  RenamingInduction RenamingSyntax PlacesAmbientPlacement SignaturePlacedContextSubstitution
  SignatureInversePremises SignaturePremiseRenaming.

Definition telescope_contracts_renaming Σ : Prop :=
  forall Γ Δ F ρ E T δ,
    typed_renaming Σ Γ Δ ρ ->
    telescope_contracts Σ (F ++ Γ) E T δ ->
    let lifted := up_ren (length F) ρ in
    telescope_contracts Σ (ren_prefix ρ F ++ Δ)
      (sub_tel (fun i => var (lifted i)) E) (ren_prefix lifted T) (ren_args lifted δ).

Definition signature_over_renaming Σ : Prop :=
  forall Γ Δ F ρ d es,
    typed_renaming Σ Γ Δ ρ ->
    signature_over Σ (F ++ Γ) d es ->
    let lifted := up_ren (length F) ρ in
    signature_over Σ (ren_prefix ρ F ++ Δ) d
      (entries (sub_sg (fun i => var (lifted i)) (Sg d es))).

Definition multimap_over_renaming Σ : Prop :=
  forall Γ Δ F ρ t Xs Z,
    typed_renaming Σ Γ Δ ρ ->
    multimap_over Σ (F ++ Γ) t Xs Z ->
    let lifted := up_ren (length F) ρ in
    multimap_over Σ (ren_prefix ρ F ++ Δ) (ren lifted t) (ren_args lifted Xs) (ren lifted Z).

Section Aligned.
Context (Σ : list opaque) (checked : definitions_ok Σ) (slices : aligned_slice_ambient_transport).
Local Lemma standalone_contraction_input E : contraction_input_renaming Σ E.
Proof.
  destruct E.
  - now apply local_contraction_input_renaming, equality_local_contraction_renaming.
  - now apply rename_lift_contraction_input.
  - now apply rename_morphism_contraction_input.
  - now apply local_contraction_input_renaming, arrow_local_contraction_renaming.
  - now apply local_contraction_input_renaming, residual_local_contraction_renaming.
Qed.

Theorem rename_telescope_contracts_aligned : telescope_contracts_renaming Σ.
Proof.
  intros Γ Δ F ρ E T δ typed contracted lifted.
  destruct contracted as [K row source_core].
  assert (IH : Forall (renaming_preserves_at Σ) (premises K)).
  { eapply Forall_impl; [|exact source_core]. exact (derivable_renaming_aligned Σ checked slices). }
  destruct (standalone_contraction_input E _ Γ Δ F ρ K eq_refl typed row source_core IH)
    as (K' & image & telescope_image & point_image & core).
  cbv zeta in telescope_image, point_image. fold lifted in telescope_image, point_image.
  rewrite <- telescope_image, <- point_image.
  now apply telescope_contraction.
Qed.

Theorem rename_signature_over_aligned : signature_over_renaming Σ.
Proof.
  intros Γ Δ F ρ d es typed signature lifted.
  destruct signature as [es placed premises].
  set (f := fun i => var (lifted i)).
  assert (entries_ok : all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { unfold first_or_last in placed. now inversion placed. }
  pose proof (placed_signature_context_action f d _ [] [] None es entries_ok) as context.
  pose proof (signature_entry_action_from_checked_entries f d _ [] [] None es entries_ok) as entry.
  assert (IH : Forall (renaming_preserves_at Σ) (sg_ok (F ++ Γ) (Sg d es))).
  { eapply Forall_impl; [|exact premises]. exact (derivable_renaming_aligned Σ checked slices). }
  constructor.
  - change (first_or_last (sub_sg f (Sg d es))). now apply first_or_last_ambient_substitution.
  - exact (rename_signature_ok Σ (F ++ Γ) Γ Δ F ρ d es eq_refl typed context entry IH).
Qed.

Theorem rename_multimap_over_aligned : multimap_over_renaming Σ.
Proof.
  intros Γ Δ F ρ t Xs Z typed judgment lifted.
  exact (derivable_renaming_aligned Σ checked slices (j_tm (F ++ Γ) t (maps Xs Z)) judgment Γ Δ F ρ eq_refl typed).
Qed.
End Aligned.

Theorem rename_context_indexed_judgments_aligned Σ :
  definitions_ok Σ -> aligned_slice_ambient_transport ->
  ((forall J, derivable Σ J -> renaming_preserves_at Σ J) /\
   telescope_contracts_renaming Σ /\ signature_over_renaming Σ /\ multimap_over_renaming Σ).
Proof.
  intros checked slices.
  split; [exact (derivable_renaming_aligned Σ checked slices)|].
  split; [exact (rename_telescope_contracts_aligned Σ checked slices)|].
  split; [exact (rename_signature_over_aligned Σ checked slices)|].
  exact (rename_multimap_over_aligned Σ checked slices).
Qed.
