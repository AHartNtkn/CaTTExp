(* Conditional ambient renaming for checked derivations and the context-indexed
   judgments of Def 4. A naturality premise protects the morphism telescope. *)
From CaTTExp.Kernel Require Import Judgments Renaming.
From CaTTExp.Facts Require Import NaturalityPremiseActions PlacesAmbientPlacement
  RenamingContractions RenamingInduction RenamingInductionRows SignatureContractionActions
  RenamingSyntax SignatureInversePremises SignaturePlacedContextSubstitution
  SignaturePremiseRenaming SignatureTermActions SubstitutionInduction TypedRenaming.

Theorem derivable_renaming_aligned Σ :
  definitions_ok Σ -> aligned_slice_ambient_transport ->
  forall J, derivable Σ J -> renaming_preserves_at Σ J.
Proof.
  intros checked slices. apply derivable_renaming_induction; [exact checked|].
  constructor.
  - intros Ω P s C p e A ps. now apply rename_lift_con_aligned.
  - intros Ω P s C p e A ps. now apply rename_morphism_con_aligned.
  - intros Ω P s C p A ps. now apply rename_lift_conb_aligned.
  - intros Ω P s C p A ps. now apply rename_morphism_conb_aligned.
  - intros Ω P i A ps. now apply rename_generator_aligned.
  - intros Ω P s i A ps. now apply rename_lift_aligned.
  - intros Ω P C fs. now apply rename_natural_aligned.
Qed.

Lemma weaken_typed_term_aligned (slices : aligned_slice_ambient_transport) Σ Δ F t A :
  definitions_ok Σ -> derivable Σ (j_ctx (F ++ Δ)) -> derivable Σ (j_tm Δ t A) ->
  derivable Σ (j_tm (F ++ Δ) (wk (length F) t) (wk_ty (length F) A)).
Proof.
  intros checked formed term.
  pose proof (derivable_renaming_aligned Σ checked slices _ term Δ (F ++ Δ) []
    (Nat.add (length F)) eq_refl (typed_renaming_weaken Σ Δ F formed)) as image.
  change (derivable Σ (j_tm (F ++ Δ)
    (ren (up_ren 0 (Nat.add (length F))) t)
    (ren_ty (up_ren 0 (Nat.add (length F))) A))) in image.
  assert (agree : forall i, up_ren 0 (Nat.add (length F)) i = length F + i).
  { intro i. exact (shift_lookup 0 (Nat.add (length F)) i). }
  now rewrite (ren_tm_ext _ _ agree), (ren_ty_ext _ _ agree) in image.
Qed.

Lemma typed_substitution_action_extend (slices : aligned_slice_ambient_transport) Σ Γ Δ f A :
  definitions_ok Σ -> typed_substitution_action Σ Γ Δ f ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_ty Δ (sub_ty f A)) ->
  typed_substitution_action Σ (A :: Γ) (sub_ty f A :: Δ) (up_sub 1 f).
Proof.
  intros checked. apply typed_substitution_action_extend_with.
  intros Δ' F t T. exact (weaken_typed_term_aligned slices Σ Δ' F t T checked).
Qed.

Lemma typed_substitution_action_prefix (slices : aligned_slice_ambient_transport) Σ Γ Δ f F :
  definitions_ok Σ -> typed_substitution_action Σ Γ Δ f ->
  derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_ctx (sub_ctx f F ++ Δ)) ->
  typed_substitution_action Σ (F ++ Γ) (sub_ctx f F ++ Δ) (up_sub (length F) f).
Proof.
  intros checked. apply typed_substitution_action_prefix_with.
  intros Δ' E t A. exact (weaken_typed_term_aligned slices Σ Δ' E t A checked).
Qed.

Theorem substitute_variable_under_prefix (slices : aligned_slice_ambient_transport) Σ Γ Δ F s i A ps :
  definitions_ok Σ -> derivable Σ (j_sub Δ s Γ) ->
  derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_ctx (sub_ctx (at_ s) F ++ Δ)) ->
  rule_tm Σ (F ++ Γ) (var i) = Some (ps, A) ->
  let f := up_sub (length F) (at_ s) in
  derivable Σ (j_tm (sub_ctx (at_ s) F ++ Δ) (sub f (var i)) (sub_ty f A)).
Proof.
  intros checked substitution source target row.
  eapply substitute_variable_row; [|exact row].
  apply typed_substitution_action_prefix; try assumption.
  now apply complete_substitution_action.
Qed.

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
