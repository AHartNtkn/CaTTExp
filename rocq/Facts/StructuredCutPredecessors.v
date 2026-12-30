(* Supply the actual and generic record cuts from checked shorter signatures. *)
From Stdlib Require Import List PeanoNat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedSourceActions CheckedSignaturePrefixes ConeSubstitution MorphismPrefixFormation
  OperationFramePlugs OrdinaryMorphismFormation PlacesAmbientPlacement PlacesAmbientSyntax RecordedSignatureSyntax
  RuleWidths StructuredRowFormation StructureSourceSubstitution.
Import ListNotations.

Definition checked_suffix_morphisms Σ d es :=
  forall later earlier k, later ++ earlier = es ->
  checked_signature_morphism_formation Σ d (entries (wk_sg k (Sg d earlier))).

Lemma checked_suffix_morphisms_weaken Σ d es k :
  checked_suffix_morphisms Σ d es ->
  checked_suffix_morphisms Σ d (entries (wk_sg k (Sg d es))).
Proof.
  intros available later earlier a layout.
  pose proof (firstn_skipn (length later) es) as split_at.
  set (left := firstn (length later) es). set (right := skipn (length later) es).
  fold left right in split_at.
  assert (image : entries (wk_sg k (Sg d es)) =
    substitute_entries (up_sub (total entry_size right) (MorphismTelescopeFormation.shift_variables k)) left
      ++ entries (wk_sg k (Sg d right))).
  {
    rewrite !CheckedSignaturePrefixes.weakened_entries_eq. rewrite <- split_at at 1.
    apply substitute_entries_app.
  }
  assert (width_left : length left = length later).
  {
    unfold left. rewrite length_firstn.
    assert (same : length (entries (wk_sg k (Sg d es))) = length es).
    { rewrite CheckedSignaturePrefixes.weakened_entries_eq. apply substitute_entries_length. }
    rewrite <- same, <- layout, length_app. apply Nat.min_l. exact (Nat.le_add_r _ _).
  }
  assert (found : earlier = entries (wk_sg k (Sg d right))).
  {
    assert (loss : skipn (length later) (later ++ earlier) = earlier).
    { rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    rewrite <- loss, layout, image, skipn_app, substitute_entries_length, width_left, Nat.sub_diag.
    rewrite skipn_all2 by now rewrite substitute_entries_length, width_left.
    reflexivity.
  }
  rewrite found. change (Sg d (entries (wk_sg k (Sg d right)))) with (wk_sg k (Sg d right)).
  rewrite OperationFramePlugs.weaken_signature_twice.
  exact (available left right (k+a) split_at).
Qed.

Lemma checked_suffix_frames_from_morphisms Σ Γ d es :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  checked_suffix_morphisms Σ d es ->
  checked_suffix_frames Σ Γ d es.
Proof.
  intros checked any premises available left right s layout source.
  destruct (checked_signature_suffix Σ Γ d left right ltac:(now rewrite layout) ltac:(now rewrite layout))
    as [any_tail premises_tail].
  exact (morphism_frame_from_checked_tail Σ Γ d right s checked any_tail premises_tail source
    (available left right (total entry_size right) layout)).
Qed.

Theorem checked_structured_cut_from_suffix_morphisms Σ Γ d es r s :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  derivable Σ (j_args Γ s (sg_ctx es)) -> checked_suffix_morphisms Σ d es ->
  structured_cut_formation Σ Γ d es r s.
Proof.
  intros checked any premises source available.
  set (later := source_later es r). set (earlier := source_earlier es r).
  assert (layout : later ++ earlier = es) by apply firstn_skipn.
  destruct (checked_signature_suffix Σ Γ d later earlier ltac:(now rewrite layout) ltac:(now rewrite layout))
    as [any_tail premises_tail].
  set (u := skipn (total entry_size later) s). set (Q := Sg d earlier).
  set (F := morphism_frame Q u). set (k := sg_size Q + sg_mor Q).
  set (W := wk_sg k Q).
  assert (source_tail : derivable Σ (j_args Γ u (sg_ctx earlier))).
  { unfold u. rewrite <- (signature_context_suffix later earlier), layout. now apply arguments_skipn. }
  assert (available_tail : checked_suffix_morphisms Σ d earlier).
  {
    intros left right amount <-. apply (available (later ++ left)).
    now rewrite <- app_assoc.
  }
  pose proof (morphism_frame_from_checked_tail Σ Γ d earlier u checked any_tail premises_tail source_tail
    (available later earlier (total entry_size earlier) layout)) as frame.
  fold Q F in frame.
  destruct (any_signature_entries _ any_tail) as [bz placed].
  assert (W_dir : W = Sg d (entries W)) by reflexivity.
  assert (anyW : any_signature W).
  { unfold W. rewrite ConeSubstitution.wk_sg_as_sub. now apply any_signature_ambient_substitution. }
  assert (dataW : Forall (derivable Σ) (sg_ok (F ++ Γ) W)).
  {
    unfold W, k. rewrite <- (morphism_frame_width Q u).
    exact (checked_signature_premises_weaken Σ Γ F AnySignature bz d earlier checked frame placed premises_tail).
  }
  assert (frames : checked_suffix_frames Σ (F ++ Γ) d (entries W)).
  {
    rewrite W_dir in anyW, dataW.
    apply checked_suffix_frames_from_morphisms; try assumption.
    unfold W. now apply checked_suffix_morphisms_weaken.
  }
  pose proof (available later earlier 0 layout) as original.
  rewrite StructureSourceSubstitution.wk_sg_zero in original.
  destruct (original Γ u u any_tail premises_tail source_tail source_tail) as [_ identity].
  exact (conj frame (conj frames identity)).
Qed.

Theorem structured_row_predecessor_data Σ Γ d es r s :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  derivable Σ (j_args Γ s (sg_ctx es)) -> checked_suffix_morphisms Σ d es ->
  let U := Sg d es in let F := morphism_frame U s in let Δ := F ++ Γ in
  let k := sg_size U + sg_mor U in let W := wk_sg k U in
  let ones := one_mor d es s in
  derivable Σ (j_ctx Δ) /\ derivable Σ (j_args Γ ones (mor_ctx U s s ones)) /\
  structured_cut_formation Σ Γ d es r s /\
  structured_cut_formation Σ Δ d (entries W) r (map (wk k) s).
Proof.
  intros checked any premises source available U F Δ k W ones.
  pose proof (checked_suffix_frames_from_morphisms Σ Γ d es checked any premises available [] es s eq_refl source) as frame.
  fold U F Δ in frame.
  pose proof (available [] es 0 eq_refl) as original.
  rewrite StructureSourceSubstitution.wk_sg_zero in original.
  destruct (original Γ s s any premises source source) as [_ identity].
  destruct (any_signature_entries _ any) as [bz placed].
  pose proof (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked any premises) as [scope context].
  destruct (frame_generic_arguments_at_placement Σ Γ d es s AnySignature bz checked placed scope context source frame)
    as (_ & sourceW & _).
  fold U F Δ k W in sourceW.
  assert (widthF : length F = k) by apply morphism_frame_width.
  assert (anyW : any_signature W).
  { unfold W. rewrite ConeSubstitution.wk_sg_as_sub. now apply any_signature_ambient_substitution. }
  assert (premisesW : Forall (derivable Σ) (sg_ok Δ W)).
  {
    unfold W, Δ. rewrite <- widthF.
    exact (checked_signature_premises_weaken Σ Γ F AnySignature bz d es checked frame placed premises).
  }
  assert (direction : W = Sg d (entries W)) by reflexivity.
  rewrite direction in anyW, premisesW.
  exact (conj frame (conj identity (conj
    (checked_structured_cut_from_suffix_morphisms Σ Γ d es r s checked any premises source available)
    (checked_structured_cut_from_suffix_morphisms Σ Δ d (entries W) r (map (wk k) s)
      checked anyW premisesW sourceW (checked_suffix_morphisms_weaken Σ d es k available))))).
Qed.
