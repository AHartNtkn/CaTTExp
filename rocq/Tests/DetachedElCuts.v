(* A local pullback source retains its El and crosses a different El block. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Places.
From CaTTExp.Facts Require Import BasedSignatureFormation BasedSignatureInterleaving LastCommaCovariance
  MorphismTelescopeFormation PasteSubstitution PlacesAmbientOrdinaryComma RecordedMotivePlacement
  RecordedSignatureSyntax RelativePlaceLookup RelativePlacementFrame RelativePlacementTransport
  RelativePlacementViews SignatureContextSubstitution SliceProjectionSteps SourceSubstitution
  StructuredLiftFormation StructuredSignatureFormation.
Import ListNotations.

Local Definition earlier := [el Cocart After; carrier].
Local Definition later := [el Cart Before; carrier].
Local Definition whole := later ++ earlier.
Local Definition X := var fib_size.
Local Definition E := var (fib_size - 1).
Local Definition p := var (fib_size - 2).
Local Definition W := pull E X X p (id_ob X).
Local Definition source := wk (total entry_size later) W.
Local Definition ambient_codomain := var (total entry_size whole).
Local Definition declaration := field (maps [source] ambient_codomain) [Some 2].

Example removed_band_resolves_an_el :
  detached_prefix later /\
  exists F, el_of later fib_size = Some F.
Proof. split; [exact I|]. eexists. reflexivity. Qed.

Local Lemma prior_pull_covariant : cov earlier [] None W.
Proof.
  assert (source_cov : cov earlier [] None E) by (apply cov_carrier; discriminate).
  assert (base_cov : cov earlier [] None X) by (apply cov_carrier; discriminate).
  unfold W. apply covariance_of_pull.
  - exact (covariance_after_prefix [carrier] earlier E source_cov).
  - exact (covariance_after_prefix [canonical_first E; carrier] earlier X base_cov).
  - exact (covariance_after_prefix [canonical_second X; canonical_first E; carrier] earlier X base_cov).
Qed.

Local Lemma source_covariant : cov whole [] None source.
Proof. exact (covariance_after_prefix later earlier W prior_pull_covariant). Qed.

Local Lemma source_recorded : recorded whole source (Some 2).
Proof.
  split; [cbn [whole later earlier app length]; lia|].
  exists W. reflexivity.
Qed.

Example pullback_motive_crosses_a_resolved_el : recorded_motive_target whole 2 source.
Proof.
  exact (recorded_covariant_motive_target whole 2 source source_covariant source_recorded).
Qed.

Local Lemma declaration_placed : all_entries AnySignature [] [] None (declaration :: whole).
Proof.
  assert (target : over_ctx (total entry_size whole) ambient_codomain)
    by (exists (var 0); change (var (total entry_size whole + 0) = var (total entry_size whole)); now rewrite Nat.add_0_r).
  constructor; [repeat constructor; discriminate || exact I|].
  unfold declaration. apply ok_field.
  - exact I.
  - exact I.
  - constructor; [exact source_recorded|constructor].
  - apply between_any; [reflexivity| | |].
    + constructor; [exact source_covariant|constructor].
    + apply cov_fixed, fixed_over. exact target.
    + intro impossible. exfalso. exact (impossible eq_refl).
  - intros _. split; [exact I|reflexivity].
Qed.

Example checked_morphism_across_an_el_cut Σ :
  definitions_ok Σ -> checked_signature_morphism_formation Σ First (declaration :: whole).
Proof.
  intro checked.
  exact (baseless_placed_signature_morphism_formation Σ First _ checked declaration_placed).
Qed.

(* Raw replacement cannot drop a companion while keeping its carrier. *)
Local Definition retained_carrier_family := itself X (Fam Cocart After (vs 0 fib_size)).

Example boundary_split_erases_a_family_of_a_retained_carrier :
  star_term earlier [] None retained_carrier_family /\
  ~ star_term [carrier] [] None
    (sub_value (replace_variables [el Cocart After] []) retained_carrier_family).
Proof.
  split.
  - apply itself_ok. exact (family_el earlier [] None fib_size (Fam Cocart After (vs 0 fib_size)) eq_refl).
  - intro impossible.
    assert (family : family_ok [carrier] [] None (var 0)
      (sub_fam (replace_variables [el Cocart After] []) (Fam Cocart After (vs 0 fib_size))))
      by now inversion impossible.
    inversion family; subst.
    + match goal with H : over_ctx _ (var 0) |- _ => destruct H as [T equation] end.
      destruct T; discriminate equation.
    + discriminate.
Qed.

Module SplitProjectionCuts.
Local Definition older := [carrier].
Local Definition later := [proj (wk 1 top)].
Local Definition prefix := later ++ older.
Local Definition W := times (var 0) top.
Local Definition source := wk 1 W.
Local Definition declaration := field (maps [source] (var 1)) [Some 1].
Local Definition trailing_comparison := over (wk 1 (bang source)).
Local Definition whole := trailing_comparison :: declaration :: prefix.

Example removed_projection_is_a_companion : ~ detached_prefix later.
Proof. exact id. Qed.

Example comma_uses_retained_carrier : ~ over_ctx 1 W.
Proof.
  unfold W, times, times_sg.
  apply ordinary_carrier_comma_not_over_ctx. lia.
Qed.

Local Lemma prefix_source_covariance : cov prefix [] None source.
Proof.
  unfold source, W, times, times_sg. rewrite wk_as_sub, comma_gen_substitution.
  apply covariance_of_ordinary_carrier_comma with (i := 1).
  - now exists top.
  - now exists top.
  - reflexivity.
  - exact (carrier_at_prefix later []).
Qed.

Local Lemma source_scope : recorded prefix source (Some 1).
Proof. split; [cbn; lia|]. now exists W. Qed.

Local Lemma projection_split_field_placed m :
  m = FirstOnly \/ m = AnySignature ->
  all_entries m [] [] None (declaration :: prefix).
Proof.
  intro allowed.
  assert (point : carrier_at prefix 1) by exact (carrier_at_prefix later []).
  constructor.
  - constructor.
    + repeat constructor.
    + apply ok_proj; [destruct allowed as [-> | ->]; discriminate|].
      apply fixed_over. now exists top.
  - unfold declaration. apply ok_field.
    + exact I.
    + exact I.
    + constructor; [exact source_scope|constructor].
    + destruct allowed as [-> | ->].
      * apply between_first; [reflexivity|constructor; [exact prefix_source_covariance|constructor]|exact point].
      * apply between_any; [reflexivity|constructor; [exact prefix_source_covariance|constructor]| |].
        -- apply cov_carrier. discriminate.
        -- intros _. exact point.
    + intros _. split; [exact I|reflexivity].
Qed.

Local Lemma whole_placed m :
  m = FirstOnly \/ m = AnySignature -> all_entries m [] [] None whole.
Proof.
  intro allowed. constructor; [now apply projection_split_field_placed|].
  unfold trailing_comparison, declaration. apply ok_over.
  - destruct allowed as [-> | ->]; discriminate.
  - discriminate.
  - now exists (bang source).
Qed.

Example checked_morphism_at_split_projection Σ Γ s T δ :
  definitions_ok Σ -> telescope_contracts Σ Γ (eMor (Sg First whole) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked contraction.
  exact (baseless_placed_mor_contraction_formation Σ Γ First whole s T δ
    checked (whole_placed AnySignature (or_intror eq_refl)) contraction).
Qed.

Example checked_lift_at_split_projection Σ Γ s T δ :
  definitions_ok Σ -> telescope_contracts Σ Γ (eLift (Sg First whole) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked contraction.
  exact (baseless_first_lift_contraction_formation Σ Γ whole s T δ
    checked (whole_placed FirstOnly (or_introl eq_refl)) contraction).
Qed.
End SplitProjectionCuts.

Module SplitElRetainedPull.
Local Definition earlier := [carrier; el Cocart After; carrier].
Local Definition removed := [el Cart Before].
Local Definition prefix := removed ++ earlier.
Local Definition F := Fam Cocart After (vs 9 fib_size).
Local Definition carrier_old := var 17.
Local Definition W := pull (fam_total F) carrier_old carrier_old (fam_map F) (id_ob carrier_old).
Local Definition W0 := pull (var 8) (var 9) (var 9) (var 7) (id_ob (var 9)).
Local Definition declaration := field (maps [W] (var 18)) [Some 3].

Example split_removes_an_attached_el : ~ detached_prefix (source_later prefix 3).
Proof. exact id. Qed.

Local Lemma split_original_el : el_of prefix 17 = Some F.
Proof. reflexivity. Qed.

Local Lemma pull_at_prefix : wk (total entry_size removed) W0 = W.
Proof.
  change (wk 8 (gen (pull_sg (var 8) (var 9) (var 9) (var 7) (id_ob (var 9))) 0) = W).
  rewrite wk_as_sub, subst_pull_part, subst_identity. reflexivity.
Qed.

Local Lemma split_source_recorded : recorded prefix W (Some 3).
Proof.
  split; [cbn; lia|].
  exists W0. exact pull_at_prefix.
Qed.

Local Lemma split_source_covariance : cov prefix [] None W.
Proof.
  assert (earlier_pull : cov earlier [] None W0).
  {
    assert (target : cov earlier [] None (var 9)) by (apply cov_carrier; discriminate).
    assert (total : cov earlier [] None (var 8)) by (apply cov_carrier; discriminate).
    unfold W0. apply covariance_of_pull.
    - exact (covariance_after_prefix [carrier] earlier _ total).
    - exact (covariance_after_prefix [canonical_first (var 8); carrier] earlier _ target).
    - exact (covariance_after_prefix
        [canonical_second (var 9); canonical_first (var 8); carrier] earlier _ target).
  }
  rewrite <- pull_at_prefix.
  exact (covariance_after_prefix removed earlier W0 earlier_pull).
Qed.

Example checked_split_el_motive : recorded_motive_target prefix 3 W.
Proof.
  exact (recorded_covariant_motive_target prefix 3 W split_source_covariance split_source_recorded).
Qed.

Example split_el_value_placement :
  star_term earlier [] None (itself (var 9) (Fam Cocart After (vs 1 fib_size))).
Proof.
  apply (star_term_after_arbitrary_cut removed).
  change (star_term prefix [] None (itself carrier_old F)).
  apply itself_ok, family_el. exact split_original_el.
Qed.

Local Lemma split_el_field_placed : all_entries AnySignature [] [] None (declaration :: prefix).
Proof.
  constructor; [now repeat constructor|].
  unfold declaration. apply ok_field; [exact I|exact I| | |].
  - constructor; [exact split_source_recorded|constructor].
  - apply between_any; [reflexivity| | |].
    + constructor; [exact split_source_covariance|constructor].
    + apply cov_fixed, fixed_over. now exists (var 0).
    + intro impossible. exact (False_rect _ (impossible eq_refl)).
  - intros _. split; reflexivity || exact I.
Qed.

Example split_el_field_morphism Σ :
  definitions_ok Σ -> checked_signature_morphism_formation Σ First (declaration :: prefix).
Proof.
  intro checked.
  exact (baseless_placed_signature_morphism_formation Σ First _ checked split_el_field_placed).
Qed.
End SplitElRetainedPull.
