(* A local pullback source retains its El and crosses a different El block. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Places.
From CaTTExp.Facts Require Import BasedSignatureFormation BasedSignatureInterleaving LastCommaCovariance
  MorphismTelescopeFormation PlacesAmbientOrdinaryComma RecordedAmbientMotive RecordedMotivePlacement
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
  - exact (covariance_after_detached_prefix [carrier] earlier E I source_cov).
  - exact (covariance_after_detached_prefix [canonical_first E; carrier] earlier X I base_cov).
  - exact (covariance_after_detached_prefix [canonical_second X; canonical_first E; carrier] earlier X I base_cov).
Qed.

Local Lemma source_covariant : cov whole [] None source.
Proof. exact (covariance_after_detached_prefix later earlier W I prior_pull_covariant). Qed.

Local Lemma source_recorded : recorded whole source (Some 2).
Proof.
  split; [cbn [whole later earlier app length]; lia|].
  exists W. reflexivity.
Qed.

Example pullback_motive_crosses_a_resolved_el : recorded_motive_target whole 2 source.
Proof.
  apply recorded_covariant_motive_target_at_cut_preserving_el.
  - exact I.
  - exact source_covariant.
  - exact source_recorded.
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
  intro checked. apply structured_signature_morphism_formation; [exact checked|].
  apply structured_signature_ordinary; [now repeat constructor|].
  apply ordinary_field_head_from_recorded_cuts; [exact declaration_placed|].
  intros r [equal|absent]; [injection equal as <-; right; exact I|contradiction].
Qed.

(* The removed El triple was used only as input to a displayed pullback. *)
Example hidden_pull_origin_survives_erasing_its_el :
  let F := target_fam later (maps [] (var fib_size)) in
  let Z := top in let S := core Z in let t := top in
  let g := replace_variables later [] in
  lies_over [] (sub g Z) []
    (sub g (pull (fam_total F) S (var fib_size) (fam_map F) t))
    (sub g (gen (pull_sg (fam_total F) S (var fib_size) (fam_map F) t) 2)).
Proof.
  intros F Z S t g.
  assert (source : slice_value_origin later Z S
    (pull (fam_total F) S (var fib_size) (fam_map F) t)
    (gen (pull_sg (fam_total F) S (var fib_size) (fam_map F) t) 2)).
  {
    apply slice_origin_pull. left.
    exact (slice_origin_el later Z fib_size F eq_refl).
  }
  assert (original : lies_over later Z []
    (pull (fam_total F) S (var fib_size) (fam_map F) t)
    (gen (pull_sg (fam_total F) S (var fib_size) (fam_map F) t) 2)).
  {
    pose proof (lies_value later Z [] _ _ source) as shifted.
    cbn [total] in shifted. now rewrite !wk_zero in shifted.
  }
  destruct (RelativePlacementTransport.placement_replacement_family later [] I I)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & transport_lies & _).
  apply (transport_lies later Z [] _ _ original g [] [] (sub g Z)).
  split.
  - exists g. split; [intro i; symmetry; apply SignatureContextSubstitution.up_sub_zero|now split].
  - split.
    + assert (agree : forall i, g i = up_sub (total entry_size [])
        (replacement_sub [] later []) i).
      { intro i. unfold replacement_sub. cbn [total]. now rewrite !SignatureContextSubstitution.up_sub_zero. }
      exact (replace_hidden later [] [] [] [] (Some Z) g I agree).
    + split; [exact I|constructor].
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

Example removed_projection_preserves_El_lookup :
  el_lookup_neutral later /\ ~ detached_prefix later.
Proof. split; [exact I|exact id]. Qed.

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

Local Lemma whole_supported : structured_signature_entries whole.
Proof.
  apply structured_signature_ordinary.
  - apply structured_signature_ordinary; [now repeat constructor|].
    apply ordinary_field_head_from_recorded_cuts; [now apply projection_split_field_placed; right|].
    intros r [equal|absent]; [injection equal as <-; right; exact I|contradiction].
  - unfold trailing_comparison, declaration.
    apply ordinary_over_head_from_recorded_cuts; [exact (whole_placed _ (or_intror eq_refl))|].
    intros r [equal|absent]; [injection equal as <-; right; exact I|contradiction].
Qed.

Example checked_morphism_at_split_projection Σ Γ s T δ :
  definitions_ok Σ -> telescope_contracts Σ Γ (eMor (Sg First whole) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intro checked. apply structured_signature_mor_contraction_formation; [exact checked|exact whole_supported].
Qed.

Example checked_lift_at_split_projection Σ Γ s T δ :
  definitions_ok Σ -> telescope_contracts Σ Γ (eLift (Sg First whole) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intro checked.
  apply interleaved_ordinary_lift_contraction_formation; [exact checked|exact whole_supported|].
  apply placed_sg.
  - now apply whole_placed; left.
  - now repeat constructor.
  - reflexivity.
Qed.
End SplitProjectionCuts.
