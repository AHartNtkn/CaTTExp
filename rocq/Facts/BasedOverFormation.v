(* The computed type and sources of an ordinary over-cell. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowMoveScope BasedOrdinaryFormation BasedProjectionFormation CheckedSignaturePrefixes BasedSourceActions ConeSubstitution
  MorphismAtomScope OrdinaryMorphismFormation PartSourceArity PartSourceScope PlacesAmbientSyntax RecordedMotivePlacement RecordedSignatureSyntax
  RelativePlacementTransport SignaturePlacedContextSubstitution SignatureScope SourceMap
  SourceSubstitution.
Import ListNotations.

Local Lemma declared_projection_target_ambient m bz es i p B :
  all_entries m [] [] bz es ->
  proj_of es i = Some (p, B) -> over_ctx (total entry_size es) B.
Proof.
  intros placed found.
  unfold proj_of, locate in found.
  destruct (locate_ [] es i) as [[[[later target] earlier] part]|] eqn:locate; try discriminate.
  destruct later as [|next later]; try discriminate.
  destruct next as [|B0| | | | | | | | |], target; try discriminate.
  injection found as _ <-.
  destruct (locate_decomposition _ _ _ _ _ _ _ locate) as (layout & within & offset).
  cbn [entry_size] in within. replace part with 0 in offset by lia.
  cbn [rev app total entry_size] in layout, offset.
  rewrite <- app_assoc in layout. cbn [app] in layout.
  assert (declared : all_entries m [] [] bz (proj B0 :: carrier :: earlier)).
  { apply (SignaturePlacedContextSubstitution.all_entries_suffix _ _ _ _ (rev later)).
    now rewrite layout. }
  assert (locally_fixed : fixed (carrier :: earlier) [] bz B0).
  { inversion declared as [|? ? ? ? ? ? _ head]; subst.
    inversion head; subst. now rewrite app_nil_r in *. }
  destruct (fixed_empty_hidden_over_ctx _ _ _ locally_fixed) as [T <-].
  exists T. rewrite wk_add. f_equal.
  rewrite <- layout, total_entry_size_app, (reversed_entry_width later).
  cbn [total entry_size] in *. lia.
Qed.

Local Lemma recorded_source_after_field es A R X r :
  recorded es X r -> recorded (field A R :: es) (wk 1 X) r.
Proof.
  destruct r as [r|].
  - intros [bound [Y <-]]. split; [cbn [length]; lia|].
    exists Y. cbn [length]. replace (S (length es) - r) with (S (length es - r)) by lia.
    cbn [firstn total entry_size]. now rewrite wk_add.
  - intros [Y <-]. exists Y. cbn [total entry_size]. now rewrite wk_add.
Qed.

Theorem ordinary_over_part_data m bz es A R w :
  all_entries m [] [] bz (over w :: field A R :: es) ->
  let prefix := field A R :: es in let T := part_ty prefix (over w) 0 in
  of_maps T /\
  fst (base_type T) = map (wk 1) (fst (base_type A)) /\
  Forall2 (recorded prefix) (fst (base_type T)) R /\
  over_ctx (total entry_size prefix) (snd (base_type T)) /\
  part_sources prefix (over w) 0 = with_records (fst (base_type T)) R.
Proof.
  intros checked prefix T.
  inversion checked as [|? ? ? ? ? ? tail top]; subst.
  assert (projection : proj_of es (target_of A) <> None) by (now inversion top).
  assert (maps : of_maps A).
  { inversion tail as [|? ? ? ? ? ? _ field_placed]; subst. now inversion field_placed. }
  assert (recorded_sources : Forall2 (recorded es) (fst (base_type A)) R).
  { inversion tail as [|? ? ? ? ? ? _ field_placed]; subst. now inversion field_placed. }
  pose proof (SignatureScope.projection_shift A R es projection) as exists_shifted.
  fold prefix in exists_shifted.
  destruct (proj_of prefix (target_of (wk_ty 1 A))) as [[p B]|] eqn:found; [|contradiction].
  pose proof (declared_projection_target_ambient m bz prefix _ _ _ tail found) as ambient.
  assert (sources : inputs (view (wk_ty 1 A)) = map (wk 1) (fst (base_type A))).
  { unfold inputs, wk_ty, wk. rewrite renamed_hom_base, map_type_base by exact maps.
    now destruct (base_type A). }
  assert (base : base_of (view T) = Some (map (wk 1) (fst (base_type A)), B)).
  {
    unfold T, prefix. cbn [part_ty declared]. fold prefix. rewrite found.
    rewrite eqT_base, ArrowMoveScope.view_ty_of_base, PartSourceArity.postc_same_inputs, sources.
    reflexivity.
  }
  assert (mapped : of_maps T).
  { clearbody T. induction T; cbn [of_maps view base_of] in *; [discriminate|exact I|now apply IHT]. }
  rewrite map_type_base in base by exact mapped.
  assert (base_eq : base_type T = (map (wk 1) (fst (base_type A)), B)) by congruence.
  rewrite base_eq. cbn [fst snd].
  split; [exact mapped|]. split; [reflexivity|].
  split.
  - change (Forall2 (recorded prefix) (map (wk 1) (fst (base_type A))) R).
    assert (shifted : forall sources records,
      Forall2 (recorded es) sources records ->
      Forall2 (recorded prefix) (map (wk 1) sources) records).
    {
      intros source_list records compatible. induction compatible; cbn [map].
      - constructor.
      - constructor; [|exact IHcompatible]. unfold prefix. now apply recorded_source_after_field.
    }
    now apply shifted.
  - split; [exact ambient|].
    unfold prefix. cbn [part_sources declared]. now rewrite sources.
Qed.

Local Lemma operation_source_after_field es A R X r :
  operation_source es X r -> operation_source (field A R :: es) (wk 1 X) r.
Proof.
  destruct 1 as [Y|Y r record covariance guard].
  - rewrite wk_add. apply omitted_operation_source.
  - apply recorded_operation_source.
    + now apply recorded_source_after_field.
    + apply (covariance_after_detached_prefix [field A R]); [exact I|exact covariance].
    + destruct record as [within [T lowered]].
      unfold recorded_motive_target, source_at_record, source_later, source_earlier in guard |- *.
      change (wk (total entry_size (firstn (length es - r) es)) T = Y) in lowered. subst Y.
      cbn [length]. replace (S (length es) - r) with (S (length es - r)) by lia.
      cbn [firstn skipn total entry_size]. rewrite wk_add, !unwk_wk. now rewrite unwk_wk in guard.
Qed.

Theorem checked_over_component_and_identity Σ Γ d es A R w σ τ h x y :
  definitions_ok Σ -> any_signature (Sg d (over w :: field A R :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (over w :: field A R :: es))) ->
  Forall2 (operation_source es) (fst (base_type A)) R ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (over w :: field A R :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (over w :: field A R :: es))) ->
  let prefix := field A R :: es in let P := Sg d prefix in let ones := one_mor d prefix σ in
  derivable Σ (j_ctx (morphism_frame P σ ++ Γ)) ->
  checked_suffix_frames Σ Γ d prefix ->
  checked_suffix_frames Σ (morphism_frame P σ ++ Γ) d
    (entries (wk_sg (sg_size P + sg_mor P) P)) ->
  derivable Σ (j_args Γ h (mor_ctx P σ τ ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)) ->
  derivable Σ (j_ty Γ (comp_ty d prefix (over w) 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d prefix (over w) 0 (x :: σ) ones)
    (comp_ty d prefix (over w) 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked any premises records source target prefix P ones frame frames framesW morphism identity.
  destruct (any_signature_entries _ any) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any premises) as [scope display].
  destruct (ordinary_component_sources_scoped (length Γ) AnySignature d prefix (over w) 0 bz
    ltac:(discriminate) ltac:(cbn [mor_size]; lia) ltac:(cbn [mor_size]; lia)
    placed scope display) as (_ & _ & _ & _ & scoped).
  set (T := part_ty prefix (over w) 0).
  destruct (ordinary_over_part_data AnySignature bz es A R w placed)
    as (based & base_shape & relative & ambient & sources).
  fold prefix T in based, base_shape, relative, ambient, sources.
  assert (moved : Forall2 (operation_source prefix) (fst (base_type T)) R).
  {
    assert (lifted : forall Xs rs, Forall2 (operation_source es) Xs rs ->
      Forall2 (operation_source prefix) (map (wk 1) Xs) rs).
    {
      intros Xs rs relation. induction relation; cbn [map].
      - constructor.
      - constructor; [now apply operation_source_after_field|exact IHrelation].
    }
    rewrite base_shape. now apply lifted.
  }
  assert (guard : cov (dummies (total mor_size prefix) ++ prefix) [] None
    (wk (total mor_size prefix) (snd (base_type T)))).
  { apply covariance_after_morphism_dummies, cov_fixed, fixed_over. now rewrite app_nil_r. }
  assert (field_sources : part_sources prefix (field T R) 0 = part_sources prefix (over w) 0).
  { rewrite sources. cbn [part_sources]. unfold inputs. now rewrite map_type_base by exact based. }
  apply (checked_ordinary_component_and_identity Σ Γ d prefix (over w) T R σ τ h x y);
    try assumption; try reflexivity.
  - now apply any_signature_tail in any.
  - now apply checked_signature_premises_tail in premises.
  - intros s t k j. cbn [comp_ty cut entry_size]. now rewrite field_sources.
  - intros s j. cbn [one_comp cut entry_size]. now rewrite field_sources.
  - exact (Forall_inv premises).
Qed.
