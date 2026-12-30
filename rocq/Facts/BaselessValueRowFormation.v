(* The first comparison of a checked baseless row with an object source. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BaselessValueSourceFormation CheckedSignaturePrefixes FamilyValueComponents
  FamilyValueSourceActions OperationFramePlugs OrdinaryMorphismFormation PartSourceArity PartSourceScope
  PlacesAmbientSyntax RecordedAmbientMotive RecordedSignatureSyntax RelativePlaceLookup RelativePlacementTransport RuleWidths SimultaneousWhiskArguments
  SignaturePartsSubstitution SignaturePrefixes SignatureProjectionTyping SignatureScope SourceSubstitution
  StructuredCutPredecessors StructuredRowFormation StructuredRowTargets StructuredSecondFormation StructuredSecondTargets
  StructuredValueGenericPlacement StructuredValueInputs Presupposition TypedRenaming.
Import ListNotations.

Theorem checked_initial_baseless_row_component Σ Γ d es e w r σ τ h :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> part_sources es e 0 = [of_value w r] ->
  (r <> None -> uses_object_source w) ->
  (forall k, r = Some k -> empty_or_detached_recorded_cut es k) ->
  checked_suffix_morphisms Σ d es ->
  derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (e :: es))) ->
  let s := skipn (entry_size e) σ in let t := skipn (entry_size e) τ in
  let ones := one_mor d es s in
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) s t ones)) ->
  derivable Σ (j_ty Γ (comp_ty d es e 0 σ τ h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 0 σ ones) (comp_ty d es e 0 σ σ ones ones)).
Proof.
  intros checked any premises placed shape sources ordinary cuts suffixes σ_typed τ_typed s t ones morphism.
  set (A := part_ty es e 0).
  assert (positive : 0 < entry_size e).
  {
    clear -shape.
    destruct e as [|B|v s|A R|u|w q|t u bs q|k F G q bs|w q|t q|F G q bs];
      cbn [value_entry entry_size] in *; try contradiction; try lia.
    destruct k, bs; cbn; lia.
  }
  assert (width : 0 < mor_size e <= 2).
  { clear -shape. destruct e; cbn [value_entry mor_size] in *; try contradiction; lia. }
  assert (noncarrier : e <> carrier) by (intros ->; contradiction).
  assert (entry : entry_ok AnySignature [] [] None es e) by now inversion placed.
  assert (tail : all_entries AnySignature [] [] None es) by now inversion placed.
  pose proof (any_signature_tail _ _ _ any) as any_tail.
  pose proof (checked_signature_premises_tail _ _ _ _ _ premises) as data_tail.
  pose proof (StructuredValueInputs.initial_component_context Σ Γ es e positive (Forall_inv premises)) as declared.
  fold A in declared.
  destruct (StructuredRowFormation.typed_initial_declaration Σ Γ es e σ positive σ_typed) as [ss x_typed].
  destruct (StructuredRowFormation.typed_initial_declaration Σ Γ es e τ positive τ_typed) as [tt y_typed].
  fold s A in ss, x_typed. fold t A in tt, y_typed.
  destruct (StructuredValueInputs.value_entry_initial_base_for_value es e w r shape sources) as (Y & base).
  fold A in base.
  assert (based : of_maps A).
  { clear -base. induction A; cbn [view base_of of_maps] in *; try discriminate; auto. }
  rewrite map_type_base in base by exact based. injection base as base.
  assert (base_inputs : fst (base_type A) = [val_total w]) by now rewrite base.
  assert (domains : forall u, inputs (view (sub_ty (at_ u) A)) = [sub (at_ u) (val_total w)]).
  {
    intro u. rewrite OperationFramePlugs.map_field_inputs, base_type_substitution
      by (exact based || now apply of_maps_substitution).
    now rewrite base.
  }
  pose proof (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any premises) as [scope context].
  destruct (ordinary_component_sources_scoped (length Γ) AnySignature d es e 0 None
    noncarrier (Logic.proj2 width) (Logic.proj1 width) placed scope context) as (_ & _ & _ & _ & source_scope).
  cbn [cut] in source_scope. rewrite sources in source_scope.
  pose proof (Forall_inv source_scope) as scope_value.
  destruct (placed_initial_baseless_value es e w r shape entry tail sources) as (_ & record & _).
  pose proof (covariance_after_morphism_dummies es _ (initial_value_row_target_covariant es e entry shape)) as covariance.
  fold A in covariance.
  destruct (checked_predecessor_frame_data Σ Γ d es s checked any_tail data_tail ss suffixes)
    as (frame & identity & frames & framesW).
  pose proof (checked_initial_baseless_row_source_plug Σ Γ d es e w r s t h ones checked
    any premises placed shape sources ordinary cuts ss tt morphism frames) as actual.
  pose proof (checked_initial_baseless_row_source_plug Σ Γ d es e w r s s ones ones checked
    any premises placed shape sources ordinary cuts ss ss identity frames) as at_one.
  pose proof (checked_initial_baseless_row_generic_plug Σ Γ d es e w r s checked
    any premises placed shape sources ordinary cuts ss framesW frame) as generic.
  assert (generic_domain : inputs (view (wk_ty (total mor_size es) A)) = [wk (total mor_size es) (val_total w)]).
  {
    unfold wk_ty. rewrite Substitution.ren_ty_as_sub, OperationFramePlugs.map_field_inputs, base_type_substitution
      by (exact based || now apply of_maps_substitution).
    rewrite base. cbn [fst sub_args map]. now rewrite <- SourceSubstitution.wk_as_sub.
  }
  pose proof (family_value_component_from_typed_actions Σ Γ d es A w r
    s t h (nth (entry_size e - 1) σ (var 0)) (nth (entry_size e - 1) τ (var 0))
    checked any_tail data_tail based base_inputs record scope_value covariance declared ss tt x_typed y_typed frame morphism)
    as formed.
  cbv zeta in formed.
  change (sg_mor (Sg d es)) with (total mor_size es) in formed.
  specialize (formed ltac:(rewrite generic_domain; exact generic)
    ltac:(rewrite domains; exact at_one) ltac:(rewrite domains; exact actual)).
  unfold family_value_atom, A in formed. rewrite <- sources in formed.
  unfold s, t, ones in formed |- *.
  destruct e; cbn [value_entry] in shape; try contradiction;
    cbn [comp_ty one_comp cut]; rewrite !Nat.sub_0_r; exact formed.
Qed.

Local Lemma record_after_unit_head es e X r :
  entry_size e = 1 -> recorded es X r -> recorded (e :: es) (wk 1 X) r.
Proof.
  intro width. destruct r as [r|].
  - intros [bound [Y <-]]. split; [cbn [length]; lia|].
    exists Y. cbn [length]. replace (S (length es) - r) with (S (length es - r)) by lia.
    cbn [firstn total]. now rewrite width, wk_add.
  - intros [Y <-]. exists Y. cbn [total]. now rewrite width, wk_add.
Qed.

Theorem checked_full_baseless_row_second_component Σ Γ d es e w r σ τ h :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> mor_size e = 2 -> part_sources es e 0 = [of_value w r] ->
  (r <> None -> uses_object_source w) ->
  (forall k, r = Some k -> empty_or_detached_recorded_cut es k) ->
  checked_suffix_morphisms Σ d (cut e 1 es) ->
  derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (e :: es))) ->
  let D := cut e 1 es in let s := skipn (entry_size e - 1) σ in let t := skipn (entry_size e - 1) τ in
  let ones := one_mor d D s in
  derivable Σ (j_args Γ h (mor_ctx (Sg d D) s t ones)) ->
  derivable Σ (j_ty Γ (comp_ty d es e 1 σ τ h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 1 σ ones) (comp_ty d es e 1 σ σ ones ones)).
Proof.
  intros checked any premises placed shape full sources ordinary cuts suffixes σ_typed τ_typed D s t ones morphism.
  set (A := part_ty es e 1). set (u := wkv 1 w).
  assert (entry : entry_ok AnySignature [] [] None es e) by now inversion placed.
  assert (tail : all_entries AnySignature [] [] None es) by now inversion placed.
  assert (bound : mor_size e <= 2) by lia.
  assert (inside : 1 < mor_size e) by lia.
  pose proof (cut_signature d es e 1 bound inside any) as any_cut.
  pose proof (cut_signature_premises Σ Γ d es e 1 bound inside premises) as data_cut.
  fold D in any_cut, data_cut.
  destruct (StructuredSecondFormation.typed_second_declaration Σ Γ es e σ shape full σ_typed) as [ss typed_x].
  destruct (StructuredSecondFormation.typed_second_declaration Σ Γ es e τ shape full τ_typed) as [tt typed_y].
  fold D s A in ss, typed_x. fold D t A in tt, typed_y.
  assert (declared : derivable Σ (j_ty (sg_ctx D ++ Γ) A)).
  {
    pose proof (Forall_inv premises) as formed.
    change (derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ))) in formed.
    rewrite <- (firstn_skipn (entry_size e - 2) (sg_ctx (e :: es))), <- app_assoc,
      (StructuredSecondFormation.value_row_second_context es e shape full) in formed.
    apply TypedRenaming.context_head. exact (context_suffix Σ _ _ formed).
  }
  destruct (placed_initial_baseless_value es e w r shape entry tail sources) as (value & record & cov_source).
  destruct (star_term_weakened_projections es [] None w value 1) as (total_action & _ & source_action).
  fold u in total_action, source_action.
  destruct (full_value_second_base es e w r entry shape full sources) as (based & base & target).
  fold A in based, base, target. fold D in target.
  rewrite <- total_action in base.
  assert (typed_total : derivable Σ (j_tm (sg_ctx D ++ Γ) (val_total u) star)).
  {
    pose proof (displayed_map_objects_typed Σ (sg_ctx D ++ Γ) A based declared) as objects.
    rewrite base in objects. exact (Forall_inv (Forall_inv_tail objects)).
  }
  assert (second_sources : part_sources es e 1 = [of_value u r]).
  {
    unfold u. destruct e; cbn [value_entry mor_size] in shape, full; try contradiction; try discriminate;
      cbn [part_sources] in sources |- *; rewrite wk_value_zero in sources;
      injection sources as value_eq selected; now rewrite value_eq, selected.
  }
  assert (noncarrier : e <> carrier) by (intro impossible; subst e; contradiction).
  pose proof (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any premises) as [scope ctx].
  destruct (ordinary_component_sources_scoped (length Γ) AnySignature d es e 1 None
    noncarrier bound inside placed scope ctx) as (_ & _ & _ & _ & scoped).
  rewrite second_sources in scoped. fold D in scoped.
  pose proof (Forall_inv scoped) as u_scope.
  assert (plain_head : no_base_entry (first_part e))
    by (destruct e; cbn [value_entry] in shape; try contradiction; exact I).
  assert (detached : detached_prefix [first_part e])
    by (destruct e; cbn [value_entry] in shape; try contradiction; exact I).
  assert (head_width : entry_size (first_part e) = 1)
    by (destruct e; cbn [value_entry mor_size] in shape, full; try contradiction; try discriminate; reflexivity).
  assert (valueD : star_term D [] None u).
  {
    pose proof (star_term_after_detached_prefix [first_part e] es _ detached value) as shift.
    cbn [total app] in shift. rewrite head_width in shift. exact shift.
  }
  assert (sourceD : cov D [] None (val_source u)).
  {
    pose proof (covariance_after_detached_prefix [first_part e] es _ detached cov_source) as shift.
    cbn [total app] in shift. rewrite head_width in shift. now rewrite source_action.
  }
  assert (recordD : recorded D (val_total u) r).
  { rewrite total_action. now apply record_after_unit_head. }
  assert (cutD : forall k, r = Some k -> empty_or_detached_recorded_cut D k).
  {
    intros k selected. subst r. destruct record as [r_bound _].
    unfold D. cbn [cut].
    apply empty_or_detached_recorded_cut_cons; [exact r_bound|exact plain_head|now apply cuts].
  }
  assert (ordinaryD : r <> None -> uses_object_source u).
  { intro present. unfold u, wkv, wk_value. now apply FamilyValueSourceActions.value_object_renaming, ordinary. }
  destruct (checked_predecessor_frame_data Σ Γ d D s checked any_cut data_cut ss suffixes)
    as (frame & identity & frames & framesW).
  pose proof (checked_baseless_value_generic_plug Σ Γ d D A u r s checked any_cut data_cut valueD recordD
    sourceD typed_total ordinaryD cutD ss framesW frame) as generic.
  pose proof (checked_baseless_value_source_plug Σ Γ d D s t h ones u r checked any_cut data_cut
    valueD ordinaryD sourceD recordD cutD typed_total ss tt morphism frames) as actual.
  pose proof (checked_baseless_value_source_plug Σ Γ d D s s ones ones u r checked any_cut data_cut
    valueD ordinaryD sourceD recordD cutD typed_total ss ss identity frames) as at_one.
  assert (domains : forall a, inputs (view (sub_ty (at_ a) A)) = [sub (at_ a) (val_total u)]).
  {
    intro a. rewrite OperationFramePlugs.map_field_inputs, base_type_substitution
      by (exact based || now apply of_maps_substitution).
    cbn [fst]. now rewrite base.
  }
  assert (generic_domain : inputs (view (wk_ty (total mor_size D) A)) = [wk (total mor_size D) (val_total u)]).
  {
    unfold wk_ty. rewrite Substitution.ren_ty_as_sub, OperationFramePlugs.map_field_inputs, base_type_substitution
      by (exact based || now apply of_maps_substitution).
    cbn [fst]. rewrite base. cbn [sub_args map]. now rewrite <- wk_as_sub.
  }
  pose proof (family_value_component_from_typed_actions Σ Γ d D A u r
    s t h (nth ((entry_size e - 1) - 1) σ (var 0)) (nth ((entry_size e - 1) - 1) τ (var 0))
    checked any_cut data_cut based base recordD u_scope (covariance_after_morphism_dummies D _ target)
    declared ss tt typed_x typed_y frame morphism) as formed.
  cbv zeta in formed. change (sg_mor (Sg d D)) with (total mor_size D) in formed.
  specialize (formed ltac:(rewrite generic_domain; exact generic)
    ltac:(rewrite domains; exact at_one) ltac:(rewrite domains; exact actual)).
  unfold family_value_atom in formed. rewrite <- second_sources in formed.
  destruct e; try contradiction; discriminate full || exact formed.
Qed.
