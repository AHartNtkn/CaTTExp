(* Covariance of a recorded nonstructural value follows from its actual family. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedOrdinaryFormation CheckedSignaturePrefixes FamilyValueSourceActions LastCommaCovariance MorphismSourceWeakening OrdinaryMorphismFormation PlacesAmbientSyntax
  RecordedOperationFormation
  RelativePlacementTransport RecordedAmbientMotive RecordedSignatureSyntax BasedSourceActions
  SimultaneousWhiskArguments SignatureScope SourceSubstitution StructuredRowTargets StructuredSecondTargets
  StructuredValueInputs Substitution.
Import ListNotations.

Lemma baseless_family_boundary_covariance es N F :
  family_ok es [] None N F -> cov es [] None N /\ cov es [] None (fam_total F).
Proof.
  intro family. inversion family; subst.
  - rewrite app_nil_r in *.
    split; apply cov_fixed, fixed_over; rewrite app_nil_r; try assumption.
    match goal with
    | data : Forall (over_ctx _) ?G, width : length ?G = fib_size |- _ =>
      unfold fam_total, part_of;
      apply Forall_forall with (x := nth (7 - 0) G (var 0)) in data;
        [exact data|apply nth_In; unfold fib_size in width; lia]
    end.
  - rewrite app_nil_r in *.
    match goal with
    | found : el_of es ?i = Some F |- _ =>
      destruct (el_lookup_total_is_place _ _ _ found) as (j & -> & total);
      split; apply cov_carrier; [exact (StructuredSecondTargets.el_lookup_carrier_is_place _ _ _ found)|exact total]
    end.
  - contradiction.
Qed.

Lemma baseless_value_total_covariant es w :
  star_term es [] None w -> uses_object_source w -> cov es [] None (val_source w) ->
  cov es [] None (val_total w).
Proof.
  intros placed ordinary source. inversion placed; subst.
  - match goal with premise : family_ok _ _ _ ?N ?F |- _ =>
      destruct (baseless_family_boundary_covariance _ N F premise) as [base total] end.
    cbn [val_source] in source. cbn [val_total].
    apply covariance_of_pull.
    + exact (covariance_after_detached_prefix [carrier] es _ I total).
    + exact (covariance_after_detached_prefix [LastCommaCovariance.canonical_first (fam_total F); carrier] es _ I source).
    + exact (covariance_after_detached_prefix [LastCommaCovariance.canonical_second So;
        LastCommaCovariance.canonical_first (fam_total F); carrier] es _ I base).
  - match goal with premise : family_ok _ _ _ _ _ |- _ =>
      exact (Logic.proj2 (baseless_family_boundary_covariance _ _ _ premise)) end.
  - contradiction.
Qed.

Lemma checked_baseless_value_source_plug Σ Γ d es σ τ h ones w r :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  star_term es [] None w -> (r <> None -> uses_object_source w) ->
  cov es [] None (val_source w) -> recorded es (val_total w) r ->
  (forall k, r = Some k -> empty_or_detached_recorded_cut es k) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  checked_suffix_frames Σ Γ d es ->
  typed_input_plugs Σ Γ [sub (at_ τ) (val_total w)]
    [source_map self_pull d es σ τ h ones (of_value w r)].
Proof.
  intros checked placement premises value ordinary covariance record detached typed source target morphism frames.
  destruct r as [r|].
  - eapply checked_value_object_source_plug; try eassumption.
    apply operation_source_at_empty_or_detached_cut; try assumption.
    apply baseless_value_total_covariant; [exact value|now apply ordinary|exact covariance].
  - apply typed_plugs_skip. constructor.
Qed.

Local Lemma weakened_declared_source_covariance pad es A R n S X :
  all_entries AnySignature [] [] None (field A R :: es) ->
  detached_prefix pad -> total entry_size pad = n ->
  wk_ty n A = maps [S] (var X) ->
  cov (pad ++ es) [] None S.
Proof.
  intros placed detached width declaration.
  assert (field_ok : entry_ok AnySignature [] [] None es (field A R)) by now inversion placed.
  assert (based : of_maps A) by now inversion field_ok.
  assert (endpoints : between AnySignature [] [] None es (fst (base_type A)) (snd (base_type A))) by now inversion field_ok.
  assert (inputs : Forall (cov es [] None) (fst (base_type A))).
  { inversion endpoints; subst; try discriminate. now rewrite app_nil_r in *. }
  pose proof (f_equal (fun T => fst (base_type T)) declaration) as base.
  unfold wk_ty in base. rewrite ren_ty_as_sub, base_type_substitution in base by exact based.
  cbn [fst base_type] in base.
  assert (alignment : map (wk n) (fst (base_type A)) = [S]).
  { unfold sub_args in base. rewrite <- base. apply map_ext. intro t. apply wk_as_sub. }
  assert (lifted : Forall (cov (pad ++ es) [] None) (map (wk n) (fst (base_type A)))).
  {
    apply Forall_map. eapply Forall_impl; [|exact inputs].
    intros T covariance. rewrite <- width. now apply covariance_after_detached_prefix.
  }
  rewrite alignment in lifted. exact (Forall_inv lifted).
Qed.

Lemma ordinary_declared_source_covariance es S X :
  all_entries AnySignature [] [] None es ->
  fst (fst (declared es)) = maps [S] (var X) ->
  cov es [] None S.
Proof.
  intros entries_ok declaration.
  destruct es as [|e es]; [discriminate|].
  destruct e as [|B|v s|A R|t|w r|t u bs r|k F G r bs|w r|t r|F G r bs];
    cbn [declared fst] in declaration; try discriminate.
  - exact (weakened_declared_source_covariance [field A R] es A R 1 S X entries_ok I eq_refl declaration).
  - destruct es as [|older es]; [discriminate|]. destruct older; cbn [declared fst] in declaration; try discriminate.
    assert (tail : all_entries AnySignature [] [] None (field A r :: es)) by now inversion entries_ok.
    exact (weakened_declared_source_covariance [over t; field A r] es A r 2 S X tail I eq_refl declaration).
Qed.

Local Lemma placed_baseless_star_start es F G :
  star_term es [] None F -> star_term es [] None G ->
  val_source F = val_source G -> cov es [] None (val_source F) ->
  star_term es [] None (fst (star_ends F G)) /\ cov es [] None (val_source (fst (star_ends F G))).
Proof.
  intros left right same source.
  unfold star_ends. destruct (star_sign F G); cbn [fst]; [now split|].
  split; [exact right|now rewrite <- same].
Qed.

Lemma placed_initial_baseless_value es e w r :
  value_entry e -> entry_ok AnySignature [] [] None es e ->
  all_entries AnySignature [] [] None es ->
  part_sources es e 0 = [of_value w r] ->
  star_term es [] None w /\ recorded es (val_total w) r /\ cov es [] None (val_source w).
Proof.
  intros shape placed entries_ok sources.
  inversion placed; subst; cbn [value_entry part_sources] in *; try contradiction;
    rewrite SignatureScope.wk_value_zero in sources; rewrite app_nil_r in *.
  - injection sources as value selected. subst.
    split; [assumption|]. split; [assumption|].
    eapply ordinary_declared_source_covariance; [exact entries_ok|].
    destruct (declared es) as [[A R] o]. cbn [fst] in *.
    match goal with guard : A = _ /\ _ |- _ => exact (Logic.proj1 guard) end.
  - injection sources as value selected.
    assert (source : cov es [] None (val_source F)) by (apply H6; discriminate).
    destruct (placed_baseless_star_start es F G H1 H2 H3 source) as [start guard].
    rewrite value in start, guard. split; [exact start|].
    split; [rewrite <- value, <- selected; assumption|exact guard].
  - injection sources as value selected. subst.
    split; [assumption|]. split; [assumption|].
    eapply ordinary_declared_source_covariance; [exact entries_ok|].
    destruct (declared es) as [[A R] o]. cbn [fst] in *.
    match goal with guard : A = _ /\ _ |- _ => exact (Logic.proj1 guard) end.
  - injection sources as value selected.
    destruct (placed_baseless_star_start es F G H0 H1 H2 H4) as [start guard].
    rewrite value in start, guard. split; [exact start|].
    split; [rewrite <- value, <- selected; assumption|exact guard].
Qed.

Theorem checked_initial_baseless_row_source_plug Σ Γ d es e w r σ τ h ones :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> part_sources es e 0 = [of_value w r] ->
  (r <> None -> uses_object_source w) ->
  (forall k, r = Some k -> empty_or_detached_recorded_cut es k) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  checked_suffix_frames Σ Γ d es ->
  typed_input_plugs Σ Γ [sub (at_ τ) (val_total w)]
    [source_map self_pull d es σ τ h ones (of_value w r)].
Proof.
  intros checked placement premises entries_ok shape exact_source ordinary detached source target morphism frames.
  assert (entry : entry_ok AnySignature [] [] None es e) by now inversion entries_ok.
  assert (tail : all_entries AnySignature [] [] None es) by now inversion entries_ok.
  destruct (placed_initial_baseless_value es e w r shape entry tail exact_source) as (value & record & covariance).
  exact (checked_baseless_value_source_plug Σ Γ d es σ τ h ones w r checked
    (any_signature_tail _ _ _ placement) (checked_signature_premises_tail _ _ _ _ _ premises)
    value ordinary covariance record detached
    (checked_initial_value_total Σ Γ d es e w r premises shape exact_source)
    source target morphism frames).
Qed.

Theorem checked_baseless_value_generic_plug Σ Γ d es A w r σ :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  star_term es [] None w -> recorded es (val_total w) r -> cov es [] None (val_source w) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star) ->
  (r <> None -> uses_object_source w) ->
  (forall k, r = Some k -> empty_or_detached_recorded_cut es k) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let P := Sg d es in let Δ := morphism_frame P σ ++ Γ in
  let n := sg_size P in let m := sg_mor P in let k := n + m in let W := entries (wk_sg k P) in
  checked_suffix_frames Σ Δ d W -> derivable Σ (j_ctx Δ) ->
  typed_input_plugs Σ Δ [wk m (val_total w)]
    (map (source_map self_pull d W (map (wk k) σ) (vs m n) (vs 0 m) (map (wk k) (one_mor d es σ)))
      (sources (wk_atom n k (family_value_atom A w r)))).
Proof.
  intros checked placement premises value record covariance typed ordinary detached source P Δ n m k W frames formed.
  destruct r as [r|]; [|cbn [map wk_atom family_value_atom sources]; apply typed_plugs_skip; constructor].
  assert (direct : uses_object_source w) by now apply ordinary.
  assert (recorded_source : operation_source es (val_total w) (Some r)).
  {
    apply operation_source_at_empty_or_detached_cut; [|exact record|exact detached].
    exact (baseless_value_total_covariant es w value direct covariance).
  }
  assert (records : Forall2 (operation_source es) [val_total w] [Some r]) by now constructor.
  assert (declared : Forall (fun Z => derivable Σ (j_tm (sg_ctx es ++ Γ) Z star)) [val_total w]).
  { constructor; [exact typed|constructor]. }
  pose proof (checked_frame_generic_plugs Σ Γ d es σ [val_total w] [Some r] checked
    placement premises
    records source declared frames formed) as plugs.
  cbn beta iota zeta in plugs. fold P Δ n m k W in plugs.
  cbn [map with_records combine fst snd] in plugs.
  rewrite RecordedOperationFormation.operation_generic_target in plugs.
  cbn [map wk_atom family_value_atom sources].
  rewrite value_object_source_map by now apply FamilyValueSourceActions.value_object_renaming.
  rewrite value_total_renaming by exact (star_term_fibration_widths es [] None w value).
  exact plugs.
Qed.

Theorem checked_initial_baseless_row_generic_plug Σ Γ d es e w r σ :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> part_sources es e 0 = [of_value w r] ->
  (r <> None -> uses_object_source w) ->
  (forall k, r = Some k -> empty_or_detached_recorded_cut es k) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let P := Sg d es in let Δ := morphism_frame P σ ++ Γ in
  let n := sg_size P in let m := sg_mor P in let k := n + m in let W := entries (wk_sg k P) in
  checked_suffix_frames Σ Δ d W -> derivable Σ (j_ctx Δ) ->
  typed_input_plugs Σ Δ [wk m (val_total w)]
    (map (source_map self_pull d W (map (wk k) σ) (vs m n) (vs 0 m) (map (wk k) (one_mor d es σ)))
      (sources (wk_atom n k (family_value_atom (part_ty es e 0) w r)))).
Proof.
  intros checked placement premises entries_ok shape exact_source ordinary detached source P Δ n m k W frames formed.
  assert (entry : entry_ok AnySignature [] [] None es e) by now inversion entries_ok.
  assert (tail : all_entries AnySignature [] [] None es) by now inversion entries_ok.
  destruct (placed_initial_baseless_value es e w r shape entry tail exact_source) as (value & record & covariance).
  exact (checked_baseless_value_generic_plug Σ Γ d es (part_ty es e 0) w r σ checked
    (any_signature_tail _ _ _ placement) (checked_signature_premises_tail _ _ _ _ _ premises)
    value record covariance (checked_initial_value_total Σ Γ d es e w r premises shape exact_source)
    ordinary detached source frames formed).
Qed.
