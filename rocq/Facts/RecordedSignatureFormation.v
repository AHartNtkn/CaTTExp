(* The morphism telescope and its identity for ordinary operation signatures. *)
From Stdlib Require Import List Lia Arith.Wf_nat.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ConeSubstitution JudgmentPresentations LiftComponentSubstitution
  MorphismTelescopeFormation OperationFramePlugs OrdinaryFieldFormation OrdinaryMorphismFormation
  PartSourceArity PartSourceScope PlacesAmbientSyntax Presupposition
  ProductProjectionTyping RecordedOperationFormation RecordedSignatureActions
  RecordedSignatureSyntax RecordedSourceActions ResidualFormation RuleWidths SourceSubstitution
  SignatureProjectionTyping SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Definition formed_morphism_contexts Σ es :=
  forall Γ d σ τ,
    derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
    derivable Σ (j_args Γ σ (sg_ctx es)) ->
    derivable Σ (j_args Γ τ (sg_ctx es)) ->
    derivable Σ (j_ctx (mor_ctx (Sg d es) σ τ (one_mor d es σ) ++ Γ)).

Lemma operation_frame_formed_from_weakened_contexts Σ Γ d es σ :
  definitions_ok Σ -> operation_entries es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  formed_morphism_contexts Σ (entries (wk_sg (total entry_size es) (Sg d es))) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)).
Proof.
  intros checked fragment formed source context.
  destruct (operation_signature_scopes Σ Γ d es checked fragment formed) as (placed & scope & display).
  pose proof (arguments_length _ _ _ _ source) as width. rewrite sg_ctx_length in width.
  set (k := total entry_size es). set (P := Sg d es).
  set (W := wk_sg k P).
  change (formed_morphism_contexts Σ (entries W)) in context.
  assert (displayW : sg_ctx (entries W) = sub_ctx (shift_variables k) (sg_ctx es)).
  { now apply weakened_operation_signature_context. }
  assert (well_formed : derivable Σ (j_ctx (sg_ctx (entries W) ++ sg_ctx es ++ Γ))).
  { rewrite displayW. pose proof (weaken_relative_context Σ Γ (sg_ctx es) (sg_ctx es) checked formed formed) as image.
    now rewrite sg_ctx_length in image. }
  assert (sourceW : derivable Σ (j_args (sg_ctx es ++ Γ) (map (wk k) σ) (sg_ctx (entries W)))).
  { rewrite displayW. pose proof (weaken_relative_arguments Σ Γ (sg_ctx es) σ (sg_ctx es) checked formed source) as image.
    now rewrite sg_ctx_length in image. }
  assert (targetW : derivable Σ (j_args (sg_ctx es ++ Γ) (vs 0 k) (sg_ctx (entries W)))).
  { rewrite displayW. pose proof (variables_of_weakened_telescope Σ Γ (sg_ctx es) [] formed) as variables.
    change (derivable Σ (j_args (sg_ctx es ++ Γ) (vs 0 (length (sg_ctx es)))
      (sub_ctx (shift_variables (length (sg_ctx es))) (sg_ctx es)))) in variables.
    now rewrite sg_ctx_length in variables. }
  specialize (context _ d _ _ well_formed sourceW targetW).
  change (Sg d (entries W)) with W in context.
  unfold W, P in context. rewrite (weakened_morphism_identity (length Γ) d es k σ placed scope display width) in context.
  unfold morphism_frame. rewrite <- app_assoc.
  exact context.
Qed.


Definition typed_identity_morphisms Σ es :=
  forall Γ d σ,
    derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
    derivable Σ (j_args Γ σ (sg_ctx es)) ->
    derivable Σ (j_args Γ (one_mor d es σ) (mor_ctx (Sg d es) σ σ (one_mor d es σ))).

Definition operation_predecessors Σ (es : list entry) :=
  forall earlier, length earlier <= length es -> operation_entries earlier ->
  formed_morphism_contexts Σ earlier /\ typed_identity_morphisms Σ earlier.

Local Lemma operation_prefix_frames_from_contexts Σ es :
  definitions_ok Σ -> operation_predecessors Σ es -> prefix_frames_formed Σ es.
Proof.
  intros checked available earlier Γ d σ shorter fragment formed typed.
  apply operation_frame_formed_from_weakened_contexts; try assumption.
  assert (size : length (entries (wk_sg (total entry_size earlier) (Sg d earlier))) <= length es).
  { rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction, substitute_entries_length.
    exact shorter. }
  exact (Logic.proj1 (available _ size (operation_entries_weaken d (total entry_size earlier) earlier fragment))).
Qed.

Local Lemma operation_new_component Σ Γ d es e σ τ h x y :
  definitions_ok Σ -> operation_entries es -> operation_entry es e ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  operation_predecessors Σ es ->
  let ones := one_mor d es σ in
  derivable Σ (j_ty Γ (comp_ty d es e 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 0 (x :: σ) ones)
    (comp_ty d es e 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked fragment entry formed source target components available ones.
  destruct (operation_entry_dimensions es e entry) as [width _].
  assert (split_ctx : sg_ctx (e :: es) = part_ty es e 0 :: sg_ctx es).
  { cbn [sg_ctx]. now rewrite width. }
  pose proof (operation_entry_signature es e fragment entry) as full_fragment.
  pose proof formed as declared.
  pose proof source as full_source. pose proof target as full_target.
  rewrite split_ctx in formed, source, target.
  apply arguments_ext_iff in source as [source x_at].
  apply arguments_ext_iff in target as [target y_at].
  pose proof (context_suffix Σ [part_ty es e 0] _ formed) as prefix_ctx.
  destruct entry as [-> | (A & R & -> & based & codomain & sources)].
  - cbn [part_ty sub_ty tr_ty comp_ty one_comp nth] in x_at, y_at |- *.
    split; [|now apply object_identity_typed].
    apply maps_formation_iff. split; [exact (term_context Σ Γ x star x_at)|].
    split; [exact y_at|now constructor].
  - destruct (operation_signature_scopes Σ Γ d es checked fragment prefix_ctx) as (placed & scope & display).
    pose proof (morphism_frame_arguments Σ Γ d es σ τ h placed scope display source target components) as args.
    assert (contract : telescope_contracts Σ Γ (eMor (Sg d es) σ)
      (morphism_frame (Sg d es) σ) (morphism_point (Sg d es) σ)).
    { apply ordinary_morphism_contraction; [now apply operation_signature_placement| |exact source].
      now apply operation_signature_premises. }
    pose proof (operation_prefix_frames_from_contexts Σ es checked available) as frames.
    pose proof (frames es Γ d σ (Nat.le_refl _) fragment prefix_ctx source) as frame.
    pose proof (Logic.proj2 (available es (Nat.le_refl _) fragment) Γ d σ prefix_ctx source) as identity.
    pose proof (displayed_field_objects_typed Σ Γ es A R based declared) as objects.
    pose proof (Forall_inv objects) as declared_target.
    pose proof (Forall_inv_tail objects) as declared_inputs.
    pose proof (morphism_frame_weakened_object Σ Γ d es σ _ checked frame declared_target) as frame_target.
    pose proof (typed_operation_target_frame_covariant _ _ _ _ fragment codomain frame_target) as guard.
    assert (head : derivable Σ (j_ty (sg_ctx es ++ Γ) A)).
    { exact (TypedRenaming.context_head _ _ _ formed). }
    pose proof (substitute_relative_type Σ Γ (sg_ctx es) σ _ checked source head) as source_type.
    pose proof (Logic.proj2 (of_maps_substitution (at_ σ) A) based) as source_based.
    pose proof (Forall_inv_tail (displayed_map_objects_typed Σ Γ _ source_based source_type))
      as source_inputs.
    rewrite base_type_substitution in source_inputs by exact based.
    cbn [fst] in source_inputs.
    set (Xs := fst (base_type A)) in *.
    set (Z := snd (base_type A)) in *.
    pose proof (typed_recorded_operation_plugs Σ Γ d es σ τ h ones Xs R checked fragment sources
      declared_inputs source_inputs source target components frames) as plugs.
    pose proof (typed_recorded_operation_plugs Σ Γ d es σ σ ones ones Xs R checked fragment sources
      declared_inputs source_inputs source source identity frames) as identity_plugs.
    assert (source_shape : part_sources es (field A R) 0 = with_records Xs R).
    { cbn [part_sources]. unfold inputs. now rewrite map_type_base by exact based. }
    assert (input_shape : forall s,
      inputs (view (sub_ty (at_ s) A)) = map (sub (at_ s)) Xs).
    { intro s. unfold inputs.
      rewrite map_type_base by now apply of_maps_substitution.
      now rewrite base_type_substitution by exact based. }
    assert (widthσ : length σ = total entry_size es).
    { rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
    pose proof (Logic.proj2 (operation_generic_motive Σ Γ d es Xs R Z σ ones checked
      (operation_inputs_recorded es Xs R sources) guard declared_target widthσ source_inputs frame))
      as natural.
    assert (generic_plugs := operation_frame_generic_field_plugs Σ Γ d es σ A R
      checked fragment based sources source declared).
    specialize (generic_plugs ltac:(
      apply operation_prefix_frames_from_contexts; [exact checked|];
      intros earlier smaller valid; apply available; [|exact valid];
      rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction, substitute_entries_length in smaller;
      exact smaller) frame).
    destruct (operation_signature_scopes Σ Γ d (field A R :: es) checked full_fragment declared)
      as (placed_full & scope_full & display_full).
    destruct (ordinary_component_sources_scoped (length Γ) AnySignature d es (field A R) 0 None
      ltac:(discriminate) ltac:(cbn [mor_size]; lia) ltac:(cbn [mor_size]; lia)
      placed_full scope_full display_full) as (_ & _ & _ & _ & scoped_sources).
    eapply (ordinary_field_entry_component_formation Σ Γ d es A R σ τ h x y
      checked based scoped_sources contract declared frame full_source full_target args).
    + now rewrite source_shape.
    + exact generic_plugs.
    + now rewrite input_shape, source_shape.
    + now rewrite input_shape, source_shape.
Qed.

Local Lemma operation_generic_component Σ Γ d es e σ τ x y o :
  definitions_ok Σ -> operation_entries es -> operation_entry es e ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (e :: es))) ->
  let P := Sg d es in let k := sg_mor P in
  let W := wk_sg k P in
  let F := mor_ctx P σ τ (one_mor d es σ) in
  derivable Σ (j_ctx (F ++ Γ)) ->
  operation_predecessors Σ es ->
  derivable Σ (j_ty (F ++ Γ)
    (mor_ty d (entries (wk_sg k (Sg d (e :: es)))) k
      (map (wk k) (x :: σ)) (map (wk k) (y :: τ)) (vs 0 k)
      (map (wk k) (o :: one_mor d es σ)))).
Proof.
  intros checked fragment entry formed source target P k W F context available.
  destruct (operation_entry_dimensions es e entry) as [entry_width mor_width].
  pose proof (operation_entry_signature es e fragment entry) as full_fragment.
  assert (split_ctx : sg_ctx (e :: es) = part_ty es e 0 :: sg_ctx es).
  { cbn [sg_ctx]. now rewrite entry_width. }
  assert (prefix_ctx : derivable Σ (j_ctx (sg_ctx es ++ Γ))).
  { rewrite split_ctx in formed. exact (context_suffix Σ [_] _ formed). }
  destruct (operation_signature_scopes Σ Γ d es checked fragment prefix_ctx) as (placed & scope & display).
  assert (source_prefix : derivable Σ (j_args Γ σ (sg_ctx es))).
  { rewrite split_ctx in source. now apply arguments_ext_iff in source as [prefix _]. }
  assert (target_prefix : derivable Σ (j_args Γ τ (sg_ctx es))).
  { rewrite split_ctx in target. now apply arguments_ext_iff in target as [prefix _]. }
  pose proof (arguments_length _ _ _ _ source_prefix) as widthσ. rewrite sg_ctx_length in widthσ.
  pose proof (arguments_length _ _ _ _ target_prefix) as widthτ. rewrite sg_ctx_length in widthτ.
  assert (widthF : length F = k) by apply mor_ctx_length.
  set (U := wk_sg k (Sg d (e :: es))).
  set (e' := sub_entry (up_sub (total entry_size es) (shift_variables k)) e).
  assert (weak_shape : entries U = e' :: entries W).
  { unfold U, W, P. rewrite !ConeSubstitution.wk_sg_as_sub, !substitute_entries_direction.
    apply substitute_entries_cons. }
  assert (entryW : operation_entry (entries W) e').
  { unfold W, P. rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction.
    now apply operation_entry_substitution. }
  assert (fragW : operation_entries (entries W)) by now apply operation_entries_weaken.
  assert (displayU : sg_ctx (entries U) = sub_ctx (shift_variables k) (sg_ctx (e :: es))) by
    exact (weakened_operation_signature_context d k (e :: es) full_fragment).
  assert (formedU : derivable Σ (j_ctx (sg_ctx (entries U) ++ F ++ Γ))).
  { rewrite displayU.
    pose proof (weaken_relative_context Σ Γ F _ checked context formed) as image.
    now rewrite widthF in image. }
  assert (sourceU : derivable Σ (j_args (F ++ Γ) (map (wk k) (x :: σ)) (sg_ctx (entries U)))).
  { rewrite displayU.
    pose proof (weaken_relative_arguments Σ Γ F _ _ checked context source) as image.
    now rewrite widthF in image. }
  assert (targetU : derivable Σ (j_args (F ++ Γ) (map (wk k) (y :: τ)) (sg_ctx (entries U)))).
  { rewrite displayU.
    pose proof (weaken_relative_arguments Σ Γ F _ _ checked context target) as image.
    now rewrite widthF in image. }
  assert (hW : derivable Σ (j_args (F ++ Γ) (vs 0 k)
    (mor_ctx W (map (wk k) σ) (map (wk k) τ) (one_mor d (entries W) (map (wk k) σ))))).
  { pose proof (variables_of_weakened_telescope Σ Γ F [] context) as image.
    change (derivable Σ (j_args (F ++ Γ) (vs 0 (length F))
      (sub_ctx (shift_variables (length F)) F))) in image.
    rewrite widthF in image. unfold F, W, P in *.
    now rewrite (weakened_morphism_context (length Γ) d es k σ τ placed scope display widthσ widthτ) in image. }
  assert (availableW : operation_predecessors Σ (entries W)).
  { intros earlier shorter structure.
    unfold W, P in shorter. rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction,
      substitute_entries_length in shorter. now apply available. }
  rewrite weak_shape in formedU, sourceU, targetU |- *.
  change (derivable Σ (j_args (F ++ Γ) (vs 0 k)
    (mor_ctx (Sg d (entries W)) (map (wk k) σ) (map (wk k) τ) (one_mor d (entries W) (map (wk k) σ))))) in hW.
  assert (kW : total mor_size (entries W) = k).
  { exact (RuleWidths.wk_signature_mor_length k P). }
  assert (new_width : mor_size e' = 1) by (unfold e'; now rewrite sub_entry_mor_size).
  cbn [map]. rewrite <- kW at 1.
  rewrite mor_type_at_new_entry by exact new_width.
  assert (ones_image := weakened_morphism_identity (length Γ) d es k σ placed scope display widthσ).
  change (one_mor d (entries W) (map (wk k) σ) = map (wk k) (one_mor d es σ)) in ones_image.
  rewrite <- ones_image.
  exact (Logic.proj1 (operation_new_component Σ (F ++ Γ) d (entries W) e'
    (map (wk k) σ) (map (wk k) τ) (vs 0 k) (wk k x) (wk k y)
    checked fragW entryW formedU sourceU targetU hW availableW)).
Qed.

Theorem operation_morphism_context_and_identity Σ :
  definitions_ok Σ ->
  forall es, operation_entries es ->
  formed_morphism_contexts Σ es /\ typed_identity_morphisms Σ es.
Proof.
  intros checked.
  assert (main : forall n es, length es = n -> operation_entries es ->
    formed_morphism_contexts Σ es /\ typed_identity_morphisms Σ es).
  { induction n using lt_wf_ind. intros [|e es] width fragment.
    - split.
      + intros Γ d σ τ formed _ _. exact formed.
      + intros Γ d σ formed _. now apply arguments_empty_iff.
    - destruct (operation_entry_split es e fragment) as [tail entry].
      destruct (operation_entry_dimensions es e entry) as [entries_one morphisms_one].
      assert (cut_ctx : sg_ctx (e :: es) = part_ty es e 0 :: sg_ctx es).
      { cbn [sg_ctx]. now rewrite entries_one. }
      assert (available : operation_predecessors Σ es).
      { intros earlier smaller valid. apply (H (length earlier)); [cbn [length] in width; lia|reflexivity|exact valid]. }
      destruct (available es (Nat.le_refl _) tail) as [prefix_context prefix_identity].
      split.
      + intros Γ d σ τ formed source target.
        destruct σ as [|x σ].
        { pose proof (arguments_length _ _ _ _ source) as invalid. now rewrite cut_ctx in invalid. }
        destruct τ as [|y τ].
        { pose proof (arguments_length _ _ _ _ target) as invalid. now rewrite cut_ctx in invalid. }
        assert (formed_prefix : derivable Σ (j_ctx (sg_ctx es ++ Γ))).
        { rewrite cut_ctx in formed. exact (context_suffix Σ [_] _ formed). }
        assert (source_tail : derivable Σ (j_args Γ σ (sg_ctx es))).
        { rewrite cut_ctx in source. now apply arguments_ext_iff in source as [source _]. }
        assert (target_tail : derivable Σ (j_args Γ τ (sg_ctx es))).
        { rewrite cut_ctx in target. now apply arguments_ext_iff in target as [target _]. }
        set (o := one_comp d es e 0 (x :: σ) (one_mor d es σ)).
        pose proof (prefix_context Γ d σ τ formed_prefix source_tail target_tail) as context.
        pose proof (operation_generic_component Σ Γ d es e σ τ x y o checked tail entry formed source target
          context available) as head.
        rewrite identity_at_new_entry by assumption.
        fold o. rewrite morphism_context_new_entry by assumption.
        eapply derive; [apply r_ext|]. now constructor.
      + intros Γ d σ formed source.
        destruct σ as [|x σ].
        { pose proof (arguments_length _ _ _ _ source) as invalid. now rewrite cut_ctx in invalid. }
        assert (formed_prefix : derivable Σ (j_ctx (sg_ctx es ++ Γ))).
        { rewrite cut_ctx in formed. exact (context_suffix Σ [_] _ formed). }
        assert (source_tail : derivable Σ (j_args Γ σ (sg_ctx es))).
        { rewrite cut_ctx in source. now apply arguments_ext_iff in source as [source _]. }
        pose proof (prefix_identity Γ d σ formed_prefix source_tail) as identity.
        destruct (operation_new_component Σ Γ d es e σ σ (one_mor d es σ) x x checked tail entry
          formed source source identity available) as [_ component].
        destruct (operation_signature_scopes Σ Γ d _ checked fragment formed) as (placed & scope & display).
        pose proof (arguments_length _ _ _ _ source) as widthσ. rewrite sg_ctx_length in widthσ.
        rewrite !identity_at_new_entry by assumption. rewrite morphism_context_new_entry by assumption.
        apply arguments_ext_iff. split; [exact identity|].
        rewrite <- (identity_at_new_entry d es e σ x entries_one morphisms_one).
        rewrite (instantiate_indexed_morphism_type (length Γ) d (e :: es)) by
          (try eassumption; try apply one_mor_length;
           change (total mor_size es < mor_size e + total mor_size es); lia).
        rewrite identity_at_new_entry by assumption.
        now rewrite mor_type_at_new_entry by assumption. }
  intros es fragment. now apply (main (length es)).
Qed.

Theorem operation_morphism_contraction_formation Σ Γ d es σ :
  definitions_ok Σ -> operation_entries es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let P := Sg d es in
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) /\
  derivable Σ (j_ctx (morphism_frame P σ ++ Γ)) /\
  derivable Σ (j_args Γ (morphism_point P σ) (morphism_frame P σ)).
Proof.
  intros checked fragment formed source P.
  split.
  - apply ordinary_morphism_contraction; [now apply operation_signature_placement| |exact source].
    now apply operation_signature_premises.
  - split.
    + apply operation_frame_formed_from_weakened_contexts; try assumption.
      exact (Logic.proj1 (operation_morphism_context_and_identity Σ checked _
        (operation_entries_weaken d (total entry_size es) es fragment))).
    + destruct (operation_signature_scopes Σ Γ d es checked fragment formed) as (placed & scope & display).
      unfold morphism_point. apply morphism_frame_arguments; try assumption.
      now apply (Logic.proj2 (operation_morphism_context_and_identity Σ checked es fragment)).
Qed.

Lemma operation_mor_contraction_inputs Σ Γ d es σ T δ :
  telescope_contracts Σ Γ (eMor (Sg d es) σ) T δ ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) /\ derivable Σ (j_args Γ σ (sg_ctx es)) /\
  T = morphism_frame (Sg d es) σ /\ δ = morphism_point (Sg d es) σ.
Proof.
  intros contract.
  apply JudgmentPresentations.telescope_contracts_iff in contract as (K & row & -> & -> & premises).
  assert (premise_shape : exists ps, subst_ok Γ σ (sg_ctx es) = Some ps /\
    K = Contraction (j_side (s_any (Sg d es)) :: sg_ok Γ (Sg d es) ++ ps)
      (morphism_frame (Sg d es) σ) (morphism_point (Sg d es) σ)
      (fun C => j_natural (morphism_frame (Sg d es) σ ++ Γ) (Sg d es) C no_families)).
  { cbn [contracts_to entries] in row.
    destruct (subst_ok Γ σ (sg_ctx es)) as [ps|] eqn:computed; [|discriminate].
    exists ps. split; [reflexivity|]. now injection row as <-. }
  destruct premise_shape as (ps & flat & ->).
  change (Forall (derivable Σ) (j_side (s_any (Sg d es)) :: sg_ok Γ (Sg d es) ++ ps)) in premises.
  apply Forall_cons_iff in premises as [_ rest]. apply Forall_app in rest as [display checked_args].
  assert (typed : derivable Σ (j_args Γ σ (sg_ctx es))) by (apply arguments_premises_iff; now exists ps).
  split; [exact (Forall_inv display)|]. split; [exact typed|now split].
Qed.

Theorem operation_mor_rule_formation Σ Γ d es σ T δ :
  definitions_ok Σ -> operation_entries es ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked fragment contract.
  destruct (operation_mor_contraction_inputs _ _ _ _ _ _ _ contract) as (display & source & -> & ->).
  exact (Logic.proj2 (operation_morphism_contraction_formation Σ Γ d es σ checked fragment display source)).
Qed.
