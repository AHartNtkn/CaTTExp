(* Formation of the first ordinary component of a structured value row. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedSourceActions CheckedSignaturePrefixes FamilyValueComponents FamilyValueSourceActions
  MorphismPrefixFormation OrdinaryMorphismFormation PartSourceArity PartSourceScope PlacesAmbientSyntax
  RecordedSignatureSyntax RecordedSourceActions RelativePlaceLookup RelativePlacementTransport RuleWidths SimultaneousWhiskArguments
  StructuredRecordedAction StructuredRowFramePlugs StructuredRowTargets StructuredValueInputs SubstitutionJudgment.
Import ListNotations.

Local Lemma typed_initial_declaration Σ Γ es e σ :
  0 < entry_size e -> derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (skipn (entry_size e) σ) (sg_ctx es)) /\
  derivable Σ (j_tm Γ (nth (entry_size e - 1) σ (var 0))
    (sub_ty (at_ (skipn (entry_size e) σ)) (part_ty es e 0))).
Proof.
  intros positive typed.
  assert (suffix : skipn (entry_size e - 1) (sg_ctx (e :: es)) = part_ty es e 0 :: sg_ctx es).
  {
    destruct (entry_size e) as [|n] eqn:width; [lia|].
    replace (S n - 1) with n by lia.
    cbn [sg_ctx]. rewrite width. cbn [seq].
    change (rev (0 :: seq 1 n)) with (rev (seq 1 n) ++ [0]).
    rewrite map_app, <- app_assoc, skipn_app, length_map, length_rev, length_seq, Nat.sub_diag.
    now rewrite skipn_all2 by now rewrite length_map, length_rev, length_seq.
  }
  pose proof (arguments_length _ _ _ _ typed) as width.
  rewrite sg_ctx_length in width. cbn [total] in width.
  assert (split_at : forall (s : list tm) n, n < length s ->
    skipn n s = nth n s (var 0) :: skipn (S n) s).
  {
    intros s n. revert s.
    induction n as [|n IH]; intros [|t s] inside; cbn [length] in inside; try lia.
    - reflexivity.
    - cbn [skipn nth]. apply IH. lia.
  }
  pose proof (arguments_skipn Σ Γ (entry_size e - 1) σ (sg_ctx (e :: es)) typed) as tail.
  rewrite suffix, split_at in tail by lia.
  replace (S (entry_size e - 1)) with (entry_size e) in tail by lia.
  apply arguments_ext_iff in tail. exact tail.
Qed.

Local Lemma initial_structured_component_from_generic_plug Σ Γ d es e Z P r σ τ h :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  Forall no_base_entry (source_later es r) ->
  derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (e :: es))) ->
  let A := part_ty es e 0 in
  let s := skipn (entry_size e) σ in let t := skipn (entry_size e) τ in
  let U := Sg d es in let ones := one_mor d es s in
  let Δ := morphism_frame U s ++ Γ in let m := sg_mor U in let n := sg_size U in
  let V := wk_sg (n + m) U in
  let earlier := source_earlier es r in let a := total entry_size (source_later es r) in
  let s0 := skipn a s in let Q := Sg d earlier in let F := morphism_frame Q s0 in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_args Γ h (mor_ctx U s t ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx U s s ones)) ->
  derivable Σ (j_ctx (F ++ Γ)) ->
  checked_suffix_frames Σ (F ++ Γ) d (entries (wk_sg (sg_size Q + sg_mor Q) Q)) ->
  derivable Σ (j_args Γ (one_mor d earlier s0) (mor_ctx Q s0 s0 (one_mor d earlier s0))) ->
  typed_input_plugs Σ Δ (inputs (view (wk_ty m A)))
    (map (source_map self_pull d (entries V) (map (wk (n+m)) s) (vs m n) (vs 0 m)
      (map (wk (n+m)) ones))
      (sources (wk_atom n (n+m) (family_value_atom A (structure Z P) (Some r))))) ->
  derivable Σ (j_ty Γ (comp_ty d es e 0 σ τ h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 0 σ ones) (comp_ty d es e 0 σ σ ones ones)).
Proof.
  intros checked any premises placed rows source_exact cut_allowed σ_typed τ_typed
    A s t U ones Δ m n V earlier a s0 Q F frame morphism identity cut_frame cut_frames cut_identity generic.
  assert (positive : 0 < entry_size e).
  { clear -rows.
    destruct e as [|B|v s|A R|u|w q|t u bs q|k F G q bs|w q|t q|F G q bs];
      cbn [value_entry entry_size] in *; try contradiction; try lia.
    destruct k, bs; cbn; lia. }
  assert (has_mor : 0 < mor_size e) by (clear -rows; destruct e; cbn [value_entry mor_size] in *; try contradiction; lia).
  assert (bound_mor : mor_size e <= 2) by (clear -rows; destruct e; cbn [value_entry mor_size] in *; try contradiction; lia).
  assert (noncarrier : e <> carrier) by (intros ->; contradiction).
  pose proof (StructuredValueInputs.initial_component_context Σ Γ es e positive (Forall_inv premises)) as declared.
  fold A in declared.
  destruct (typed_initial_declaration Σ Γ es e σ positive σ_typed) as [ss x_typed].
  destruct (typed_initial_declaration Σ Γ es e τ positive τ_typed) as [tt y_typed].
  fold s A in ss, x_typed. fold t A in tt, y_typed.
  destruct (StructuredValueInputs.value_entry_initial_base es e Z P r rows source_exact) as (Y & base).
  fold A in base.
  assert (based : of_maps A).
  { clear -base. induction A; cbn [view base_of of_maps] in *; try discriminate; auto. }
  rewrite map_type_base in base by exact based. injection base as base.
  assert (base_inputs : fst (base_type A) = [val_total (structure Z P)]) by now rewrite base.
  assert (domains : forall u, inputs (view (sub_ty (at_ u) A)) = [sub (at_ u) (gen P 0)]).
  {
    intro u. rewrite OperationFramePlugs.map_field_inputs, base_type_substitution
      by (exact based || now apply of_maps_substitution).
    now rewrite base.
  }
  pose proof (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any premises) as [scope context].
  destruct (ordinary_component_sources_scoped (length Γ) AnySignature d es e 0 None
    noncarrier bound_mor has_mor placed scope context) as (_ & _ & _ & _ & source_scope).
  cbn [cut] in source_scope. rewrite source_exact in source_scope.
  pose proof (Forall_inv source_scope) as scope_value.
  destruct (checked_initial_structured_value Σ Γ d es e Z P r any premises rows source_exact)
    as (record & _ & total).
  assert (row : entry_ok AnySignature [] [] None es e) by now inversion placed.
  pose proof (covariance_after_morphism_dummies es _ (initial_value_row_target_covariant es e row rows)) as covariance.
  destruct (checked_initial_structured_action_at_record Σ Γ d es e Z P r s t h checked any premises
    placed rows source_exact cut_allowed ss tt morphism cut_frame cut_frames cut_identity) as (f & action & f_typed).
  destruct (checked_initial_structured_action_at_record Σ Γ d es e Z P r s s ones checked any premises
    placed rows source_exact cut_allowed ss ss identity cut_frame cut_frames cut_identity) as (g & act_one & g_typed).
  fold U ones in action, act_one.
  pose proof (substitute_relative_term Σ Γ (sg_ctx es) s (gen P 0) star checked ss total) as total_s.
  assert (actual_action : typed_input_plugs Σ Γ (inputs (view (sub_ty (at_ t) A)))
    [source_map self_pull d es s t h ones (of_value (structure Z P) (Some r))]).
  { rewrite domains, action. constructor; [now constructor|exact f_typed|constructor]. }
  assert (one_action : typed_input_plugs Σ Γ (inputs (view (sub_ty (at_ s) A)))
    [source_map self_pull d es s s ones ones (of_value (structure Z P) (Some r))]).
  { rewrite domains, act_one. constructor; [now constructor|exact g_typed|constructor]. }
  pose proof (family_value_component_from_typed_actions Σ Γ d es A (structure Z P) (Some r)
    s t h (nth (entry_size e - 1) σ (var 0)) (nth (entry_size e - 1) τ (var 0))
    checked (any_signature_tail _ _ _ any) (checked_signature_premises_tail _ _ _ _ _ premises)
    based base_inputs record scope_value covariance declared ss tt x_typed y_typed
    frame morphism generic one_action actual_action) as formed.
  assert (component : forall u v p q, comp_ty d es e 0 u v p q =
    comp_at self_pull d es (family_value_atom A (structure Z P) (Some r))
      (skipn (entry_size e) u) (skipn (entry_size e) v) p q
      (nth (entry_size e - 1) u (var 0)) (nth (entry_size e - 1) v (var 0))).
  {
    intros u v p q. unfold family_value_atom, A. rewrite <- source_exact.
    destruct e; try contradiction; cbn [comp_ty cut]; now rewrite Nat.sub_0_r.
  }
  assert (point : forall u q, one_comp d es e 0 u q =
    one_at self_pull d es (family_value_atom A (structure Z P) (Some r))
      (skipn (entry_size e) u) q (nth (entry_size e - 1) u (var 0))).
  {
    intros u q. unfold family_value_atom, A. rewrite <- source_exact.
    destruct e; try contradiction; cbn [one_comp cut]; now rewrite Nat.sub_0_r.
  }
  rewrite !component, point. exact formed.
Qed.

(* The prefix induction supplies these judgments at the selected record. *)
Definition structured_cut_formation Σ Γ d es r s : Prop :=
  let earlier := source_earlier es r in
  let a := total entry_size (source_later es r) in
  let s0 := skipn a s in let Q := Sg d earlier in
  let F := morphism_frame Q s0 in let ones := one_mor d earlier s0 in
  derivable Σ (j_ctx (F ++ Γ)) /\
  checked_suffix_frames Σ (F ++ Γ) d (entries (wk_sg (sg_size Q + sg_mor Q) Q)) /\
  derivable Σ (j_args Γ ones (mor_ctx Q s0 s0 ones)).

Theorem checked_initial_structured_component Σ Γ d es e Z P r σ τ h :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  Forall no_base_entry (source_later es r) ->
  derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (e :: es))) ->
  let s := skipn (entry_size e) σ in let t := skipn (entry_size e) τ in
  let U := Sg d es in let ones := one_mor d es s in
  let Δ := morphism_frame U s ++ Γ in let k := sg_size U + sg_mor U in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_args Γ h (mor_ctx U s t ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx U s s ones)) ->
  structured_cut_formation Σ Γ d es r s ->
  structured_cut_formation Σ Δ d (entries (wk_sg k U)) r (map (wk k) s) ->
  derivable Σ (j_ty Γ (comp_ty d es e 0 σ τ h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 0 σ ones) (comp_ty d es e 0 σ σ ones ones)).
Proof.
  intros checked any premises placed shape source_exact cut_allowed σ_typed τ_typed
    s t U ones Δ k frame morphism identity actual generic.
  destruct actual as [cut_frame [cut_frames cut_identity]].
  destruct generic as [weak_frame [weak_frames weak_identity]].
  assert (s_typed : derivable Σ (j_args Γ s (sg_ctx es))).
  {
    pose proof (arguments_skipn Σ Γ (entry_size e) σ (sg_ctx (e :: es)) σ_typed) as tail.
    change (derivable Σ (j_args Γ s (skipn (entry_size e) (sg_ctx (e :: es))))) in tail.
    pose proof (signature_context_suffix [e] es) as suffix.
    cbn [total app] in suffix. rewrite Nat.add_0_r in suffix. now rewrite suffix in tail.
  }
  pose proof (checked_initial_structured_frame_plugs Σ Γ d es e Z P r s checked any premises
    placed shape source_exact cut_allowed s_typed frame weak_frame weak_frames weak_identity) as plugs.
  exact (initial_structured_component_from_generic_plug Σ Γ d es e Z P r σ τ h
    checked any premises placed shape source_exact cut_allowed σ_typed τ_typed
    frame morphism identity cut_frame cut_frames cut_identity plugs).
Qed.
