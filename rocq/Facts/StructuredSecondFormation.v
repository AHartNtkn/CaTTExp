(* Formation after the first comparison of a full structured value row. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CheckedSignaturePrefixes FamilyValueComponents FamilyValueSourceActions
  MorphismPrefixFormation OrdinaryMorphismFormation OperationFramePlugs PartSourceScope PlacesAmbientSyntax
  RecordedSignatureSyntax RecordedSourceActions RelativePlaceLookup RelativePlacementTransport RuleWidths Presupposition
  SignaturePrefixes SignatureProjectionTyping SignatureScope SimultaneousWhiskArguments StructuredRecordedAction StructuredRowFormation
  StructuredRowFramePlugs StructuredSecondTargets StructuredValueGenericPlacement StructuredValueInputs
  SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Lemma value_row_second_context es e :
  value_entry e -> mor_size e = 2 ->
  skipn (entry_size e - 2) (sg_ctx (e :: es)) = part_ty es e 1 :: sg_ctx (cut e 1 es).
Proof.
  destruct e as [|B|v s|A R|u|w q|t u bs q|k F G q bs|w q|t q|F G q bs];
    cbn [value_entry mor_size]; intros shape full; try contradiction; try discriminate.
  - reflexivity.
  - pose proof (first_part_type es (star_cell k F G q bs)) as first.
    destruct k, bs; cbn [entry_size Nat.sub sg_ctx seq rev map app skipn cut first_part] in first |- *;
      now rewrite first.
Qed.

Local Lemma typed_second_declaration Σ Γ es e σ :
  value_entry e -> mor_size e = 2 -> derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  let k := entry_size e - 1 in let s := skipn k σ in
  derivable Σ (j_args Γ s (sg_ctx (cut e 1 es))) /\
  derivable Σ (j_tm Γ (nth (k - 1) σ (var 0)) (sub_ty (at_ s) (part_ty es e 1))).
Proof.
  intros shape full typed k s.
  assert (positive : 2 <= entry_size e).
  {
    clear -shape full.
    destruct e as [|B|v s|A R|u|w q|t u bs q|k F G q bs|w q|t q|F G q bs];
      cbn [value_entry mor_size entry_size] in *; try contradiction; try discriminate; try lia.
    destruct k, bs; cbn; lia.
  }
  pose proof (arguments_length _ _ _ _ typed) as width.
  rewrite sg_ctx_length in width. cbn [total] in width.
  assert (split_at : forall (u : list tm) n, n < length u ->
    skipn n u = nth n u (var 0) :: skipn (S n) u).
  {
    intros u n. revert u.
    induction n as [|n IH]; intros [|t u] inside; cbn [length] in inside; try lia.
    - reflexivity.
    - cbn [skipn nth]. apply IH. lia.
  }
  pose proof (arguments_skipn Σ Γ (entry_size e - 2) σ (sg_ctx (e :: es)) typed) as tail.
  rewrite (value_row_second_context es e shape full), split_at in tail by lia.
  replace (S (entry_size e - 2)) with k in tail by (unfold k; lia).
  replace (entry_size e - 2) with (k - 1) in tail by (unfold k; lia).
  now apply arguments_ext_iff in tail.
Qed.

Theorem checked_full_structured_second_component Σ Γ d es e Z P r σ τ h :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> mor_size e = 2 -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  el_lookup_neutral (source_later es r) ->
  derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (e :: es))) ->
  let D := cut e 1 es in
  let s := skipn (entry_size e - 1) σ in let t := skipn (entry_size e - 1) τ in
  let U := Sg d D in let ones := one_mor d D s in
  let Δ := morphism_frame U s ++ Γ in let k := sg_size U + sg_mor U in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_args Γ h (mor_ctx U s t ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx U s s ones)) ->
  structured_cut_formation Σ Γ d D r s ->
  structured_cut_formation Σ Δ d (entries (wk_sg k U)) r (map (wk k) s) ->
  derivable Σ (j_ty Γ (comp_ty d es e 1 σ τ h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 1 σ ones) (comp_ty d es e 1 σ σ ones ones)).
Proof.
  intros checked any premises placed shape full sources allowed σ_typed τ_typed D s t U ones Δ k
    frame morphism identity actual generic.
  set (A := part_ty es e 1). set (Z1 := wk 1 Z). set (P1 := wk_sg 1 P).
  set (w := structure Z1 P1).
  assert (row : entry_ok AnySignature [] [] None es e) by now inversion placed.
  assert (cut_placed : all_entries AnySignature [] [] None D).
  { unfold D. cbn [cut]. inversion placed; subst. constructor; [assumption|now apply first_part_entry_ok]. }
  assert (bound : mor_size e <= 2) by lia.
  assert (inside : 1 < mor_size e) by lia.
  pose proof (cut_signature d es e 1 bound inside any) as any_cut.
  pose proof (cut_signature_premises Σ Γ d es e 1 bound inside premises) as cut_premises.
  fold D in any_cut, cut_premises.
  destruct (typed_second_declaration Σ Γ es e σ shape full σ_typed) as [ss typed_x].
  destruct (typed_second_declaration Σ Γ es e τ shape full τ_typed) as [tt typed_y].
  fold D s A in ss, typed_x. fold D t A in tt, typed_y.
  assert (declared : derivable Σ (j_ty (sg_ctx D ++ Γ) A)).
  {
    pose proof (Forall_inv premises) as formed.
    change (derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ))) in formed.
    rewrite <- (firstn_skipn (entry_size e - 2) (sg_ctx (e :: es))), <- app_assoc,
      (value_row_second_context es e shape full) in formed.
    apply TypedRenaming.context_head. exact (context_suffix Σ _ _ formed).
  }
  destruct (full_structured_second_base es e Z P r row shape full sources) as (based & base & target).
  fold A in based, base, target. fold D in target.
  change (fst (base_type A) = [val_total w]) in base.
  assert (endpoints : derivable Σ (j_tm (sg_ctx D ++ Γ) (gen P1 0) star)).
  {
    pose proof (SignatureProjectionTyping.displayed_map_objects_typed Σ (sg_ctx D ++ Γ) A based declared) as objects.
    rewrite base in objects. exact (Forall_inv (Forall_inv_tail objects)).
  }
  assert (second_sources : part_sources es e 1 = [of_value w (Some r)]).
  {
    unfold w, Z1, P1. change (part_sources es e 1 = [of_value (wk_value 1 (structure Z P)) (Some r)]).
    destruct e; cbn [value_entry mor_size] in shape, full; try contradiction; try discriminate;
      cbn [part_sources] in sources |- *; rewrite wk_value_zero in sources;
      injection sources as value selected; now rewrite value, selected.
  }
  assert (noncarrier : e <> carrier) by (intro impossible; subst e; contradiction).
  pose proof (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any premises) as [scope ctx].
  destruct (ordinary_component_sources_scoped (length Γ) AnySignature d es e 1 None
    noncarrier bound inside placed scope ctx) as (_ & _ & _ & _ & scoped).
  rewrite second_sources in scoped. fold D in scoped.
  pose proof (Forall_inv scoped) as w_scope.
  assert (record : recorded D (gen P1 0) (Some r)).
  { destruct w_scope as (_ & observed & _). exact observed. }
  destruct (StructuredValueInputs.placed_initial_structured_value None es e Z P r shape row sources)
    as [value old_record].
  assert (detached : detached_prefix [first_part e]) by (destruct e; cbn [value_entry] in shape; try contradiction; exact I).
  assert (valueD : star_term D [] None w).
  {
    pose proof (star_term_after_detached_prefix [first_part e] es _ detached value) as shift.
    assert (head_width : entry_size (first_part e) = 1)
      by (destruct e; cbn [value_entry mor_size] in shape, full; try contradiction; try discriminate; reflexivity).
    cbn [total app] in shift. rewrite head_width in shift. exact shift.
  }
  assert (plain : el_lookup_neutral (source_later D r)).
  {
    destruct old_record as [r_bound _]. unfold source_later, D. cbn [cut length].
    replace (S (length es) - r) with (S (length es - r)) by lia.
    cbn [firstn].
    change (el_lookup_neutral ([first_part e] ++ firstn (length es - r) es)).
    apply el_lookup_neutral_append; [|exact allowed].
    destruct e; cbn [value_entry] in shape; try contradiction; exact I.
  }
  pose proof (covariance_after_morphism_dummies D _ target) as guard.
  destruct actual as [actual_frame [actual_frames actual_identity]].
  destruct generic as [generic_frame [generic_frames generic_identity]].
  pose proof (checked_structured_frame_plugs Σ Γ d D A Z1 P1 r s checked any_cut cut_premises cut_placed valueD
    record endpoints based base plain ss frame generic_frame generic_frames generic_identity) as plugs.
  destruct (checked_structured_action_at_record Σ Γ d D Z1 P1 r s t h checked any_cut cut_premises valueD record
    endpoints plain ss tt morphism actual_frame actual_frames actual_identity) as (f & action & f_typed).
  destruct (checked_structured_action_at_record Σ Γ d D Z1 P1 r s s ones checked any_cut cut_premises valueD record
    endpoints plain ss ss identity actual_frame actual_frames actual_identity) as (g & act_one & g_typed).
  fold U ones w in action, act_one.
  assert (domains : forall u, inputs (view (sub_ty (at_ u) A)) = [sub (at_ u) (gen P1 0)]).
  {
    intro u. rewrite OperationFramePlugs.map_field_inputs, base_type_substitution
      by (exact based || now apply of_maps_substitution).
    cbn [fst]. rewrite base. reflexivity.
  }
  pose proof (substitute_relative_term Σ Γ (sg_ctx D) s (gen P1 0) star checked ss endpoints) as total_s.
  assert (actual_action : typed_input_plugs Σ Γ (inputs (view (sub_ty (at_ t) A)))
    [source_map self_pull d D s t h ones (of_value w (Some r))]).
  { rewrite domains, action. constructor; [now constructor|exact f_typed|constructor]. }
  assert (one_action : typed_input_plugs Σ Γ (inputs (view (sub_ty (at_ s) A)))
    [source_map self_pull d D s s ones ones (of_value w (Some r))]).
  { rewrite domains, act_one. constructor; [now constructor|exact g_typed|constructor]. }
  pose proof (family_value_component_from_typed_actions Σ Γ d D A w (Some r)
    s t h (nth ((entry_size e - 1) - 1) σ (var 0)) (nth ((entry_size e - 1) - 1) τ (var 0))
    checked any_cut cut_premises based base record w_scope guard declared ss tt typed_x typed_y
    frame morphism plugs one_action actual_action) as formed.
  unfold family_value_atom in formed. rewrite <- second_sources in formed.
  destruct e; try contradiction; discriminate full || exact formed.
Qed.
