(* Operation heads in ordinary judgments over a checked registry. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import UnfoldingSymbolAction RuleHeadBounds CheckedHeadBounds OrdinaryHeadBounds TermFormation
  MorphismBuilderHeadBounds MorphismComponentHeadBounds MorphismRuleHeadBounds RecordedSourceMapHeadBounds
  StructureSourceMapHeadBounds SelfPullHeadBounds SelfPullNaturalityHeadBounds.

Theorem bounded_identity_pull_all n : bounded_identity_pull n self_pull.
Proof. exact (identity_pull_head_bound_from_naturality bounded_nat_paste n). Qed.

Local Lemma bounded_all_source_maps : source_map_head_bounds.
Proof. exact (source_map_head_bounds_from_structures structured_source_maps_head_bounded). Qed.

Theorem ordinary_derivation_head_bounds Σ :
  symbol_interfaces_bounded Σ ->
  forall J, derivable Σ J -> premise_head_bounds (symbol_count + length Σ) J.
Proof.
  intro interfaces. apply ordinary_head_bounds_from_morphisms; [| |exact interfaces].
  - intros n d es σ entries types args.
    exact (bounded_one_mor_from_sources n d es σ bounded_all_source_maps (bounded_identity_pull_all n) entries types args).
  - intros n d es i σ τ h ones valid entries types σ_bound τ_bound h_bound ones_bound.
    exact (bounded_mor_ty_from_sources n d es i σ τ h ones bounded_all_source_maps
      (bounded_identity_pull_all n) valid entries types σ_bound τ_bound h_bound ones_bound).
Qed.

Lemma ordinary_interface_head_bounds Σ :
  symbol_interfaces_bounded Σ -> typed_interface_head_bound Σ.
Proof.
  intros interfaces D A formed.
  destruct (ordinary_derivation_head_bounds Σ interfaces _ formed) as [context type].
  unfold interface_head_bound. now apply Nat.max_lub_iff.
Qed.

Theorem checked_registry_head_bounds Σ :
  definitions_ok Σ -> symbol_interfaces_bounded Σ.
Proof. exact (checked_interfaces_bounded_from_ordinary ordinary_interface_head_bounds Σ). Qed.

Theorem checked_ordinary_head_bounds Σ :
  definitions_ok Σ ->
  forall J, derivable Σ J -> premise_head_bounds (symbol_count + length Σ) J.
Proof.
  intro checked. exact (ordinary_derivation_head_bounds Σ (checked_registry_head_bounds Σ checked)).
Qed.

Theorem checked_extension_symbol_action Σ o :
  definitions_ok (Σ ++ [o]) ->
  UnfoldingRules.unfolding_symbol_action (symbol_count + length Σ) (body o) (Σ ++ [o]) Σ.
Proof.
  intro checked.
  assert (last : nth_error (Σ ++ [o]) (length Σ) = Some o).
  { rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  destruct (opaque_declaration_at_prefix _ _ _ checked last) as
    (prefix & body_typed & type_formed & _).
  rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in prefix, body_typed, type_formed.
  pose proof (checked_registry_head_bounds Σ prefix) as interfaces.
  apply extension_unfolding_symbol_action; [exact interfaces| |exact body_typed].
  exact (ordinary_interface_head_bounds Σ interfaces _ _ type_formed).
Qed.
