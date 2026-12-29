(* Reduce recorded source-map bounds to the structure-specific map. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds ValueHeadBuilders MorphismAtomHeadBounds MorphismBuilderHeadBounds
  WhiskHeadBounds.

Definition structure_source_map_head_bounds :=
  forall n self d es σ τ h ones Z P m,
    bounded_identity_pull n self -> bounded_entries n es -> bounded_terms n σ ->
    bounded_terms n τ -> bounded_terms n h -> bounded_terms n ones ->
    value_head_bound (structure Z P) <= n ->
    bounded_plug n (source_map self d es σ τ h ones (of_value (structure Z P) (Some m))).

Local Lemma bounded_object_source_prefix n d es σ τ h t m :
  bounded_entries n es -> bounded_terms n σ -> bounded_terms n τ ->
  bounded_terms n h -> term_head_bound t <= n ->
  let later := firstn (length es - m) es in
  let a := total entry_size later in let b := total mor_size later in
  bounded_plug n (Some (object_source_map d (skipn (length es - m) es)
    (skipn a σ) (skipn a τ) (skipn b h) (unwk a t))).
Proof.
  intros entries σ_bound τ_bound h_bound t_bound.
  apply bounded_object_source_map.
  - now apply bounded_skip_entries.
  - now apply bounded_skip_terms.
  - now apply bounded_skip_terms.
  - now apply bounded_skip_terms.
  - unfold unwk. now apply rename_term_head_bound.
Qed.

Theorem source_map_head_bounds_from_structures :
  structure_source_map_head_bounds -> source_map_head_bounds.
Proof.
  intros structure_bound n self d es σ τ h ones s self_bound entries σ_bound τ_bound h_bound ones_bound head.
  destruct s as [t [m|]|w [m|]]; try exact I.
  - exact (bounded_object_source_prefix n d es σ τ h t m entries σ_bound τ_bound h_bound head).
  - destruct w as [S t N F|N F|Z P].
    + exact (bounded_object_source_prefix n d es σ τ h (val_total (pulled S t N F)) m
        entries σ_bound τ_bound h_bound
        (Logic.proj1 (Logic.proj1 (bounded_values_and_families n) _ head))).
    + exact (bounded_object_source_prefix n d es σ τ h (val_total (itself N F)) m
        entries σ_bound τ_bound h_bound
        (Logic.proj1 (Logic.proj1 (bounded_values_and_families n) _ head))).
    + now apply structure_bound.
Qed.
