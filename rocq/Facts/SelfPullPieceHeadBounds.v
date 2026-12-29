(* The cone comparisons used in the identity pullback. *)
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds ValueHeadBuilders MorphismBuilderHeadBounds
  RecordedSourceMapHeadBounds StructureSourceMapHeadBounds ConeHeadBounds SelfPullHeadCombinators.

Local Lemma structure_maps_bound : source_map_head_bounds.
Proof. exact (source_map_head_bounds_from_structures structured_source_maps_head_bounded). Qed.

Local Lemma cone_carried_head_bound n P σ i e :
  signature_head_bound P <= n -> bounded_terms n σ -> bounded_terms n e ->
  term_head_bound (carried_ (part_at P σ i) e) <= n.
Proof.
  intros signature args components.
  exact (Logic.proj1 (ConeHeadBounds.bounded_part_at n P σ i structure_maps_bound signature args) e components).
Qed.

Local Lemma cone_drop_head_bound n P σ i e :
  signature_head_bound P <= n -> bounded_terms n σ -> bounded_terms n e ->
  term_head_bound (drop_ (part_at P σ i) e) <= n.
Proof.
  intros signature args components.
  exact (Logic.proj1 (Logic.proj2 (ConeHeadBounds.bounded_part_at n P σ i structure_maps_bound signature args)) e components).
Qed.

Local Lemma cone_drop_value_head_bound n P σ i :
  signature_head_bound P <= n -> bounded_terms n σ ->
  term_head_bound (drop_val (part_at P σ i)) <= n.
Proof.
  intros signature args.
  exact (Logic.proj1 (Logic.proj2 (Logic.proj2 (ConeHeadBounds.bounded_part_at n P σ i structure_maps_bound signature args)))).
Qed.

Local Lemma cone_drop_one_head_bound n P σ i :
  signature_head_bound P <= n -> bounded_terms n σ ->
  term_head_bound (drop_one (part_at P σ i)) <= n.
Proof.
  intros signature args.
  destruct (ConeHeadBounds.bounded_part_at n P σ i structure_maps_bound signature args) as (_ & _ & _ & bound & _).
  exact bound.
Qed.

Local Lemma cone_carried_one_head_bound n P σ i :
  signature_head_bound P <= n -> bounded_terms n σ ->
  term_head_bound (carried_one (part_at P σ i)) <= n.
Proof.
  intros signature args.
  destruct (ConeHeadBounds.bounded_part_at n P σ i structure_maps_bound signature args) as (_ & _ & _ & _ & bound & _).
  exact bound.
Qed.

Local Lemma bounded_signature_entries n P :
  signature_head_bound P <= n -> bounded_entries n (entries P).
Proof. destruct P. now apply list_head_bound_iff. Qed.

Local Ltac self_pull_parts :=
  repeat first [
    progress solve_self_coherence_heads |
    match goal with
    | |- term_head_bound (lft _ _ _) <= _ => apply bounded_lift
    | |- term_head_bound (gen _ _) <= _ => apply bounded_gen
    | |- term_head_bound (wk _ _) <= _ => unfold wk; apply rename_term_head_bound
    | |- term_head_bound (cong _ _ _ _ _ _ _) <= _ => apply bounded_cong
    | |- term_head_bound (nth _ _ (var 0)) <= _ => apply bounded_nth_term
    | |- signature_head_bound (pull_sg _ _ _ _ _) <= _ => apply bounded_pull_sg
    | |- term_head_bound (carried_ (part_at _ _ _) _) <= _ => apply cone_carried_head_bound
    | |- term_head_bound (drop_ (part_at _ _ _) _) <= _ => apply cone_drop_head_bound
    | |- term_head_bound (drop_val (part_at _ _ _)) <= _ => apply cone_drop_value_head_bound
    | |- term_head_bound (drop_one (part_at _ _ _)) <= _ => apply cone_drop_one_head_bound
    | |- term_head_bound (carried_one (part_at _ _ _)) <= _ => apply cone_carried_one_head_bound
    | |- bounded_terms _ (_ ++ _) => apply Forall_app; split
    | |- bounded_terms _ (skipn _ _) => apply bounded_skip_terms
    | |- bounded_entries _ (skipn _ _) => apply bounded_skip_entries
    | |- bounded_entries _ (entries _) => apply bounded_signature_entries
    | |- bounded_terms _ (vs _ _) => apply bounded_vs
    | |- bounded_terms _ (map (wk _) _) => apply bounded_weakened_terms
    | |- bounded_terms _ (cone_ones _ _) => apply bounded_cone_ones; [exact structure_maps_bound| |]
    end].

Lemma bounded_paste n E X p σ e :
  term_head_bound E <= n -> term_head_bound X <= n -> term_head_bound p <= n ->
  bounded_terms n σ -> bounded_terms n e ->
  term_head_bound (paste E X p σ e) <= n.
Proof.
  intros E_bound X_bound p_bound σ_bound e_bound.
  unfold paste. cbv beta zeta. self_pull_parts.
Qed.

Definition natural_paste_head_bounds :=
  forall n E X p σ e,
    term_head_bound E <= n -> term_head_bound X <= n -> term_head_bound p <= n ->
    bounded_terms n σ -> bounded_terms n e ->
    term_head_bound (nat_paste E X p σ e) <= n.

Ltac solve_self_pull_builder_heads := self_pull_parts.
