(* A typed top-chain value would give the forbidden reverse interchanger
   filler. The reduction applies in both gaps and through any template. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import AssignedCoherenceArguments InterchangerRefusal
  InterchangerValues TypedArgumentCertificates TypedAssignedValues.
Import ListNotations.

Section ReverseValue.
Context (first : bool) (X Y Z f alpha f' q beta q' : nat).
Local Abbreviation gap := (if first then 0 else 1).
Local Abbreviation tree := (interchanger_tree first X Y Z f alpha f' q beta q').
Local Abbreviation reverse_type := (reverse_interchanger_type first X Y Z f alpha f' q beta q').

Context (D : look) (xs : list nat).
Context (survivors : Permutation (tree_vars tree) xs).
Context (type_X : D X = star) (type_Y : D Y = star) (type_Z : D Z = star).
Context (type_f : D f = maps [var X] (var Y))
    (type_f' : D f' = maps [var X] (var Y))
    (type_q : D q = maps [var Y] (var Z))
    (type_q' : D q' = maps [var Y] (var Z)).
Context (type_alpha : D alpha = cell To gap (maps [var X] (var Y)) (var f) (var f'))
    (type_beta : D beta = cell To gap (maps [var Y] (var Z)) (var q) (var q')).

Theorem reverse_interchanger_no_typed_value :
  NoDup xs -> forall z, ~ typed_value_at D xs reverse_type z.
Proof.
  intros distinct z interpreted.
  destruct interpreted as (ins & out & a & b & base & target & source & built).
  change (Some ([var X], var Z) = Some (map var ins, var out)) in base.
  destruct ins as [|i [|j ins]]; try discriminate.
  injection base as <- <-.
  pose proof (interchanger_target_value first X Y Z f alpha f' q beta q' D xs
    survivors type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta)
    as [_ unique_target].
  pose proof (interchanger_source_value first X Y Z f alpha f' q beta q' D xs
    survivors type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta)
    as [_ unique_source].
  apply (reverse_interchanger_chain_impossible D first X Y Z f alpha f' q beta q' xs
    type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta survivors distinct z).
  exact (AssignedCoherenceArguments.image_cell_endpoints_permutation D xs gap [X] Z 2 a b _ _ z
    (unique_target a target) (unique_source b source) built).
Qed.
End ReverseValue.

Section FromTypedValueExistence.
Context (Σ : list opaque).
Context (typed_values : forall Γ t A,
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  exists z, typed_value_at (tyat Γ) (seq 0 (length Γ)) A z).

Theorem reverse_interchanger_underivable_from_typed_values
    Γ (first : bool) X Y Z f alpha f' q beta q' t :
  let gap := if first then 0 else 1 in
  let D := tyat Γ in
  let tree := interchanger_tree first X Y Z f alpha f' q beta q' in
  Permutation (tree_vars tree) (seq 0 (length Γ)) ->
  D X = star -> D Y = star -> D Z = star ->
  D f = maps [var X] (var Y) -> D f' = maps [var X] (var Y) ->
  D q = maps [var Y] (var Z) -> D q' = maps [var Y] (var Z) ->
  D alpha = cell To gap (maps [var X] (var Y)) (var f) (var f') ->
  D beta = cell To gap (maps [var Y] (var Z)) (var q) (var q') ->
  operation_free t ->
  ~ derivable Σ (j_tm Γ t (reverse_interchanger_type first X Y Z f alpha f' q beta q')).
Proof.
  intros gap D tree survivors type_X type_Y type_Z type_f type_f' type_q type_q'
    type_alpha type_beta free typed.
  assert (pasted : pasting D (seq 0 (length Γ))).
  { exists tree. split; [|exact survivors].
    exact (InterchangerRefusal.full_tree_planar D first X Y Z f alpha f' q beta q'
      type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta). }
  destruct (typed_values Γ t _ pasted typed free) as (z & interpreted).
  apply (reverse_interchanger_no_typed_value first X Y Z f alpha f' q beta q'
    D (seq 0 (length Γ)) survivors type_X type_Y type_Z type_f type_f'
    type_q type_q' type_alpha type_beta (seq_NoDup _ _) z interpreted).
Qed.
End FromTypedValueExistence.


Local Lemma typed_value_existence Σ :
  definitions_ok Σ ->
  forall Γ t A, pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  exists z, typed_value_at (tyat Γ) (seq 0 (length Γ)) A z.
Proof.
  intros checked Γ t A pasted typed free.
  destruct (typed_operation_free_assigned_value Σ Γ t A checked pasted typed free)
    as (z & _ & interpreted).
  now exists z.
Qed.

Definition reverse_interchanger_underivable Σ (checked : definitions_ok Σ) :=
  reverse_interchanger_underivable_from_typed_values Σ (typed_value_existence Σ checked).
