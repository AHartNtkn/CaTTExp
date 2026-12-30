(* Assembly of diagram extension and substitution on represented values. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionValueAlignment ContractionValueExistence FreenessStatements
  NestedSemanticValues PlanarDiagramExtension TotalTypedSemanticSubstitution
  TypedAssignedValues TypedValueUniqueness ValueImageSubstitution.

Theorem planar_diagram_extension : planar_diagram_extension_property.
Proof. exact planar_diagram_extension_exists_unique. Qed.

Theorem represented_substitution : represented_substitution_property.
Proof.
  intros Σ Θ Γ s T U ambient target D E xs ys names names' checked typed free_s distinct' target_distinct rho.
  destruct (typed_substitution_totally_preserves_represented_values Σ Θ Γ s T U ambient target names names'
    checked typed free_s) as (v & F & arguments & assignment & extends & unique & maps & pieces & raw &
      objects & map_values & directed_values & equality_pieces & equality_terms).
  exists v, F.
  split; [exact arguments|]. split; [exact assignment|].
  split; [exact (conj extends unique)|]. split; [exact maps|]. split; [exact pieces|].
  split; [exact objects|]. split; [exact map_values|]. split; [exact directed_values|].
  split; [exact equality_pieces|]. split; [exact equality_terms|].
  intros t A term free. split.
  - exact (typed_term_has_nested_semantic_value Σ Θ T ambient t A checked names term free).
  - intros z nested.
    assert (pasted_source : pasting D xs) by now exists T.
    destruct (typed_operation_free_assigned_value Σ Θ t A checked pasted_source term free)
      as (source & source_value & _).
    destruct (typed_nested_semantic_readback Σ t Θ T ambient A z term nested) as (chain & chain_value & reads).
    destruct (raw t source source_value) as (image_chain & image_value & image_rows).
    assert (image_term : derivable Σ (j_tm Γ (sub (at_ s) t) (sub_ty (at_ s) A))).
    { exact (substitute_complete_term Σ checked Θ Γ s t A typed term). }
    assert (image_free : operation_free (sub (at_ s) t)).
    { apply ContractionValueExistence.operation_free_term_substitution; [|exact free].
      now apply ContractionValueAlignment.operation_free_declared_arguments. }
    destruct (typed_nested_semantic_value Σ checked (sub (at_ s) t) Γ U target _ names' image_term image_free
      image_chain (assigned_value_is_value E ys _ _ image_value)) as (w & evaluated & compares).
    exists w. split; [exact evaluated|].
    transitivity image_chain; [|now symmetry].
    transitivity (flat_map (image v) source); [|exact image_rows].
    apply Permutation_flat_map. transitivity chain; [exact reads|].
    eapply typed_operation_free_value_unique; [exact checked|exact term|exact free|exact chain_value|].
    now apply assigned_value_is_value.
Qed.

Theorem contracted_nested_value : contracted_nested_value_property.
Proof. exact typed_contraction_has_full_nested_value. Qed.
