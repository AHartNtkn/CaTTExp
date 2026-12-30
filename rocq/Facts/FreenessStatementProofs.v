(* Assembly of diagram extension and recursive semantic substitution. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarPieces.
From CaTTExp.Facts Require Import CompleteSubstitution ContractedSemanticValues
  ContractionValueAlignment ContractionValueExistence FreenessStatements MapPreservingImageAssignment
  NestedSemanticValues PieceFillers PlanarCellImage PlanarDiagramExtension PlanarImageFunctor PlanarImageRows
  PlanarMapSubstitution PlanarMapValues PlanarSemanticAction PlanarSemanticDiagram PlanarStructureMaps
  RepresentedValueRowAgreement RepresentedValueRows ResultTypeFormation SemanticValueSubstitution
  TotalTypedSemanticSubstitution TypedAssignedValues TypedPlanarAssignment TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Theorem planar_diagram_extension : planar_diagram_extension_property.
Proof. exact planar_diagram_extension_exists_unique. Qed.

Local Lemma represented_point_rows Γ T ambient t A raw
    (represented : represented_term_value Γ T ambient t A raw) :
  levels A = 0 ->
  represented_value_rows Γ T ambient t A raw represented (point_rows raw).
Proof.
  destruct represented; intro point; try discriminate.
  - apply represented_object_rows. reflexivity.
  - apply represented_map_rows. reflexivity.
Qed.

Local Lemma point_rows_image v a b :
  Permutation (flat_map (image v) a) b ->
  forall i side, Permutation (flat_map (image v) (point_rows a i side)) (point_rows b i side).
Proof. intros acted [|i] side; [exact acted|reflexivity]. Qed.

Section RepresentedRows.
Context (Σ : list opaque) (Θ Γ : list ty) (s : list tm)
  (T U : tree) (ambient : planar (tyat Θ) T) (target : planar (tyat Γ) U).
Local Abbreviation D := (tyat Θ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Θ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation f := (at_ s).
Local Abbreviation rho := (coherence_object_images s).
Context (names' : Permutation (tree_vars U) ys).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') (seq_NoDup _ _)).
Context (checked : definitions_ok Σ) (typed : derivable Σ (j_sub Γ s Θ)) (free_s : Forall operation_free s)
  (v : nat -> list gcell) (F : planar_structure_map D E T U ambient target en rho).
Context (assignment : planar_assignment D E xs ys rho v).
Context (maps : forall ins out x y,
  structure_map_maps D E T U ambient target en rho F ins out x y <->
  planar_map_action D E T U rho v ins out x y).
Context (pieces : forall S V cut cut' g bound bound' n x y,
  structure_map_pieces D E T U ambient target en rho F S V cut cut' g bound bound' n x y <->
  planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y).
Context (objects : represents_substitution_totally_on_objects Θ Γ s U target)
  (map_values : represents_substitution_totally_on_maps Σ Θ Γ s T U ambient target names' F)
  (directed_values : represents_substitution_totally_on_directed Σ Θ Γ s T U ambient target names' F)
  (equality_terms : represents_substitution_totally_on_equality_terms Σ Θ Γ s T U ambient target names' F).

Local Lemma represented_substitution_rows t A raw
    (represented : represented_term_value Θ T ambient t A raw) :
  derivable Σ (j_tm Θ t A) -> operation_free t -> operation_free_ty A ->
  exists rows raw' (represented' : represented_term_value Γ U target (sub f t) (sub_ty f A) raw') rows',
    represented_value_rows Θ T ambient t A raw represented rows /\
    represented_value_rows Γ U target (sub f t) (sub_ty f A) raw' represented' rows' /\
    forall i side, Permutation (flat_map (image v) (rows i side)) (rows' i side).
Proof.
  destruct represented as [X declared object|t ins out x value|t g B l r S cut bound x base value|
    t h B l r S cut bound n x y value]; intros term free free_A.
  - pose proof (objects X declared object) as represented'.
    destruct (generator_object_image D xs E ys rho v
      (map_preserving_generators D xs E ys rho v (planar_assignment_maps D E xs ys rho v assignment))
      X declared object) as (_ & _ & image_X).
    exists (point_rows [GE X]), [GE (rho X)], represented', (point_rows [GE (rho X)]).
    split; [apply represented_point_rows; reflexivity|].
    split; [apply represented_point_rows; reflexivity|].
    apply point_rows_image. cbn [flat_map image]. now rewrite image_X, app_nil_r.
  - destruct (map_values ins out x t term free value) as (y & acted & represented').
    exists (point_rows (planar_map_chain D T ins out x)),
      (planar_map_chain E U (map rho ins) (rho out) y), represented',
      (point_rows (planar_map_chain E U (map rho ins) (rho out) y)).
    split; [apply represented_point_rows; reflexivity|].
    split; [apply represented_point_rows; reflexivity|].
    pose proof (Logic.proj1 (maps ins out x y) acted) as image_value.
    unfold planar_map_action in image_value.
    apply point_rows_image. now rewrite image_value.
  - destruct (directed_values S cut g bound B l r t x term free base value)
      as (V & cut' & bound' & y & (_ & inputs & output) & value' & acted).
    assert (formed_B : derivable Σ (j_ty Θ B)).
    { apply (OperationFreeTyping.cell_type_base_formed Σ Θ To g B l r).
      exact (Logic.proj2 (term_presupposition Σ Θ t _ checked term)). }
    assert (free_B : operation_free_ty B) by now inversion free_A.
    assert (base' : base_of (view (sub_ty f B)) = Some (map var (tree_inputs V), var (root V))).
    { rewrite inputs, output.
      exact (TotalTypedSemanticSubstitution.substitute_named_base Σ Θ Γ s typed free_s
        B (tree_inputs S) (root S) formed_B free_B base). }
    pose (represented' := represented_directed Γ U target (sub f t) g (sub_ty f B)
      (sub f l) (sub f r) V cut' bound' y base' value').
    exists (semantic_piece_row D T S ambient cut g bound _ x), _, represented',
      (semantic_piece_row E U V target cut' g bound' _ y).
    split; [apply represented_directed_rows; reflexivity|].
    split; [apply represented_directed_rows; reflexivity|].
    intros i side. apply (Logic.proj1 (pieces S V cut cut' g bound bound' _ x _)) in acted.
    specialize (acted i side). rewrite semantic_piece_row_reindex in acted. now symmetry.
  - destruct (equality_terms S cut h bound B l r t n x y term free value)
      as ((V & cut' & bound' & n' & x' & y' & dimension & _ & value' & acts_x & _) & _).
    pose (represented' := represented_equality Γ U target (sub f t) h (sub_ty f B)
      (sub f l) (sub f r) V cut' bound' n' x' y' value').
    exists (semantic_piece_row D T S ambient cut h bound n x), [], represented',
      (semantic_piece_row E U V target cut' h bound' n' x').
    split; [apply represented_equality_rows; reflexivity|].
    split; [apply represented_equality_rows; reflexivity|].
    intros i side. apply (Logic.proj1 (pieces S V cut cut' h bound bound' n x _)) in acts_x.
    specialize (acts_x i side). rewrite semantic_piece_row_reindex in acts_x. now symmetry.
Qed.
End RepresentedRows.

Theorem recursive_substitution : recursive_substitution_property.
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
  intros t A term free.
  set (u := sub (at_ s) t).
  set (B := sub_ty (at_ s) A).
  assert (pasted_source : pasting D xs) by now exists T.
  assert (free_A : operation_free_ty A).
  { eapply ContractedSemanticValues.operation_free_typed_type; [|exact term|exact free].
    now apply TypedPlanarAssignment.pasting_context_operation_free. }
  assert (image_term : derivable Σ (j_tm Γ u B)).
  { exact (substitute_complete_term Σ checked Θ Γ s t A typed term). }
  assert (image_free : operation_free u).
  { unfold u. apply ContractionValueExistence.operation_free_term_substitution; [|exact free].
    now apply ContractionValueAlignment.operation_free_declared_arguments. }
  assert (free_B : operation_free_ty B).
  { unfold B. apply ContractionValueExistence.operation_free_type_substitution; [|exact free_A].
    now apply ContractionValueAlignment.operation_free_declared_arguments. }
  split; [exact (typed_term_has_nested_semantic_value Σ Θ T ambient t A checked names term free)|].
  split; [exact (typed_term_has_nested_semantic_value Σ Γ U target u B checked names' image_term image_free)|].
  intros z V rows w W image_rows source target_value.
  destruct (typed_nested_semantic_full_readout Σ Θ T ambient t A z V rows checked term free source)
    as (source_raw & source_rep & _ & source_rows & source_top).
  destruct (typed_nested_semantic_full_readout Σ Γ U target u B w W image_rows checked image_term image_free target_value)
    as (target_raw & target_rep & _ & target_rows & target_top).
  split.
  - destruct (typed_operation_free_assigned_value Σ Θ t A checked pasted_source term free)
      as (assigned_source & source_value & _).
    destruct (raw t assigned_source source_value) as (image_chain & image_value & image_top).
    transitivity (flat_map (image v) source_raw); [now apply Permutation_flat_map|].
    transitivity (flat_map (image v) assigned_source).
    { apply Permutation_flat_map.
      eapply typed_operation_free_value_unique; [exact checked|exact term|exact free| |].
      - exact (represented_term_kernel_value Θ T ambient _ _ _ source_rep).
      - now apply assigned_value_is_value. }
    transitivity image_chain; [exact image_top|].
    transitivity target_raw; [|now symmetry].
    eapply typed_operation_free_value_unique; [exact checked|exact image_term|exact image_free| |].
    + exact (assigned_value_is_value E ys _ _ image_value).
    + exact (represented_term_kernel_value Γ U target _ _ _ target_rep).
  - destruct (represented_substitution_rows Σ Θ Γ s T U ambient target names' checked typed free_s
      v F assignment maps pieces objects map_values directed_values equality_terms t A source_raw source_rep
      term free free_A) as (read_source & read_raw & read_rep & read_target & reads_source & reads_target & acts).
    intros i side.
    transitivity (flat_map (image v) (read_source i side)).
    { apply Permutation_flat_map.
      exact (typed_represented_value_rows_agree Θ T ambient Σ names checked t A source_raw source_raw
        source_rep source_rep rows read_source term free free_A source_rows reads_source i side). }
    transitivity (read_target i side); [apply acts|].
    exact (typed_represented_value_rows_agree Γ U target Σ names' checked u B read_raw target_raw
      read_rep target_rep read_target image_rows image_term image_free free_B reads_target target_rows i side).
Qed.

Theorem contracted_nested_value : contracted_nested_value_property.
Proof. exact typed_contraction_has_full_nested_value. Qed.
