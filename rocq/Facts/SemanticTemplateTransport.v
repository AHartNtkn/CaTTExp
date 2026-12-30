(* Apply an intrinsic planar map to the previously selected template value. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu NuStrictMaps PlanarPieces PlanarMaps.
From CaTTExp.Facts Require Import PieceFillers PlanarMapValues PlanarImageRows PlanarImageFunctor
  AssignmentSemanticDiagram PlanarDiagramExtension PlanarSemanticAction PlanarStructureMaps PlanarStructureCorollaSeeds
  PlanarUniformAction SemanticTemplateValues TypedEqualityTowers
  TypedPlanarStructureMap.
From CaTTExp.Facts Require Export SemanticTemplateDefinitions.
Import ListNotations.

Section Transport.
Context (Γ : list ty) (E : look) (T U : tree) (ambient : planar (tyat Γ) T) (target : planar E U).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell).
Local Abbreviation target_distinct := (Permutation_NoDup (Permutation_sym names') distinct').
Local Abbreviation maps_of := (planar_structure_map D E T U ambient target target_distinct rho).
Local Abbreviation mapped := (structure_map_maps D E T U ambient target target_distinct rho).
Local Abbreviation acted := (structure_map_pieces D E T U ambient target target_distinct rho).
Local Abbreviation source_cut := (connected_piece_cells D T ambient).
Local Abbreviation target_cut := (connected_piece_cells E U target).

Theorem certified_map_applies_to_selected_template :
  planar_assignment D E xs ys rho v ->
  exists F : maps_of,
    extends_planar_diagram D E T U ambient target target_distinct rho
      (assignment_diagram_rows D rho v) F /\
    forall A z, semantic_template_value Γ T ambient A z ->
    exists w, semantic_template_transport Γ E T U ambient target ys names' distinct' rho F A z w /\ Permutation w (flat_map (image v) z).
Proof.
  intro assignment.
  destruct (certified_assignment_induces_unique_map D E T U ambient target xs ys names names'
    (seq_NoDup _ _) distinct' rho v assignment) as (F & extends_F & _ & map_read & piece_read).
  exists F. split; [exact extends_F|]. intros A z selected.
  destruct selected as
    [ins out f unique
    |g B l r C cut bound a b x chosen
    |g X declared object
    |h B l r C cut g bound n x y values equal].
  - destruct (structure_map_maps_total D E T U ambient target target_distinct rho F ins out f) as (h & mapped_f).
    exists (planar_map_chain E U (map rho ins) (rho out) h). split.
    + now apply transport_template_map.
    + rewrite (Logic.proj1 (map_read _ _ _ _) mapped_f). reflexivity.
  - destruct (certified_planar_uniform_action D E T U ambient target xs ys names names'
      (seq_NoDup _ _) distinct' rho v assignment C cut)
      as (V & cut' & inputs & output & _ & all_gaps).
    destruct (all_gaps g bound) as (bound' & all_cells).
    destruct (all_cells _ x) as (y & action & _).
    exists (PlanarRowReadout.kernel_top E U V target cut' g bound' _ y). split.
    + eapply transport_template_filler; [exact chosen|now repeat split|now apply piece_read].
    + exact (action (Datatypes.S (levels B)) false).
  - destruct (structure_map_objects D E T U ambient target target_distinct rho F X
      (Permutation_in _ (Permutation_sym names) declared) object) as (declared' & object').
    apply (Permutation_in _ names') in declared'.
    pose proof (planar_declared_object_edge D T xs X ambient names (seq_NoDup _ _) declared object) as cut.
    pose proof (planar_declared_object_edge E U ys (rho X) target names' distinct' declared' object') as cut'.
    exists []. split; [|reflexivity].
    apply (transport_template_object_identity Γ E T U ambient target ys names' distinct' rho F g X cut cut' declared object).
    apply structure_map_edges.
  - rewrite TypedEqualityTowers.piece_identity_top.
    destruct (certified_planar_uniform_action D E T U ambient target xs ys names names'
      (seq_NoDup _ _) distinct' rho v assignment C cut)
      as (V & cut' & inputs & output & _ & all_gaps).
    destruct (all_gaps g bound) as (bound' & all_cells).
    destruct (all_cells n x) as (w & action & _).
    exists []. split; [|reflexivity].
    eapply (transport_template_piece_identity Γ E T U ambient target ys names' distinct' rho F h B l r g C V cut cut' bound bound' n x y w values equal).
    + now repeat split.
    + apply (rel_identities (structure_map_pieces_strict D E T U ambient target target_distinct rho F C V cut cut'
        inputs output g bound bound')). now apply piece_read.
Qed.
Theorem semantic_template_transport_selects_source F A z w :
  semantic_template_transport Γ E T U ambient target ys names' distinct' rho F A z w -> semantic_template_value Γ T ambient A z.
Proof.
  intros selected. destruct selected.
  - now apply template_map.
  - eapply template_filler; eassumption.
  - now apply template_object_identity.
  - rewrite <- (TypedEqualityTowers.piece_identity_top Γ T S ambient cut g bound n x).
    eapply template_piece_identity; eassumption.
Qed.

Theorem semantic_template_transport_reads_assignment F A z w :
  planar_assignment D E xs ys rho v ->
  extends_planar_diagram D E T U ambient target target_distinct rho (assignment_diagram_rows D rho v) F ->
  semantic_template_transport Γ E T U ambient target ys names' distinct' rho F A z w ->
  Permutation w (flat_map (image v) z).
Proof.
  intros assignment extends_F selected.
  destruct (certified_assignment_induces_unique_map D E T U ambient target xs ys names names'
    (seq_NoDup _ _) distinct' rho v assignment) as (G & _ & compare & map_read & piece_read).
  destruct (compare F extends_F) as [map_equal piece_equal].
  destruct selected as [ins out f h unique action
    |B l r g S V cut cut' bound bound' left right x y chosen (known & inputs & output) action
    |g X cut cut' declared object action
    |h B l r g S V cut cut' bound bound' n x right y values same cut_image action].
  - destruct (structure_map_maps_total D E T U ambient target target_distinct rho G ins out f)
      as (result & evaluated).
    transitivity (planar_map_chain E U (map rho ins) (rho out) result).
    + symmetry. apply (Logic.proj1 (planar_map_chain_equal E U ys names' distinct' _ _ _ _)).
      exact (map_equal _ _ _ _ _ evaluated action).
    + rewrite (Logic.proj1 (map_read _ _ _ _) evaluated). reflexivity.
  - destruct (rel_total (structure_map_pieces_strict D E T U ambient target target_distinct rho G
      S V cut cut' inputs output g bound bound') _ x) as (result & evaluated).
    transitivity (PlanarRowReadout.kernel_top E U V target cut' g bound' _ result).
    + symmetry. change (Permutation
        (semantic_piece_row E U V target cut' g bound' _ result (Datatypes.S (levels B)) false)
        (semantic_piece_row E U V target cut' g bound' _ y (Datatypes.S (levels B)) false)).
      apply semantic_rows_respect_piece_equal.
      exact (piece_equal _ _ _ _ _ _ _ _ _ _ _ inputs output evaluated action).
    + exact ((Logic.proj1 (piece_read _ _ _ _ _ _ _ _ _ _) evaluated) (Datatypes.S (levels B)) false).
  - reflexivity.
  - reflexivity.
Qed.
End Transport.
