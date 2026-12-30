(* The recursively evaluated cut and rows of a typed value. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps.
From CaTTExp.Facts Require Import AssignmentSemanticDiagram CoherenceValueRenaming ContractedSemanticValues
  ImageAssociativity PlanarImageFunctor PlanarImageRows PlanarMapSubstitution PlanarMapValues PlanarRenamingAssignment
  PlanarSemanticAction PlanarSemanticDiagram PlanarStructureCorollaSeeds PlanarStructureMaps RepresentedValueRows
  SelectedTemplateEndpointRows SemanticTemplateTransport.
Import ListNotations.

(* The readout is indexed by the exact transport witness. *)
Section TransportedRows.
Context (Δ Γ : list ty) (T U : tree)
  (ambient : planar (tyat Δ) T) (target : planar (tyat Γ) U)
  (names : Permutation (tree_vars U) (seq 0 (length Γ))) (rho : nat -> nat).
Local Abbreviation D := (tyat Δ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation distinct := (seq_NoDup _ 0).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names) distinct).
Context (F : planar_structure_map D E T U ambient target en rho).
Local Abbreviation transport := (semantic_template_transport Δ E T U ambient target ys names distinct rho F).

Inductive transported_template_result_rows :
  forall A z w, transport A z w -> tree -> (nat -> bool -> list gcell) -> Prop :=
| transported_map_rows ins out f h unique acted :
    transported_template_result_rows _ _ _
      (transport_template_map Δ E T U ambient target ys names distinct rho F ins out f h unique acted)
      (planar_map_tree h) (point_rows (planar_map_chain E U _ _ h))
| transported_filler_rows B l r g S V cut cut' bound bound' left right x y selected profile acted :
    transported_template_result_rows _ _ _
      (transport_template_filler Δ E T U ambient target ys names distinct rho F B l r g S V cut cut' bound bound'
        left right x y selected profile acted)
      V (semantic_piece_row E U V target cut' g bound' _ y)
| transported_object_identity_rows g X cut cut' declared object acted :
    transported_template_result_rows _ _ _
      (transport_template_object_identity Δ E T U ambient target ys names distinct rho F g X cut cut'
        declared object acted)
      (Edge (rho X)) (point_rows [GE (rho X)])
| transported_piece_identity_rows h B l r g S V cut cut' bound bound' n x right y selected equal profile acted :
    transported_template_result_rows _ _ _
      (transport_template_piece_identity Δ E T U ambient target ys names distinct rho F h B l r g S V cut cut'
        bound bound' n x right y selected equal profile acted)
      V (semantic_piece_row E U V target cut' g bound' _
        (planar_piece_identity E U V target cut' g bound' n y)).
Theorem transported_template_result_rows_exists A z w (transported : transport A z w) :
  exists V rows, transported_template_result_rows A z w transported V rows.
Proof. destruct transported; eexists _, _; constructor. Qed.

End TransportedRows.

Section RepresentedCut.
Context (Γ : list ty) (U : tree) (target : planar (tyat Γ) U).

Inductive represented_value_cut : forall t A z, represented_term_value Γ U target t A z -> tree -> Prop :=
| represented_object_cut X declared object :
    represented_value_cut _ _ _ (represented_object Γ U target X declared object) (Edge X)
| represented_map_cut t ins out f value :
    represented_value_cut _ _ _ (represented_map Γ U target t ins out f value) (planar_map_tree f)
| represented_directed_cut t g B l r S cut bound x profile certified :
    represented_value_cut _ _ _ (represented_directed Γ U target t g B l r S cut bound x profile certified) S
| represented_equality_cut t g B l r S cut bound n x y equal :
    represented_value_cut _ _ _ (represented_equality Γ U target t g B l r S cut bound n x y equal) S.
End RepresentedCut.

Inductive nested_semantic_value_at_rows : forall Γ U, planar (tyat Γ) U ->
    tm -> list gcell -> tree -> (nat -> bool -> list gcell) -> Prop :=
| nested_semantic_variable Γ U target c z V rows
    (represented : represented_term_value Γ U target (var c) (tyat Γ c) z) :
    represented_value_cut Γ U target _ _ z represented V ->
    represented_value_rows Γ U target _ _ z represented rows ->
    nested_semantic_value_at_rows Γ U target (var c) z V rows
(* The selected template supplies the result through its transported rows. *)
| nested_semantic_coherence Γ U target Θ A s st Δ B ρ T ambient z w v
    (names : Permutation (tree_vars U) (seq 0 (length Γ)))
    (F : planar_structure_map (tyat Δ) (tyat Γ) T U ambient target
      (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _)) (fun i => coherence_object_images s (ρ i)))
    V rows :
    ct Θ st -> derivable [] (j_ty Δ B) -> operation_free_ty B ->
    Permutation (tree_vars T) (seq 0 (length Δ)) -> sub_ty (kappa st) A = ren_ty ρ B ->
    (exists undo, forall i, undo (ρ i) = i) -> cell_value_args_complete B ->
    Permutation (map ρ (seq 0 (length Δ))) (rest st) ->
    (forall i, In i (seq 0 (length Δ)) -> now Θ st (ρ i) = ren_ty ρ (tyat Δ i)) ->
    planar_assignment (now Θ st) (tyat Γ) (rest st) (seq 0 (length Γ)) (coherence_object_images s) v ->
    extends_planar_diagram (tyat Δ) (tyat Γ) T U ambient target
      (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _)) (fun i => coherence_object_images s (ρ i))
      (assignment_diagram_rows (tyat Δ) (fun i => coherence_object_images s (ρ i))
        (compose_image_assignment v (planar_renaming_values (tyat Δ) ρ))) F ->
    forall (transported : semantic_template_transport Δ (tyat Γ) T U ambient target (seq 0 (length Γ))
      names (seq_NoDup _ _) (fun i => coherence_object_images s (ρ i)) F B z w),
    transported_template_result_rows Δ Γ T U ambient target names (fun i => coherence_object_images s (ρ i))
      F B z w transported V rows ->
    (forall c, In c (rest st) ->
      exists argument W argument_rows,
        nested_semantic_value_at_rows Γ U target (at_ s c) argument W argument_rows /\
        forall i side, Permutation (argument_rows i side)
          (assignment_diagram_rows (now Θ st) (coherence_object_images s) v c i side)) ->
    (forall k g C l r, B = cell k g C l r -> forall left right,
      selected_transport_endpoints Δ (tyat Γ) T U ambient target (seq 0 (length Γ)) names (seq_NoDup _ _)
        (fun i => coherence_object_images s (ρ i)) F B z w transported l r C left right ->
      (exists a W a_rows, nested_semantic_value_at_rows Δ T ambient l a W a_rows /\
        forall i side, Permutation (a_rows i side) (left i side)) /\
      (exists b W b_rows, nested_semantic_value_at_rows Δ T ambient r b W b_rows /\
        forall i side, Permutation (b_rows i side) (right i side))) ->
    nested_semantic_value_at_rows Γ U target (coh Θ A s) w V rows.

Definition nested_semantic_value Γ U target t z : Prop :=
  exists V rows, nested_semantic_value_at_rows Γ U target t z V rows.
