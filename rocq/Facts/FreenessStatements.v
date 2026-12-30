(* The intrinsic extension property and substitution on represented values. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import AssignmentSemanticDiagram ContractedSemanticValues NestedSemanticValueDefinitions PlanarDiagramExtension
  PlanarImageFunctor PlanarMapSubstitution PlanarSemanticAction PlanarSemanticDiagram
  PlanarStructureCorollaSeeds PlanarStructureMaps RepresentedSubstitution RepresentedValueRows ValueImageSubstitution.

(* The unary trees in this statement include the globular presentations. *)
Definition planar_diagram_extension_property : Prop :=
  forall D E T U (ambient : planar D T) (target : planar E U)
    xs ys, Permutation (tree_vars T) xs ->
    forall (names' : Permutation (tree_vars U) ys),
    NoDup xs -> forall (distinct' : NoDup ys) rho rows,
    planar_semantic_diagram D E xs ys U target rho rows ->
    let target_distinct := Permutation_NoDup (Permutation_sym names') distinct' in
    exists F : planar_structure_map D E T U ambient target target_distinct rho,
      extends_planar_diagram D E T U ambient target target_distinct rho rows F /\
      forall G, extends_planar_diagram D E T U ambient target target_distinct rho rows G ->
        diagram_structure_maps_equal D E T U ambient target ys names' distinct' rho F G.

(* The same extension acts on every row of recursively evaluated values,
   including the carriers of identities. *)
Definition recursive_substitution_property : Prop :=
  forall Σ Θ Γ s T U (ambient : planar (tyat Θ) T) (target : planar (tyat Γ) U),
    let D := tyat Θ in
    let E := tyat Γ in
    let xs := seq 0 (length Θ) in
    let ys := seq 0 (length Γ) in
    Permutation (tree_vars T) xs ->
    forall (names' : Permutation (tree_vars U) ys),
    definitions_ok Σ -> derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
    let distinct' := seq_NoDup (length Γ) 0 in
    let target_distinct := Permutation_NoDup (Permutation_sym names') distinct' in
    let rho := coherence_object_images s in
    exists v (F : planar_structure_map D E T U ambient target target_distinct rho),
      (forall c, In c xs -> assigned_value_of E ys (at_ s c) (v c)) /\
      planar_assignment D E xs ys rho v /\
      (let extends := extends_planar_diagram D E T U ambient target target_distinct rho
          (assignment_diagram_rows D rho v) in
        extends F /\
        (forall G, extends G ->
          diagram_structure_maps_equal D E T U ambient target ys names' distinct' rho F G)) /\
      (forall ins out x y,
        structure_map_maps D E T U ambient target target_distinct rho F ins out x y <->
        planar_map_action D E T U rho v ins out x y) /\
      (forall S V cut cut' g bound bound' n x y,
        structure_map_pieces D E T U ambient target target_distinct rho F
          S V cut cut' g bound bound' n x y <->
        planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y) /\
      represents_substitution_totally_on_objects Θ Γ s U target /\
      represents_substitution_totally_on_maps Σ Θ Γ s T U ambient target names' F /\
      represents_substitution_totally_on_directed Σ Θ Γ s T U ambient target names' F /\
      represents_substitution_totally_on_equality_pieces Σ Θ Γ s T U ambient target names' F /\
      represents_substitution_totally_on_equality_terms Σ Θ Γ s T U ambient target names' F /\
      (forall t A, derivable Σ (j_tm Θ t A) -> operation_free t ->
        (exists z V rows, nested_semantic_value_at_rows Θ T ambient t z V rows) /\
        (exists w W rows, nested_semantic_value_at_rows Γ U target (sub (at_ s) t) w W rows) /\
        (forall z V rows w W image_rows,
          nested_semantic_value_at_rows Θ T ambient t z V rows ->
          nested_semantic_value_at_rows Γ U target (sub (at_ s) t) w W image_rows ->
          Permutation (flat_map (image v) z) w /\
          forall i side, Permutation (flat_map (image v) (rows i side)) (image_rows i side))).

(* The compact presentation lists exactly the surviving declarations. The
   recursive result and its typed representative share the cut and every row. *)
Definition contracted_nested_value_property : Prop :=
  forall Σ Θ st t A,
    definitions_ok Σ -> Forall operation_free_ty Θ -> ct Θ st ->
    derivable Σ (j_tm Θ t A) -> operation_free t ->
    exists Γ u B rho T (ambient : planar (tyat Γ) T) z V rows raw
      (represented : represented_term_value Γ T ambient u B raw),
      Permutation (tree_vars T) (seq 0 (length Γ)) /\
      Permutation (map rho (seq 0 (length Γ))) (rest st) /\
      (forall i, i < length Γ -> now Θ st (rho i) = ren_ty rho (tyat Γ i)) /\
      sub (kappa st) t = ren rho u /\
      sub_ty (kappa st) A = ren_ty rho B /\
      derivable Σ (j_tm Γ u B) /\
      nested_semantic_value_at_rows Γ T ambient u z V rows /\
      represented_value_cut Γ T ambient u B raw represented V /\
      represented_value_rows Γ T ambient u B raw represented rows /\ Permutation z raw.
