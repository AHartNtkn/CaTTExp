(* The intrinsic map induced by a diagram has the prescribed generators. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms PlanarPieces PlanarMaps NuStrictMaps.
From CaTTExp.Facts Require Import PlanarImageFunctor PlanarMapValues PlanarSemanticAction PlanarSemanticDiagram
  PlanarDeclarationRows PlanarStructureMaps PlanarStructureCorollaSeeds PlanarStructureMapExistence PlanarStructureUniqueness.
Import ListNotations.

Section Diagram.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U)
  (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys)
  (rho : nat -> nat) (rows : nat -> nat -> bool -> list gcell)
  (diagram : planar_semantic_diagram D E xs ys U target rho rows).
Local Lemma pasted_source : pasting D xs.
Proof. exists T. now split. Qed.
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').
Local Abbreviation v := (diagram_top D rows).
Local Abbreviation certified := (semantic_diagram_certifies_assignment D E xs ys U target rho rows
  pasted_source names' distinct' diagram).

Definition diagram_structure_map :=
  certified_planar_structure_map D E T U ambient target xs ys names names' distinct distinct' rho v certified.

Theorem diagram_structure_map_extends :
  extends_planar_diagram D E T U ambient target en rho rows diagram_structure_map.
Proof.
  constructor.
  - intros c ins out f h occurs type generator acted.
    change (planar_map_action D E T U rho v ins out f h) in acted.
    unfold planar_map_action in acted. rewrite generator in acted.
    cbn [flat_map] in acted. rewrite app_nil_r in acted.
    assert (declared : In c xs) by exact (Permutation_in c names occurs).
    rewrite (semantic_diagram_generator_value D E xs ys U target rho rows diagram
      pasted_source names' distinct' c ins out declared) in acted by now rewrite type.
    unfold diagram_top in acted. now rewrite type in acted.
  - intros S V cut cut' g bound bound' n x y c profile out occurs base directed positive degree canonical acted.
    subst n.
    change (planar_piece_action D E T U S V ambient target cut cut' g bound bound' v _ x y) in acted.
    intros i side.
    transitivity (flat_map (image v) (declaration_rows (D c) c (tree_inputs S) i side)).
    + etransitivity; [apply acted|]. now apply Permutation_flat_map.
    + symmetry. apply (semantic_diagram_declaration_rows D E xs ys U target rho rows diagram
        pasted_source names' distinct' c (tree_inputs S) (root S));
        [exact (Permutation_in c names occurs)|exact base|exact directed].
Qed.

Theorem planar_diagram_extension_exists :
  exists F : planar_structure_map D E T U ambient target en rho,
    extends_planar_diagram D E T U ambient target en rho rows F.
Proof. exists diagram_structure_map. exact diagram_structure_map_extends. Qed.

(* Pointwise equality of the ordered maps and the aligned piece actions. *)
Definition diagram_structure_maps_equal
    (F G : planar_structure_map D E T U ambient target en rho) : Prop :=
  (forall ins out f h k,
    structure_map_maps D E T U ambient target en rho F ins out f h ->
    structure_map_maps D E T U ambient target en rho G ins out f k ->
    planar_map_equal E U (map rho ins) (rho out) h k) /\
  (forall S V cut cut' g bound bound' n x y z,
    tree_inputs V = map rho (tree_inputs S) -> root V = rho (root S) ->
    structure_map_pieces D E T U ambient target en rho F S V cut cut' g bound bound' n x y ->
    structure_map_pieces D E T U ambient target en rho G S V cut cut' g bound bound' n x z ->
    component_equal y z).

Theorem planar_diagram_extension_unique (F G : planar_structure_map D E T U ambient target en rho) :
  extends_planar_diagram D E T U ambient target en rho rows F ->
  extends_planar_diagram D E T U ambient target en rho rows G ->
  diagram_structure_maps_equal F G.
Proof.
  intros extends_F extends_G.
  pose (dn := Permutation_NoDup (Permutation_sym names) distinct).
  assert (edge_seeds : forall X cut g bound x,
    common_piece_image D E T U ambient target en rho F G (Edge X) cut g bound 0 x).
  { intros X cut g bound x.
    apply (common_image_from_agreement D E T U ambient target en rho F G).
    intros V cut' bound' y z from_F from_G inputs output.
    exact (structure_maps_agree_on_edges D E T U ambient target en rho F G X V cut cut'
      inputs output g bound bound' x y z from_F from_G). }
  assert (corolla_seeds : forall P pivot X ins
    (cut : connected_subtree (Vertex P pivot X (map Edge ins)) T) g bound n x a,
    dc_degree a = n ->
    basis_atom (piece_complex D (Vertex P pivot X (map Edge ins))
      (proj1 (connected_subtree_properties D T _ cut) ambient) g) a (proj1_sig (snd x)) ->
    common_piece_image D E T U ambient target en rho F G (Vertex P pivot X (map Edge ins))
      cut g bound n x).
  { intros P pivot X ins cut g bound n x a degree atom.
    apply (common_image_from_agreement D E T U ambient target en rho F G).
    intros V cut' bound' y z from_F from_G inputs output.
    exact (structure_maps_agree_on_corolla_atoms D E T U ambient target dn en rho rows F G
      extends_F extends_G P pivot X ins cut V cut' inputs output g bound bound' n x y z a
      degree atom from_F from_G). }
  split.
  - exact (planar_structure_maps_agree_on_maps D E T U ambient target dn en rho F G edge_seeds corolla_seeds).
  - intros S V cut cut' g bound bound' n x y z inputs output.
    exact (planar_structure_maps_agree_on_piece_cells D E T U ambient target dn en rho F G
      edge_seeds corolla_seeds S V cut cut' inputs output g bound bound' n x y z).
Qed.

Theorem planar_diagram_extension_exists_unique :
  exists F : planar_structure_map D E T U ambient target en rho,
    extends_planar_diagram D E T U ambient target en rho rows F /\
    forall G, extends_planar_diagram D E T U ambient target en rho rows G ->
      diagram_structure_maps_equal F G.
Proof.
  exists diagram_structure_map. split; [exact diagram_structure_map_extends|].
  intros G extends_G. exact (planar_diagram_extension_unique diagram_structure_map G
    diagram_structure_map_extends extends_G).
Qed.
End Diagram.
