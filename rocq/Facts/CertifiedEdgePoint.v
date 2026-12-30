From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces PlanarMaps SlotPlugging SlotAtoms SlotPointUnits.
From CaTTExp.Facts Require Import GeneratorGapUniqueness PlanarMapValues PlanarImageFunctor
  PlanarSemanticAction PlanarUniformAction CertifiedPointPlug.
Import ListNotations.

Theorem planar_edge_represents_any_point D T X (ambient : planar D T)
    (cut : connected_subtree (Edge X) T) g bound
    (x : connected_piece_cells D T ambient (Edge X) cut g bound 0) :
  map_represents_piece_point D T (Edge X) ambient cut g bound (planar_edge_map D T X cut) x.
Proof.
  destruct (piece_zero_cell_basis D (Edge X) _ g bound x) as ([] & _ & rows).
  destruct x as [[] values]. unfold map_represents_piece_point, piece_point_chain.
  cbn [fst snd] in *. rewrite rows. reflexivity.
Qed.

Theorem certified_edge_point_action D E T U
    (ambient : planar D T) (target : planar E U)
    xs ys (names : Permutation (tree_vars T) xs) rho v (certified : planar_assignment D E xs ys rho v)
    X (cut : connected_subtree (Edge X) T) (cut' : connected_subtree (Edge (rho X)) U)
    g bound bound'
    (x : connected_piece_cells D T ambient (Edge X) cut g bound 0)
    (y : connected_piece_cells E U target (Edge (rho X)) cut' g bound' 0) :
  planar_piece_action D E T U (Edge X) (Edge (rho X)) ambient target cut cut' g bound bound' v 0 x y.
Proof.
  apply (proj1 (planar_map_action_iff_piece_point_action D E T U (Edge X) (Edge (rho X))
    ambient target cut cut' rho v eq_refl eq_refl g bound bound'
    (planar_edge_map D T X cut) (planar_edge_map E U (rho X) cut') x y
    (planar_edge_represents_any_point D T X ambient cut g bound x)
    (planar_edge_represents_any_point E U (rho X) target cut' g bound' y))).
  apply (certified_map_action_edge D E T U xs ys rho v certified X).
  - apply (Permutation_in _ names), (proj2 (connected_subtree_properties D T (Edge X) cut)).
    now left.
  - exact (planar_root D _ (proj1 (connected_subtree_properties D T (Edge X) cut) ambient)).
Qed.

Theorem connected_map_plug_edge_right_unit D T S X (ambient : planar D T)
    (cut : connected_subtree S T) (edge : connected_subtree (Edge X) T)
    xs (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
    (slot : slot_context (Edge X) S S)
    (f h : planar_map D T (tree_inputs S) (root S)) :
  planar_maps_glue D T (Edge X) S S slot f (planar_edge_map D T X edge) h ->
  planar_map_equal D T (tree_inputs S) (root S) h f.
Proof.
  intro plugged. set (bound := Nat.le_0_l (length (tree_inputs S))).
  set (edge_bound := Nat.le_0_l (length (tree_inputs (Edge X)))).
  destruct (semantic_map_as_piece_point D T S ambient cut xs names distinct 0 bound f)
    as (p & from_map).
  pose (unit := edge_piece_unit D X (proj1 (connected_subtree_properties D T (Edge X) edge) ambient) 0 edge_bound).
  pose proof (proj2 (map_represents_connected_point_plug D T (Edge X) S S ambient edge cut cut
    xs names distinct 0 0 0 edge_bound bound bound p unit slot f (planar_edge_map D T X edge) h
    (eq_sym from_map) (planar_edge_represents_any_point D T X ambient edge 0 edge_bound unit)) plugged) as from_plug.
  apply (proj2 (planar_map_chain_equal D T xs names distinct _ _ h f)).
  unfold map_represents_piece_point in from_plug. rewrite from_plug, <- from_map.
  apply (proj1 (piece_point_chain_equal D T S ambient cut xs names distinct 0 bound _ _)).
  apply plug_edge_point_right_unit.
Qed.

Theorem connected_map_plug_edge_left_unit D T S (ambient : planar D T)
    (cut : connected_subtree S T) (edge : connected_subtree (Edge (root S)) T)
    xs (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
    (slot : slot_context S (Edge (root S)) S)
    (f h : planar_map D T (tree_inputs S) (root S)) :
  planar_maps_glue D T S (Edge (root S)) S slot (planar_edge_map D T (root S) edge) f h ->
  planar_map_equal D T (tree_inputs S) (root S) h f.
Proof.
  intro plugged. set (bound := Nat.le_0_l (length (tree_inputs S))).
  set (edge_bound := Nat.le_0_l (length (tree_inputs (Edge (root S))))).
  destruct (semantic_map_as_piece_point D T S ambient cut xs names distinct 0 bound f)
    as (p & from_map).
  pose (unit := edge_piece_unit D (root S)
    (proj1 (connected_subtree_properties D T (Edge (root S)) edge) ambient) 0 edge_bound).
  pose proof (proj2 (map_represents_connected_point_plug D T S (Edge (root S)) S ambient cut edge cut
    xs names distinct 0 0 0 bound edge_bound bound unit p slot (planar_edge_map D T (root S) edge) f h
    (planar_edge_represents_any_point D T (root S) ambient edge 0 edge_bound unit) (eq_sym from_map)) plugged) as from_plug.
  apply (proj2 (planar_map_chain_equal D T xs names distinct _ _ h f)).
  unfold map_represents_piece_point in from_plug. rewrite from_plug, <- from_map.
  apply (proj1 (piece_point_chain_equal D T S ambient cut xs names distinct 0 bound _ _)).
  apply plug_edge_point_left_unit.
Qed.
