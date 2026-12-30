From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex PlanarPieces PlanarMaps SlotGeometry
  SlotLabels SlotAtoms SlotAtomLabels.
Import ListNotations.

Local Lemma projected_labels {A B} (P : B -> A -> Prop) vs labels :
  Forall2 P labels vs -> map snd (combine vs labels) = labels.
Proof. induction 1; cbn; congruence. Qed.

Lemma piece_point_active_labels_read D T typed g bound
    (x : piece_cells D T typed g bound 0) a :
  NoDup (tree_vars T) -> proj1_sig (snd x) 0 false = [a] ->
  map (fun V => piece_labels_at_root D T typed g bound x (root V)) (gap_factors T g) =
    piece_basis_names D T typed g a.
Proof.
  intros distinct top.
  pose proof (piece_point_labels_read D T typed g bound x distinct) as read.
  unfold piece_point_labels in read. rewrite top in read.
  rewrite !map_app, (piece_point_fixed_labels_read D T typed g bound x distinct) in read.
  rewrite (projected_labels _ _ _ (fixed_basis_names_spec D _ _ (fst x))) in read.
  unfold piece_basis_names in read |- *.
  rewrite (projected_labels _ _ _ (tensor_basis_names_spec D _ _ a)) in read.
  now apply app_inv_head in read.
Qed.

Local Lemma tensor_point_names D vs typed labels selected :
  tensor_basis_names D vs typed (proj1_sig (zero_tensor_from_labels D vs typed labels selected)) =
    map (fun V => labels (root V)) vs.
Proof.
  revert typed selected. induction vs as [|V rest IH]; intros typed selected; [reflexivity|].
  cbn [tensor_basis_names zero_tensor_from_labels proj1_sig fst snd map].
  rewrite IH. destruct V; [pose proof (Forall_inv typed); contradiction|].
  now destruct (Forall_inv selected).
Qed.

Theorem piece_point_from_labels_eta D T typed g bound labels active fixed
    (x : piece_cells D T typed g bound 0) :
  NoDup (tree_vars T) ->
  (forall V, In V (gap_fixed T g ++ gap_factors T g) ->
    labels (root V) = piece_labels_at_root D T typed g bound x (root V)) ->
  piece_cell_equal D T typed g bound 0
    (piece_point_from_labels D T typed g bound labels active fixed) x.
Proof.
  intros distinct chosen. apply piece_zero_cell_equal_iff. split.
  - apply fixed_basis_labels_roundtrip.
    rewrite <- (piece_point_fixed_labels_read D T typed g bound x distinct).
    apply map_ext_in. intros V inside. apply chosen, in_or_app. now left.
  - destruct (piece_zero_cell_basis D T typed g bound x) as (a & _ & rows).
    rewrite rows. unfold piece_point_from_labels. cbv zeta.
    rewrite piece_zero_cell_top. f_equal.
    apply tensor_basis_names_inj. rewrite tensor_point_names.
    pose proof (piece_point_active_labels_read D T typed g bound x a distinct (rows false)) as active_read.
    unfold piece_basis_names in active_read. rewrite <- active_read.
    apply map_ext_in. intros V inside. apply chosen, in_or_app. now right.
Qed.

Theorem edge_points_unique D X typed g bound (x y : piece_cells D (Edge X) typed g bound 0) :
  piece_cell_equal D (Edge X) typed g bound 0 x y.
Proof.
  apply piece_zero_cell_equal_iff.
  destruct (piece_zero_cell_basis D (Edge X) typed g bound x) as ([] & _ & left).
  destruct (piece_zero_cell_basis D (Edge X) typed g bound y) as ([] & _ & right).
  destruct x as [[] x], y as [[] y]. cbn [fst] in *. split; [reflexivity|].
  now rewrite left, right.
Qed.

Theorem plug_edge_point_right_unit D T X typed edge_typed g bound h edge_bound
    (x : piece_cells D T typed g bound 0) (y : piece_cells D (Edge X) edge_typed h edge_bound 0)
    (plug : slot_plug (Edge X) T T) (distinct : NoDup (tree_vars T))
    (edge_distinct : NoDup (tree_vars (Edge X))) :
  piece_cell_equal D T typed g bound 0
    (plug_piece_points D (Edge X) T T edge_typed typed typed h g g edge_bound bound bound
      x y plug distinct edge_distinct distinct) x.
Proof.
  unfold plug_piece_points, plug_points_from_labels. cbv zeta.
  apply piece_point_from_labels_eta; [exact distinct|].
  intros V _. reflexivity.
Qed.

Local Lemma chosen_vertex_slot_root T g V :
  In V (gap_fixed T g ++ gap_factors T g) -> In (root V) (slot_roots (slot_word T)).
Proof.
  intro chosen.
  apply (Permutation_in _ (Permutation_sym (slot_roots_exact T))), in_map.
  apply (Permutation_in _ (word_vertices_exact T)).
  apply in_app_or in chosen as [fixed|active].
  - apply gap_fixed_spec in fixed as (i & appears & _). now apply (gap_vertex_word T i).
  - apply gap_factors_spec in active as [appears _]. now apply (gap_vertex_word T g).
Qed.

Theorem plug_edge_point_left_unit D T typed edge_typed g bound h edge_bound
    (x : piece_cells D (Edge (root T)) edge_typed h edge_bound 0)
    (y : piece_cells D T typed g bound 0)
    (plug : slot_plug T (Edge (root T)) T) (distinct : NoDup (tree_vars T))
    (edge_distinct : NoDup (tree_vars (Edge (root T)))) :
  piece_cell_equal D T typed g bound 0
    (plug_piece_points D T (Edge (root T)) T typed edge_typed typed g h g bound edge_bound bound
      x y plug edge_distinct distinct distinct) y.
Proof.
  unfold plug_piece_points, plug_points_from_labels. cbv zeta.
  apply piece_point_from_labels_eta; [exact distinct|].
  intros V needed.
  pose proof (chosen_vertex_slot_root T g V needed) as present.
  unfold plug_word_labels.
  assert (found : existsb (Nat.eqb (root V)) (slot_roots (slot_word T)) = true).
  { apply existsb_exists. exists (root V). now rewrite Nat.eqb_refl. }
  now rewrite found.
Qed.
