(* Kernel recognition of the faces of the ordered tensor of full vertex tables. *)
From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces.
From CaTTExp.Facts Require Import GeneratorGapUniqueness
  TopDegreeFillers TotalPieceTables.
Import ListNotations.

Local Lemma no_fixed_shapes_component D T (typed : planar D T) g :
  gap_fixed T g = [] -> inhabited (piece_components D T typed g).
Proof.
  unfold piece_components.
  generalize (gap_fixed_typed D T g typed).
  generalize (gap_fixed T g).
  intros vertices shape empty. subst vertices. exact (inhabits tt).
Qed.

Theorem total_tensor_faces_the_cell D T (ambient : planar D T)
    (connected : connected_subtree T T) xs
    (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
    g (valid_gap : g <= length (tree_inputs T)) n
    (all_shapes_in_gap : gap_fixed T g = []) :
  let typed := proj1 (connected_subtree_properties D T T connected) ambient in
  let K := piece_complex D T typed g in
  fold_right (fun V i => vertex_globe_height V + i) 0 (gap_factors T g) = S n ->
  boundary_separates_degree K (S n) ->
  exists data : vertex_tables (vertex_complexes D (gap_factors T g) (gap_factors_typed D T g typed)),
    exists (grade : vertex_tables_degree _ data = S n)
      (w : connected_piece_cells D T ambient T connected g valid_gap (S n)),
    proj1_sig (snd w) = proj1_sig (tensor_vertex_tables _ data) /\
    let chain_of := piece_basis_chain D T typed g (fst w) in
    let source := nu_face K (S n) n false (snd w) in
    let target := nu_face K (S n) n true (snd w) in
    forall A t u,
      base_of (view A) = Some (map var (tree_inputs T), var (root T)) ->
      levels A = n ->
      value_of D xs t (chain_of (proj1_sig source n false)) ->
      value_of D xs u (chain_of (proj1_sig target n false)) ->
      the_cell D xs (cell To g A t u) (chain_of (proj1_sig (snd w) (S n) false)).
Proof.
  cbv zeta. intros dimension separates.
  set (typed := proj1 (connected_subtree_properties D T T connected) ambient).
  pose proof (Permutation_NoDup (Permutation_sym names) distinct) as tree_distinct.
  destruct (piece_total_tensor D T typed g tree_distinct) as [data degree].
  rewrite dimension in degree.
  destruct (no_fixed_shapes_component D T typed g all_shapes_in_gap) as [component].
  set (value := tensor_vertex_tables _ data).
  assert (valid : nu_cell (piece_complex D T typed g) (S n) (proj1_sig value)).
  { rewrite <- degree. exact (proj2_sig value). }
  set (w := ((component, exist _ (proj1_sig value) valid) :
    connected_piece_cells D T ambient T connected g valid_gap (S n))).
  exists data, degree, w. split; [reflexivity|].
  now apply (separated_piece_faces_the_cell D T T ambient connected xs names distinct g valid_gap n w).
Qed.
