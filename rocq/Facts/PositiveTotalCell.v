(* A positive full tensor determines a valid total gap. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import GeneratorGapUniqueness TopDegreeFillers TotalPieceTables
  PieceTopIncidence SimultaneousWhiskCoherence TotalCellCoherence.
Import ListNotations.

Local Lemma word_vertex_gap_bound word off g V :
  In (g,V) (vertices_with_gaps off word) ->
  off <= g <= off + length (word_inputs word).
Proof.
  revert off. induction word as [|[X|W] word IH]; intros off inside.
  - contradiction.
  - specialize (IH (S off) inside). cbn [word_inputs flat_map app length]. lia.
  - cbn [vertices_with_gaps] in inside.
    destruct inside as [equal|later].
    + inversion equal. lia.
    + specialize (IH off later). exact IH.
Qed.

Theorem positive_total_gap_bound T g n :
  vertices_height (gap_factors T g) = S n ->
  g <= length (tree_inputs T).
Proof.
  intro degree. destruct (gap_factors T g) as [|V rest] eqn:factors; [discriminate|].
  assert (present : In V (gap_factors T g)) by (rewrite factors; now left).
  apply gap_factors_spec in present as [site _].
  unfold gap_vertices in site.
  pose proof (word_vertex_gap_bound (input_word T) 0 g V site) as [_ bound].
  now rewrite word_inputs_exact in bound.
Qed.

Theorem positive_total_gap_unique T g h n :
  vertices_height (gap_factors T g) = S n ->
  gap_fixed T h = [] -> g = h.
Proof.
  intros degree empty.
  destruct (gap_factors T g) as [|V rest] eqn:factors; [discriminate|].
  assert (present : In V (gap_factors T g)) by (rewrite factors; now left).
  apply gap_factors_spec in present as [site shaped].
  destruct (Nat.eq_dec g h) as [same|different]; [exact same|].
  exfalso. assert (fixed : In V (gap_fixed T h)).
  { apply gap_fixed_spec. now exists g. }
  now rewrite empty in fixed.
Qed.

Local Lemma shapeless_gap_vertices T :
  shapeless T <->
  forall g V, In (g, V) (gap_vertices T) -> has_shape V = false.
Proof.
  split.
  - intros no_shapes g V present. apply no_shapes.
    apply (Permutation_in V (word_vertices_exact T)).
    now apply (gap_vertex_word T g).
  - intros no_shapes V present.
    apply (Permutation_in V (Permutation_sym (word_vertices_exact T))) in present.
    rewrite <- (gap_vertices_exact 0) in present.
    apply in_map_iff in present as ([g U] & equal & site).
    cbn [snd] in equal. subst U. exact (no_shapes g V site).
Qed.

Local Lemma shaped_vertex_in_word T :
  shapeless T \/ exists g V, In (g, V) (gap_vertices T) /\ has_shape V = true.
Proof.
  destruct (filter (fun entry => has_shape (snd entry)) (gap_vertices T))
    as [|[g V] rest] eqn:shapes.
  - left. apply shapeless_gap_vertices. intros h U present.
    destruct (has_shape U) eqn:shape; [|reflexivity].
    exfalso.
    assert (listed : In (h, U) (filter (fun entry => has_shape (snd entry)) (gap_vertices T))).
    { apply filter_In. exact (conj present shape). }
    now rewrite shapes in listed.
  - right. exists g, V.
    assert (listed : In (g, V) (filter (fun entry => has_shape (snd entry)) (gap_vertices T))).
    { rewrite shapes. now left. }
    now apply filter_In in listed.
Qed.

Local Lemma shape_has_positive_height V :
  has_shape V = true -> 0 < vertex_globe_height V.
Proof.
  destruct V as [X|[a [|[Q b] rest]] g Y Ts]; try discriminate.
  intros _. cbn [vertex_globe_height globe_height].
  eapply Nat.lt_le_trans; [apply Nat.lt_0_succ|apply Nat.le_max_l].
Qed.

Local Lemma vertex_height_le_sum V vertices :
  In V vertices -> vertex_globe_height V <= vertices_height vertices.
Proof.
  induction vertices as [|U rest IH]; [contradiction|].
  intros [<-|present]; cbn [vertices_height fold_right].
  - lia.
  - specialize (IH present). unfold vertices_height in IH. lia.
Qed.

Lemma shaped_total_gap_dimension T g :
  ~ shapeless T -> gap_fixed T g = [] ->
  vertices_height (gap_factors T g) = S (Nat.pred (vertices_height (gap_factors T g))).
Proof.
  intros has_shapes together.
  destruct (shaped_vertex_in_word T) as [none|[h [V [present shape]]]].
  - contradiction.
  - pose proof (proj1 (total_gap_spec T g) together h V present shape) as ->.
    assert (factor : In V (gap_factors T g)) by (apply gap_factors_spec; now split).
    pose proof (vertex_height_le_sum V (gap_factors T g) factor).
    pose proof (shape_has_positive_height V shape). lia.
Qed.

(* The input word determines whether there is a multimap, a positive total
   cell in a unique gap, or no total cell. *)
Theorem total_cell_classification T :
  shapeless T \/
  (exists g n, ~ shapeless T /\ gap_fixed T g = [] /\
    vertices_height (gap_factors T g) = S n /\ g <= length (tree_inputs T) /\
    forall h, gap_fixed T h = [] -> h = g) \/
  (~ shapeless T /\ forall g, gap_fixed T g <> []).
Proof.
  destruct (shaped_vertex_in_word T) as [none|[g [V [site shape]]]].
  - now left.
  - assert (has_shapes : ~ shapeless T).
    { intros none. pose proof (proj1 (shapeless_gap_vertices T) none g V site). congruence. }
    destruct (gap_fixed T g) as [|U rest] eqn:together.
    + right. left.
      pose proof (shaped_total_gap_dimension T g has_shapes together) as dimension.
      exists g, (Nat.pred (vertices_height (gap_factors T g))).
      repeat split; try assumption.
      * exact (positive_total_gap_bound T g _ dimension).
      * intros h other. symmetry. exact (positive_total_gap_unique T g h _ dimension other).
    + right. right. split; [exact has_shapes|].
      intros h empty. pose proof (proj1 (total_gap_spec T h) empty g V site shape) as ->.
      congruence.
Qed.

Local Lemma total_piece_component D T (typed : planar D T) g :
  gap_fixed T g = [] -> inhabited (piece_components D T typed g).
Proof.
  unfold piece_components.
  generalize (gap_fixed_typed D T g typed).
  generalize (gap_fixed T g).
  intros vertices shape empty. subst vertices. exact (inhabits tt).
Qed.

(* Both the self cut and the bound on the gap follow from the tree and
   its positive full dimension. *)
Theorem positive_total_cell_the_cell D T (ambient : planar D T) xs
    (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
    g (has_shapes : ~ shapeless T) (all_shapes_in_gap : gap_fixed T g = []) :
  let n := Nat.pred (vertices_height (gap_factors T g)) in
  let dimension := shaped_total_gap_dimension T g has_shapes all_shapes_in_gap in
  let connected := connected_at_root T T (SimultaneousWhiskCoherence.rooted_cut_reflexive T) in
  let typed := proj1 (connected_subtree_properties D T T connected) ambient in
  let K := piece_complex D T typed g in
  let valid_gap := positive_total_gap_bound T g n dimension in
  exists data : vertex_tables (vertex_complexes D (gap_factors T g) (gap_factors_typed D T g typed)),
    canonical_vertex_tables D (gap_factors T g) (gap_factors_typed D T g typed) data /\
    exists (grade : vertex_tables_degree _ data = S n)
      (w : connected_piece_cells D T ambient T connected g valid_gap (S n)),
    proj1_sig (snd w) = proj1_sig (tensor_vertex_tables _ data) /\
    (forall i side, map (piece_basis_names D T typed g) (proj1_sig (snd w) i side) =
      total_label_rows (gap_factors T g) i side) /\
    let chain_of := piece_basis_chain D T typed g (fst w) in
    let source := nu_face K (S n) n false (snd w) in
    let target := nu_face K (S n) n true (snd w) in
    let left : connected_piece_cells D T ambient T connected g valid_gap n := (fst w, source) in
    let right : connected_piece_cells D T ambient T connected g valid_gap n := (fst w, target) in
    (forall side i s, map (piece_basis_names D T typed g)
      (face K n side (proj1_sig (snd w)) i s) =
      (if i <? n then total_label_rows (gap_factors T g) i s
       else if i =? n then total_label_rows (gap_factors T g) n side else [])) /\
    piece_cell_filler D T typed g valid_gap n left right w /\
    (forall other, piece_cell_filler D T typed g valid_gap n left right other ->
      piece_cell_equal D T typed g valid_gap (S n) other w) /\
    forall A t u,
      base_of (view A) = Some (map var (tree_inputs T), var (root T)) ->
      levels A = n ->
      value_of D xs t (chain_of (proj1_sig source n false)) ->
      value_of D xs u (chain_of (proj1_sig target n false)) ->
      the_cell D xs (cell To g A t u) (chain_of (proj1_sig (snd w) (S n) false)).
Proof.
  cbv zeta.
  set (n := Nat.pred (vertices_height (gap_factors T g))).
  pose proof (shaped_total_gap_dimension T g has_shapes all_shapes_in_gap) as dimension.
  change (vertices_height (gap_factors T g) = S n) in dimension.
  set (connected := connected_at_root T T (SimultaneousWhiskCoherence.rooted_cut_reflexive T)).
  set (typed := proj1 (connected_subtree_properties D T T connected) ambient).
  set (valid_gap := positive_total_gap_bound T g n
    (shaped_total_gap_dimension T g has_shapes all_shapes_in_gap)).
  pose proof (Permutation_NoDup (Permutation_sym names) distinct) as tree_distinct.
  destruct (piece_total_tensor_canonical D T typed g tree_distinct)
    as (data & degree & canonical).
  change (vertex_tables_degree _ data = vertices_height (gap_factors T g)) in degree.
  rewrite dimension in degree.
  destruct (total_piece_component D T typed g all_shapes_in_gap) as [component].
  set (value := tensor_vertex_tables _ data).
  assert (valid : nu_cell (piece_complex D T typed g) (S n) (proj1_sig value)).
  { rewrite <- degree. exact (proj2_sig value). }
  set (w := ((component, exist _ (proj1_sig value) valid) :
    connected_piece_cells D T ambient T connected g valid_gap (S n))).
  exists data. split; [exact canonical|]. exists degree, w. split; [reflexivity|].
  assert (rows : forall i side, map (piece_basis_names D T typed g) (proj1_sig (snd w) i side) =
      total_label_rows (gap_factors T g) i side).
  { intros i side. unfold w; cbn [snd proj1_sig]. unfold value, piece_basis_names.
    now apply canonical_tensor_label_rows. }
  split; [exact rows|].
  split.
  { intros side i s. destruct (i <? n) eqn:below.
    - rewrite face_below by now apply Nat.ltb_lt. apply rows.
    - destruct (i =? n) eqn:at_top.
      + apply Nat.eqb_eq in at_top. subst i. rewrite face_at. apply rows.
      + rewrite face_above; [reflexivity|].
        apply Nat.ltb_ge in below. apply Nat.eqb_neq in at_top. lia. }
  assert (fills : piece_cell_filler D T typed g valid_gap n
    (fst w, nu_face _ (S n) n false (snd w))
    (fst w, nu_face _ (S n) n true (snd w)) w).
  { split; [reflexivity|]. split; [reflexivity|]. split; apply table_eq_refl. }
  split; [exact fills|].
  assert (positive : 0 < vertices_height (gap_factors T g)) by lia.
  pose proof (piece_complex_top_degree_primitive D T typed g tree_distinct positive) as primitive.
  rewrite dimension in primitive.
  split.
  { intros other [component_eq [_ other_fills]]. split; [exact component_eq|].
    eapply primitive_degree_fillers_unique; [apply piece_basis_eq_dec|exact primitive|exact other_fills|].
    exact (proj2 (proj2 fills)). }
  apply (separated_piece_faces_the_cell D T T ambient connected xs names distinct g valid_gap n w).
  destruct primitive as [choose correct].
  intro f. exists (choose f). apply correct.
Qed.
