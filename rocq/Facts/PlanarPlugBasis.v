(* The labels read by the geometric padding and the kernel graft agree. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisAtoms BasisTransport TensorTables TensorComposition PlanarPieces PlanarMaps
  SlotGeometry SlotLabels SlotAtoms SlotAtomLabels SlotPlugging SlotConnected.
From CaTTExp.Facts Require Import GeneratorWord PieceGapLabels GeneratorGapUniqueness
  PlanarPlugImage PlanarPlugRows.
Import ListNotations.

Local Lemma labels_agree_in_mapped_names {A B} (f h : A -> B) xs :
  map f xs = map h xs -> forall a, In a xs -> f a = h a.
Proof.
  induction xs as [|a xs IH]; intros same b occurs; [contradiction|].
  injection same as head tail. destruct occurs as [<-|occurs]; [exact head|now apply IH].
Qed.

Lemma piece_basis_label_matches_point_at_fixed D T typed g bound n
    (x : piece_cells D T typed g bound n) (a : dc_basis (piece_complex D T typed g)) V :
  NoDup (tree_vars T) -> In V (gap_fixed T g) ->
  piece_label_assignment D T typed g (fst x) a (root V) =
  piece_labels_at_root D T typed g bound (piece_reference_point D T typed g bound (fst x)) (root V).
Proof.
  intros distinct fixed.
  pose proof (piece_label_assignment_spec D T typed g (fst x) a distinct) as (_ & _ & read_fixed & _).
  pose proof (piece_point_fixed_labels_read D T typed g bound
    (piece_reference_point D T typed g bound (fst x)) distinct) as same.
  cbn [piece_reference_point piece_zero_cell fst] in same.
  apply (labels_agree_in_mapped_names
    (fun W => piece_label_assignment D T typed g (fst x) a (root W))
    (fun W => piece_labels_at_root D T typed g bound
      (piece_reference_point D T typed g bound (fst x)) (root W)) (gap_fixed T g)); [|exact fixed].
  etransitivity; [symmetry; exact read_fixed|symmetry; exact same].
Qed.

Local Lemma vertex_not_edge T X : ~ In (Edge X) (tree_vertices T).
Proof.
  induction T as [Y|P g Y Ts IH] using nested_tree_ind.
  - intros [].
  - intros [bad|child]; [discriminate|].
    apply in_flat_map in child as (R & branch & occurs).
    exact (proj1 (Forall_forall _ _) IH R branch occurs).
Qed.

Local Lemma slot_descriptor_origin_all insert old new V :
  slot_plug insert old new -> NoDup (tree_vars new) -> In V (tree_vertices new) ->
  exists W, vertex_slot_descriptor W = vertex_slot_descriptor V /\
    if existsb (Nat.eqb (root V)) (slot_roots (slot_word insert))
    then In W (tree_vertices insert)
    else In W (tree_vertices old).
Proof.
  intros plug distinct occurs.
  assert (in_word : In (vertex_slot_descriptor V) (slot_word new)).
  { unfold slot_word. apply in_map_iff. exists (word_vertex V).
    split; [reflexivity|now apply SlotLabels.word_vertex_in]. }
  destruct V as [X|P g Y inputs].
  - exfalso. exact (vertex_not_edge new X occurs).
  - cbn [vertex_slot_descriptor slot_item_of root] in in_word |- *.
    pose proof (slot_shape_origin insert old new P g Y (map root inputs) plug distinct in_word) as origin.
    destruct (existsb (Nat.eqb Y) (slot_roots (slot_word insert)));
      unfold slot_word in origin;
      apply in_map_iff in origin as ([X|W] & same & appears); try discriminate.
    all: exists W; split; [exact same|now apply SlotLabels.word_vertex_in].
Qed.

Local Lemma slot_descriptor_variables V W :
  vertex_slot_descriptor V = vertex_slot_descriptor W ->
  vertex_variables V = vertex_variables W.
Proof. destruct V, W; cbn [vertex_slot_descriptor slot_item_of vertex_variables]; congruence. Qed.

Local Lemma shapeless_vertex_label_unique V a b :
  has_shape V = false -> In a (vertex_variables V) -> In b (vertex_variables V) -> a = b.
Proof. destruct V as [X|[c [|p ps]] g Y Ts]; cbn; intuition congruence. Qed.

Lemma merged_labels_vertex_assignment insert old new outer inner :
  slot_plug insert old new -> NoDup (tree_vars new) ->
  vertex_assignment old outer -> vertex_assignment insert inner ->
  vertex_assignment new (plug_word_labels (slot_word insert) outer inner).
Proof.
  intros plugged distinct oa ia V present.
  destruct (slot_descriptor_origin_all insert old new V plugged distinct present)
    as (W & same & location).
  rewrite <- (slot_descriptor_variables W V same).
  unfold plug_word_labels.
  destruct (existsb (Nat.eqb (root V)) (slot_roots (slot_word insert)));
    rewrite <- (SlotAtoms.vertex_slot_descriptor_root W V same); auto.
Qed.

Local Lemma layout_pad_labels_from_membership source target
    (layout : vertex_slot_layout source target) provided desired :
  (forall V, In V (vertex_slot_pads _ _ layout) -> provided V = desired V) ->
  layout_pad_labels _ _ layout provided desired.
Proof.
  induction layout; intros agrees; cbn in *.
  - exact I.
  - now apply IHlayout.
  - split; [apply agrees; now left|]. apply IHlayout. intros V occurs. apply agrees. now right.
Qed.

Section LayoutCoordinate.
Context (D : look) (insert old new : tree) (typed : planar D new) (ng : nat)
  (plug : slot_plug insert old new) (distinct : NoDup (tree_vars new)).
Context (left right : list tree)
  (lt : Forall (vertex_globular D) left) (rt : Forall (vertex_globular D) right).
Context (prefix suffix : list slot_item)
  (order : map vertex_slot_descriptor (gap_factors new ng) =
    prefix ++ map vertex_slot_descriptor (left ++ right) ++ suffix).
Context (outer inner ref_outer ref_inner : nat -> nat).
Local Definition merged := plug_word_labels (slot_word insert) outer inner.
Local Definition reference := plug_word_labels (slot_word insert) ref_outer ref_inner.
Context (valid_reference : zero_vertex_labels D new reference).
Local Definition choices := gap_shapes_use_zero_labels D new ng reference valid_reference.
Local Definition layout := vertex_slot_layout_block (gap_factors new ng) (left ++ right) prefix suffix order.
Local Definition active (a : dc_basis (tensor_product (vertex_complexes D left lt)))
    (b : dc_basis (tensor_product (vertex_complexes D right rt))) :=
  vertex_slot_basis D reference left right _ lt rt (gap_factors_typed D new ng typed)
    layout (proj1 choices) (a,b).
Local Definition fixed := piece_component_from_labels D new typed ng reference (proj2 choices).

Context (outer_valid : vertex_assignment old outer) (inner_valid : vertex_assignment insert inner).
Context (outer_ref : forall V, In V (tree_vertices old) ->
    ~ In (root V) (map root (left ++ right)) -> outer (root V) = ref_outer (root V)).
Context (inner_ref : forall V, In V (tree_vertices insert) ->
    ~ In (root V) (map root (left ++ right)) -> inner (root V) = ref_inner (root V)).

Local Lemma merged_matches_reference V :
  In V (tree_vertices new) ->
  ~ In (root V) (map root (left ++ right)) ->
  merged (root V) = reference (root V).
Proof.
  intros present outside.
  destruct (slot_descriptor_origin_all insert old new V plug distinct present)
    as (W & same & origin).
  unfold merged, reference, plug_word_labels.
  destruct (existsb (Nat.eqb (root V)) (slot_roots (slot_word insert)));
    rewrite <- (SlotAtoms.vertex_slot_descriptor_root W V same) in outside |- *;
    auto.
Qed.

Local Lemma retained_roots_are_active :
  incl (map root (left ++ right)) (map root (gap_factors new ng)).
Proof.
  pose proof (f_equal (map slot_descriptor_root) order) as roots.
  rewrite !map_app, !slot_descriptor_roots in roots.
  intros Y retained. rewrite map_app in retained. rewrite roots. apply in_or_app. right. apply in_or_app. now left.
Qed.

Theorem layout_basis_generator_relabel a b :
  tensor_basis_names D left lt a = map (fun V => merged (root V)) left ->
  tensor_basis_names D right rt b = map (fun V => merged (root V)) right ->
  piece_basis_generator D new typed ng fixed (active a b) = relabel merged new.
Proof.
  intros names_left names_right.
  unfold piece_basis_generator.
  apply relabel_agrees. intros V occurs.
  pose proof (piece_label_assignment_spec D new typed ng fixed (active a b) distinct)
    as (valid & _ & fixed_read & active_read).
  destruct (has_shape V) eqn:shape.
  - pose proof (shaped_vertex_in_gap_partition new V ng occurs shape) as partition.
    apply in_app_or in partition as [off|on].
    + apply (labels_agree_in_mapped_names
        (fun W => piece_label_assignment D new typed ng fixed (active a b) (root W))
        (fun W => merged (root W)) (gap_fixed new ng)); [|exact off].
      rewrite <- fixed_read. unfold fixed, piece_component_from_labels.
      rewrite PlanarPlugRows.fixed_labels_read.
      apply map_ext_in. intros W fixed_here. symmetry. apply merged_matches_reference.
      * apply gap_fixed_spec in fixed_here as (i & there & _).
        apply (Permutation_in _ (word_vertices_exact new)). now apply (gap_vertex_word new i).
      * intros retained. exact (gap_fixed_root_not_active new ng W distinct fixed_here
          (retained_roots_are_active _ retained)).
    + apply (labels_agree_in_mapped_names
        (fun W => piece_label_assignment D new typed ng fixed (active a b) (root W))
        (fun W => merged (root W)) (gap_factors new ng)); [|exact on].
      rewrite <- active_read. unfold active, piece_basis_names.
      eapply vertex_slot_basis_names.
      * unfold layout. apply vertex_slot_layout_block_aligned.
      * apply layout_pad_labels_from_membership.
        intros W padded. symmetry. apply merged_matches_reference.
        -- pose proof (vertex_slot_pads_target _ _ _ _ padded) as factor.
           apply gap_factors_spec in factor as [there _].
           apply (Permutation_in _ (word_vertices_exact new)). now apply (gap_vertex_word new ng).
        -- exact (slot_block_pad_root_not_retained (gap_factors new ng) (left ++ right)
             prefix suffix order (gap_factor_roots_nodup new ng distinct) W padded).
      * exact names_left.
      * exact names_right.
  - eapply shapeless_vertex_label_unique; [exact shape|apply valid, occurs|].
    exact (merged_labels_vertex_assignment insert old new outer inner plug distinct
      outer_valid inner_valid V occurs).
Qed.
End LayoutCoordinate.

Lemma piece_basis_label_matches_reference_outside D T typed g bound n
    (x : piece_cells D T typed g bound n) (a : dc_basis (piece_complex D T typed g)) V :
  NoDup (tree_vars T) -> In V (tree_vertices T) -> ~ In (root V) (map root (gap_factors T g)) ->
  piece_label_assignment D T typed g (fst x) a (root V) =
  piece_labels_at_root D T typed g bound
    (piece_point_face D T typed g bound 0 false (piece_reference_point D T typed g bound (fst x))) (root V).
Proof.
  intros distinct occurs outside.
  assert (face_read : piece_labels_at_root D T typed g bound
      (piece_point_face D T typed g bound 0 false (piece_reference_point D T typed g bound (fst x))) (root V) =
    piece_labels_at_root D T typed g bound (piece_reference_point D T typed g bound (fst x)) (root V)).
  { unfold piece_labels_at_root. now rewrite piece_point_face_labels. }
  rewrite face_read.
  destruct (has_shape V) eqn:shape.
  - pose proof (shaped_vertex_in_gap_partition T V g occurs shape) as partition.
    apply in_app_or in partition as [fixed|active].
    + now apply piece_basis_label_matches_point_at_fixed.
    + exfalso. apply outside. now apply in_map.
  - eapply shapeless_vertex_label_unique; [exact shape| |].
    + apply (proj1 (piece_label_assignment_spec D T typed g (fst x) a distinct)), occurs.
    + apply (proj1 (piece_labels_at_root_zero D T typed g bound
        (piece_reference_point D T typed g bound (fst x)) distinct V occurs)).
Qed.

Lemma graft_merged_labels_at_slot insert old new outer inner left right :
  slot_plug insert old new -> NoDup (tree_vars old) -> NoDup (tree_vars new) ->
  tree_inputs old = left ++ root insert :: right ->
  relabel (plug_word_labels (slot_word insert) outer inner) new =
    graft_one_slot left right (relabel outer old) (relabel inner insert).
Proof.
  intros plugged old_distinct distinct host_inputs.
  destruct (slot_plug_relabel insert old new plugged) as (left' & right' & inputs & _ & graft).
  pose proof (tree_inputs_nodup old old_distinct) as input_order.
  rewrite host_inputs in inputs, input_order.
  destruct (unique_named_slot_split (root insert) left right left' right' input_order inputs)
    as [<- <-].
  set (merged := plug_word_labels (slot_word insert) outer inner).
  assert (host : relabel merged old = relabel outer old).
  { apply relabel_agrees. intros V present. now apply (plug_labels_read_host insert old new). }
  assert (argument : relabel merged insert = relabel inner insert).
  { apply relabel_agrees. intros V present. now apply plug_labels_read_insert. }
  unfold graft_one_slot. rewrite <- host, <- argument.
  specialize (graft merged []). rewrite app_nil_r in graft. now rewrite graft.
Qed.

Section NeighbourBasis.
Context (D : look) (insert old new : tree)
  (ityped : planar D insert) (otyped : planar D old) (ntyped : planar D new).
Context (ig og ng : nat) (ib : ig <= length (tree_inputs insert)) (ob : og <= length (tree_inputs old)).
Context n m (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m).
Context (plug : slot_plug insert old new)
  (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new)).
Local Abbreviation oa := (gap_factors old og).
Local Abbreviation ia := (gap_factors insert ig).
Local Abbreviation la := (gap_factors_typed D old og otyped).
Local Abbreviation ra := (gap_factors_typed D insert ig ityped).
Local Abbreviation out := (gap_factors new ng).
Local Abbreviation ta := (gap_factors_typed D new ng ntyped).
Local Definition refs := plug_piece_component_labels D insert old new ityped otyped ig og ib ob
  true true n m x y plug outer_distinct inner_distinct distinct.
Local Definition ref_choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig refs).
Local Definition fixed_out := piece_component_from_labels D new ntyped ng _ (proj2 ref_choices).
Local Definition label_o a := piece_label_assignment D old otyped og (fst x) a.
Local Definition label_i b := piece_label_assignment D insert ityped ig (fst y) b.
Local Definition ref_o := piece_labels_at_root D old otyped og ob
  (piece_point_face D old otyped og ob 0 false (piece_reference_point D old otyped og ob (fst x))).
Local Definition ref_i := piece_labels_at_root D insert ityped ig ib
  (piece_point_face D insert ityped ig ib 0 false (piece_reference_point D insert ityped ig ib (fst y))).

Theorem neighbour_basis_graft prefix suffix
    (order : map vertex_slot_descriptor out = prefix ++ map vertex_slot_descriptor (oa ++ ia) ++ suffix)
    left right a b :
  tree_inputs old = left ++ root insert :: right ->
  piece_basis_generator D new ntyped ng fixed_out
    (vertex_slot_basis D (proj1_sig refs) oa ia out la ra ta
      (vertex_slot_layout_block out (oa ++ ia) prefix suffix order) (proj1 ref_choices) (a,b)) =
    graft_one_slot left right (piece_basis_generator D old otyped og (fst x) a)
      (piece_basis_generator D insert ityped ig (fst y) b).
Proof.
  intro at_slot.
  unfold piece_basis_generator at 2 3.
  fold (label_o a) (label_i b).
  rewrite <- (graft_merged_labels_at_slot insert old new (label_o a) (label_i b) left right
    plug outer_distinct distinct at_slot).
  apply (layout_basis_generator_relabel D insert old new ntyped ng plug distinct oa ia la ra
    prefix suffix order (label_o a) (label_i b) ref_o ref_i (proj2_sig refs)).
  - exact (proj1 (piece_label_assignment_spec D old otyped og (fst x) a outer_distinct)).
  - exact (proj1 (piece_label_assignment_spec D insert ityped ig (fst y) b inner_distinct)).
  - intros V occurs outside. apply piece_basis_label_matches_reference_outside; try assumption.
    intro active. apply outside. rewrite map_app. now apply in_or_app; left.
  - intros V occurs outside. apply piece_basis_label_matches_reference_outside; try assumption.
    intro active. apply outside. rewrite map_app. now apply in_or_app; right.
  - pose proof (proj2 (proj2 (proj2 (piece_label_assignment_spec D old otyped og (fst x) a outer_distinct)))) as read.
    unfold piece_basis_names in read. rewrite read.
    apply map_ext_in. intros V factor. symmetry.
    apply (plug_labels_read_host insert old new); try assumption.
    apply gap_factors_spec in factor as [seen _].
    apply (Permutation_in _ (word_vertices_exact old)). now apply (gap_vertex_word old og).
  - pose proof (proj2 (proj2 (proj2 (piece_label_assignment_spec D insert ityped ig (fst y) b inner_distinct)))) as read.
    unfold piece_basis_names in read. rewrite read.
    apply map_ext_in. intros V factor. symmetry. apply plug_labels_read_insert.
    apply gap_factors_spec in factor as [seen _].
    apply (Permutation_in _ (word_vertices_exact insert)). now apply (gap_vertex_word insert ig).
Qed.
Theorem neighbour_basis_graft_insert_first prefix suffix
    (order : map vertex_slot_descriptor out = prefix ++ map vertex_slot_descriptor (ia ++ oa) ++ suffix)
    left right a b :
  tree_inputs old = left ++ root insert :: right ->
  piece_basis_generator D new ntyped ng fixed_out
    (vertex_slot_basis D (proj1_sig refs) ia oa out ra la ta
      (vertex_slot_layout_block out (ia ++ oa) prefix suffix order) (proj1 ref_choices) (b,a)) =
    graft_one_slot left right (piece_basis_generator D old otyped og (fst x) a)
      (piece_basis_generator D insert ityped ig (fst y) b).
Proof.
  intro at_slot.
  unfold piece_basis_generator at 2 3.
  fold (label_o a) (label_i b).
  rewrite <- (graft_merged_labels_at_slot insert old new (label_o a) (label_i b) left right
    plug outer_distinct distinct at_slot).
  apply (layout_basis_generator_relabel D insert old new ntyped ng plug distinct ia oa ra la
    prefix suffix order (label_o a) (label_i b) ref_o ref_i (proj2_sig refs)).
  - exact (proj1 (piece_label_assignment_spec D old otyped og (fst x) a outer_distinct)).
  - exact (proj1 (piece_label_assignment_spec D insert ityped ig (fst y) b inner_distinct)).
  - intros V occurs outside. apply piece_basis_label_matches_reference_outside; try assumption.
    intro active. apply outside. rewrite map_app. now apply in_or_app; right.
  - intros V occurs outside. apply piece_basis_label_matches_reference_outside; try assumption.
    intro active. apply outside. rewrite map_app. now apply in_or_app; left.
  - pose proof (proj2 (proj2 (proj2 (piece_label_assignment_spec D insert ityped ig (fst y) b inner_distinct)))) as read.
    unfold piece_basis_names in read. rewrite read.
    apply map_ext_in. intros V factor. symmetry. apply plug_labels_read_insert.
    apply gap_factors_spec in factor as [seen _].
    apply (Permutation_in _ (word_vertices_exact insert)). now apply (gap_vertex_word insert ig).
  - pose proof (proj2 (proj2 (proj2 (piece_label_assignment_spec D old otyped og (fst x) a outer_distinct)))) as read.
    unfold piece_basis_names in read. rewrite read.
    apply map_ext_in. intros V factor. symmetry.
    apply (plug_labels_read_host insert old new); try assumption.
    apply gap_factors_spec in factor as [seen _].
    apply (Permutation_in _ (word_vertices_exact old)). now apply (gap_vertex_word old og).
Qed.

Theorem neighbour_piece_rows_graft nb prefix suffix
    (order : map vertex_slot_descriptor out = prefix ++ map vertex_slot_descriptor (oa ++ ia) ++ suffix)
    left right i side :
  tree_inputs old = left ++ root insert :: right ->
  piece_kernel_row D new ntyped ng nb (n + m)
    (plug_piece_by_vertex_layout D insert old new ityped otyped ntyped ig og ng ib ob nb n m
      x y plug outer_distinct inner_distinct distinct
      (vertex_slot_layout_block out (oa ++ ia) prefix suffix order)) i side =
  graft_slot_diagonal left right (piece_kernel_row D old otyped og ob n x)
    (piece_kernel_row D insert ityped ig ib m y) i side.
Proof.
  intro at_slot. apply ordered_tensor_rows_graft.
  intros a b. now apply (neighbour_basis_graft prefix suffix order).
Qed.

Theorem neighbour_piece_rows_graft_insert_first nb prefix suffix
    (order : map vertex_slot_descriptor out = prefix ++ map vertex_slot_descriptor (ia ++ oa) ++ suffix)
    left right i side :
  tree_inputs old = left ++ root insert :: right ->
  Permutation (piece_kernel_row D new ntyped ng nb (m + n)
    (plug_piece_by_reversed_vertex_layout D insert old new ityped otyped ntyped ig og ng ib ob nb n m
      x y plug outer_distinct inner_distinct distinct
      (vertex_slot_layout_block out (ia ++ oa) prefix suffix order)) i side)
  (graft_slot_diagonal_insert_first left right (piece_kernel_row D old otyped og ob n x)
    (piece_kernel_row D insert ityped ig ib m y) i side).
Proof.
  intro at_slot. apply ordered_tensor_rows_graft_insert_first.
  intros a b. now apply (neighbour_basis_graft_insert_first prefix suffix order).
Qed.
End NeighbourBasis.

Theorem slot_left_neighbour_rows_graft D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ib ob nb n m :
  let h := length (slot_inputs (slot_context_left slot)) in
  forall (x : piece_cells D old otyped h ob n) (y : piece_cells D insert ityped 0 ib m)
    outer_distinct inner_distinct distinct left right i side,
    tree_inputs old = left ++ root insert :: right ->
    piece_kernel_row D new ntyped h nb (n + m)
      (slot_plug_left_neighbour D insert old new ityped otyped ntyped slot ib ob nb n m
        x y outer_distinct inner_distinct distinct) i side =
    graft_slot_diagonal left right (piece_kernel_row D old otyped h ob n x)
      (piece_kernel_row D insert ityped 0 ib m y) i side.
Proof.
  intros h x y outer_distinct inner_distinct distinct left right i side slot_inputs.
  unfold slot_plug_left_neighbour, left_neighbour_vertex_layout.
  destruct (slot_factors_left_neighbour_suffix insert old new _ _
    (slot_context_old_word slot) (slot_context_new_word slot)) as (suffix & order).
  apply neighbour_piece_rows_graft, slot_inputs.
Qed.

Theorem slot_right_neighbour_rows_graft D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ib ob nb n m :
  let h := length (slot_inputs (slot_context_left slot)) in
  let a := length (tree_inputs insert) in
  forall (x : piece_cells D old otyped (S h) ob n) (y : piece_cells D insert ityped a ib m)
    outer_distinct inner_distinct distinct left right i side,
    tree_inputs old = left ++ root insert :: right ->
    Permutation (piece_kernel_row D new ntyped (h+a) nb (m + n)
      (slot_plug_right_neighbour D insert old new ityped otyped ntyped slot ib ob nb n m
        x y outer_distinct inner_distinct distinct) i side)
    (graft_slot_diagonal_insert_first left right (piece_kernel_row D old otyped (S h) ob n x)
      (piece_kernel_row D insert ityped a ib m y) i side).
Proof.
  intros h a x y outer_distinct inner_distinct distinct left right i side slot_inputs.
  unfold slot_plug_right_neighbour, right_neighbour_vertex_layout.
  destruct (slot_factors_right_neighbour_prefix insert old new _ _
    (slot_context_old_word slot) (slot_context_new_word slot)) as (prefix & order).
  apply neighbour_piece_rows_graft_insert_first, slot_inputs.
Qed.

Local Lemma unit_tensor_row_list K (z : table K) i side :
  tensor_table point_complex K (proj1_sig nu_tensor_unit) z i side =
    map (fun b => (tt,b)) (z i side).
Proof.
  unfold tensor_table. cbn [seq flat_map].
  assert (rest : flat_map
    (fun j => list_prod (proj1_sig nu_tensor_unit j side) (z (i-j)%nat (tensor_side j side)))
    (seq 1 i) = []).
  { induction i as [|i IH]; [reflexivity|].
    (* Every index in this suffix is positive, independent of its length. *)
    assert (empty : forall start count, 0 < start ->
      flat_map (fun j => list_prod (proj1_sig nu_tensor_unit j side)
        (z (S i - j)%nat (tensor_side j side))) (seq start count) = []).
    { intros start count. revert start.
      induction count as [|count IHcount]; intros [|start] positive; try lia; [reflexivity|].
      cbn [seq flat_map]. apply IHcount. lia. }
    apply empty. lia. }
  rewrite rest, app_nil_r. destruct side; cbn [nu_tensor_unit proj1_sig point_table list_prod tensor_side];
    now rewrite Nat.sub_0_r, app_nil_r.
Qed.

Local Lemma outer_unary_rows_graft K M (host : dc_basis K -> gcell) (argument : gcell)
    (output : dc_basis M -> gcell) (f : dc_basis (tensor_complex point_complex K) -> dc_basis M)
    left right (z : table K) i side :
  (forall a, output (f (tt,a)) = graft_one_slot left right (host a) argument) ->
  map output (map_table (tensor_complex point_complex K) M f
    (tensor_table point_complex K (proj1_sig nu_tensor_unit) z) i side) =
  graft_slot_rows left right (map host (z i side)) [argument].
Proof.
  intro names. unfold map_table. rewrite unit_tensor_row_list, !map_map.
  unfold graft_slot_rows. rewrite BoundarySlots.flat_map_mapped.
  induction (z i side) as [|a rest IH]; [reflexivity|].
  cbn [map flat_map]. now rewrite names, IH.
Qed.

Local Lemma inner_unary_rows_graft K M (host : gcell) (argument : dc_basis K -> gcell)
    (output : dc_basis M -> gcell) (f : dc_basis (tensor_complex point_complex K) -> dc_basis M)
    left right (z : table K) i side :
  (forall a, output (f (tt,a)) = graft_one_slot left right host (argument a)) ->
  map output (map_table (tensor_complex point_complex K) M f
    (tensor_table point_complex K (proj1_sig nu_tensor_unit) z) i side) =
  graft_slot_rows left right [host] (map argument (z i side)).
Proof.
  intro names. unfold map_table. rewrite unit_tensor_row_list, !map_map.
  unfold graft_slot_rows. cbn [flat_map]. rewrite app_nil_r, map_map.
  now apply map_ext.
Qed.

Local Lemma point_reference_reads D T typed g bound (p : piece_cells D T typed g bound 0) Y :
  piece_labels_at_root D T typed g bound
    (piece_point_face D T typed g bound 0 false (piece_slot_reference D T typed g bound false 0 p)) Y =
  piece_labels_at_root D T typed g bound p Y.
Proof. unfold piece_slot_reference, piece_labels_at_root. now rewrite !piece_point_face_labels. Qed.

Section OuterBasis.
Context (D : look) (insert old new : tree)
  (ityped : planar D insert) (otyped : planar D old) (ntyped : planar D new).
Context (ig og ng : nat) (ib : ig <= length (tree_inputs insert)) (ob : og <= length (tree_inputs old)).
Context n (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib 0).
Context (plug : slot_plug insert old new)
  (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new)).
Local Abbreviation oa := (gap_factors old og).
Local Abbreviation la := (gap_factors_typed D old og otyped).
Local Abbreviation out := (gap_factors new ng).
Local Abbreviation ta := (gap_factors_typed D new ng ntyped).
Local Definition outer_refs := plug_piece_component_labels D insert old new ityped otyped ig og ib ob
  true false n 0 x y plug outer_distinct inner_distinct distinct.
Local Definition outer_choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig outer_refs).
Local Definition outer_fixed := piece_component_from_labels D new ntyped ng _ (proj2 outer_choices).
Local Definition outer_ref := piece_labels_at_root D old otyped og ob
  (piece_point_face D old otyped og ob 0 false (piece_reference_point D old otyped og ob (fst x))).
Local Definition point_ref := piece_labels_at_root D insert ityped ig ib
  (piece_point_face D insert ityped ig ib 0 false (piece_slot_reference D insert ityped ig ib false 0 y)).
Local Definition outer_label a := piece_label_assignment D old otyped og (fst x) a.

Theorem outer_basis_graft prefix suffix
    (order : map vertex_slot_descriptor out = prefix ++ map vertex_slot_descriptor oa ++ suffix)
    left right a :
  tree_inputs old = left ++ root insert :: right ->
  piece_basis_generator D new ntyped ng outer_fixed
    (vertex_slot_basis D (proj1_sig outer_refs) [] oa out (Forall_nil _) la ta
      (vertex_slot_layout_block out oa prefix suffix order) (proj1 outer_choices) (tt,a)) =
    graft_one_slot left right (piece_basis_generator D old otyped og (fst x) a) (relabel point_ref insert).
Proof.
  intro at_slot. unfold piece_basis_generator at 2. fold (outer_label a).
  rewrite <- (graft_merged_labels_at_slot insert old new (outer_label a) point_ref left right
    plug outer_distinct distinct at_slot).
  apply (layout_basis_generator_relabel D insert old new ntyped ng plug distinct [] oa (Forall_nil _) la
    prefix suffix order (outer_label a) point_ref outer_ref point_ref (proj2_sig outer_refs)).
  - exact (proj1 (piece_label_assignment_spec D old otyped og (fst x) a outer_distinct)).
  - intros V occurs. unfold point_ref. rewrite point_reference_reads.
    exact (proj1 (piece_labels_at_root_zero D insert ityped ig ib y inner_distinct V occurs)).
  - intros V occurs outside. now apply piece_basis_label_matches_reference_outside.
  - reflexivity.
  - reflexivity.
  - pose proof (proj2 (proj2 (proj2 (piece_label_assignment_spec D old otyped og (fst x) a outer_distinct)))) as read.
    unfold piece_basis_names in read. rewrite read.
    apply map_ext_in. intros V factor. symmetry.
    apply (plug_labels_read_host insert old new); try assumption.
    apply gap_factors_spec in factor as [seen _].
    apply (Permutation_in _ (word_vertices_exact old)). now apply (gap_vertex_word old og).
Qed.

Theorem outer_piece_rows_graft nb prefix suffix
    (order : map vertex_slot_descriptor out = prefix ++ map vertex_slot_descriptor oa ++ suffix)
    left right i side :
  tree_inputs old = left ++ root insert :: right ->
  piece_kernel_row D new ntyped ng nb n
    (plug_piece_outer_cell D insert old new ityped otyped ntyped ig og ng ib ob nb n
      x y plug outer_distinct inner_distinct distinct
      (vertex_slot_layout_block out oa prefix suffix order)) i side =
  graft_slot_rows left right (piece_kernel_row D old otyped og ob n x i side)
    (piece_kernel_row D insert ityped ig ib 0 y 0 false).
Proof.
  intros at_slot. rewrite piece_point_kernel_label by assumption.
  assert (point_label : relabel (piece_labels_at_root D insert ityped ig ib y) insert =
    relabel point_ref insert).
  { apply relabel_agrees. intros V _. symmetry. apply point_reference_reads. }
  rewrite point_label. apply outer_unary_rows_graft.
  intros a. now apply (outer_basis_graft prefix suffix order).
Qed.
End OuterBasis.

Section InnerBasis.
Context (D : look) (insert old new : tree)
  (ityped : planar D insert) (otyped : planar D old) (ntyped : planar D new).
Context (ig og ng : nat) (ib : ig <= length (tree_inputs insert)) (ob : og <= length (tree_inputs old)).
Context n (x : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib n).
Context (plug : slot_plug insert old new)
  (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new)).
Local Abbreviation ia := (gap_factors insert ig).
Local Abbreviation ra := (gap_factors_typed D insert ig ityped).
Local Abbreviation out := (gap_factors new ng).
Local Abbreviation ta := (gap_factors_typed D new ng ntyped).
Local Definition inner_refs := plug_piece_component_labels D insert old new ityped otyped ig og ib ob
  false true 0 n x y plug outer_distinct inner_distinct distinct.
Local Definition inner_choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig inner_refs).
Local Definition inner_fixed := piece_component_from_labels D new ntyped ng _ (proj2 inner_choices).
Local Definition inner_ref := piece_labels_at_root D insert ityped ig ib
  (piece_point_face D insert ityped ig ib 0 false (piece_reference_point D insert ityped ig ib (fst y))).
Local Definition host_ref := piece_labels_at_root D old otyped og ob
  (piece_point_face D old otyped og ob 0 false (piece_slot_reference D old otyped og ob false 0 x)).
Local Definition inner_label a := piece_label_assignment D insert ityped ig (fst y) a.

Theorem inner_basis_graft prefix suffix
    (order : map vertex_slot_descriptor out = prefix ++ map vertex_slot_descriptor ia ++ suffix)
    left right a :
  tree_inputs old = left ++ root insert :: right ->
  piece_basis_generator D new ntyped ng inner_fixed
    (vertex_slot_basis D (proj1_sig inner_refs) [] ia out (Forall_nil _) ra ta
      (vertex_slot_layout_block out ia prefix suffix order) (proj1 inner_choices) (tt,a)) =
    graft_one_slot left right (relabel host_ref old) (piece_basis_generator D insert ityped ig (fst y) a).
Proof.
  intro at_slot. unfold piece_basis_generator at 2. fold (inner_label a).
  rewrite <- (graft_merged_labels_at_slot insert old new host_ref (inner_label a) left right
    plug outer_distinct distinct at_slot).
  apply (layout_basis_generator_relabel D insert old new ntyped ng plug distinct [] ia (Forall_nil _) ra
    prefix suffix order host_ref (inner_label a) host_ref inner_ref (proj2_sig inner_refs)).
  - intros V occurs. unfold host_ref. rewrite point_reference_reads.
    exact (proj1 (piece_labels_at_root_zero D old otyped og ob x outer_distinct V occurs)).
  - exact (proj1 (piece_label_assignment_spec D insert ityped ig (fst y) a inner_distinct)).
  - reflexivity.
  - intros V occurs outside. now apply piece_basis_label_matches_reference_outside.
  - reflexivity.
  - pose proof (proj2 (proj2 (proj2 (piece_label_assignment_spec D insert ityped ig (fst y) a inner_distinct)))) as read.
    unfold piece_basis_names in read. rewrite read.
    apply map_ext_in. intros V factor. symmetry. apply plug_labels_read_insert.
    apply gap_factors_spec in factor as [seen _].
    apply (Permutation_in _ (word_vertices_exact insert)). now apply (gap_vertex_word insert ig).
Qed.

Theorem inner_piece_rows_graft nb prefix suffix
    (order : map vertex_slot_descriptor out = prefix ++ map vertex_slot_descriptor ia ++ suffix)
    left right i side :
  tree_inputs old = left ++ root insert :: right ->
  piece_kernel_row D new ntyped ng nb n
    (plug_piece_inner_cell D insert old new ityped otyped ntyped ig og ng ib ob nb n
      x y plug outer_distinct inner_distinct distinct
      (vertex_slot_layout_block out ia prefix suffix order)) i side =
  graft_slot_rows left right (piece_kernel_row D old otyped og ob 0 x 0 false)
    (piece_kernel_row D insert ityped ig ib n y i side).
Proof.
  intros at_slot. rewrite piece_point_kernel_label by assumption.
  assert (point_label : relabel (piece_labels_at_root D old otyped og ob x) old = relabel host_ref old).
  { apply relabel_agrees. intros V _. symmetry. apply point_reference_reads. }
  rewrite point_label. apply inner_unary_rows_graft.
  intros a. now apply (inner_basis_graft prefix suffix order).
Qed.
End InnerBasis.

Theorem slot_outer_rows_graft D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ig og ib ob nb n
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib 0)
    outer_distinct inner_distinct distinct left right i side :
  tree_inputs old = left ++ root insert :: right ->
  piece_kernel_row D new ntyped (outer_image slot og) nb n
    (slot_plug_outer D insert old new ityped otyped ntyped slot ig og ib ob nb n
      x y outer_distinct inner_distinct distinct) i side =
  graft_slot_rows left right (piece_kernel_row D old otyped og ob n x i side)
    (piece_kernel_row D insert ityped ig ib 0 y 0 false).
Proof.
  intro at_slot. unfold slot_plug_outer, outer_vertex_layout.
  destruct (slot_outer_factors_in_composite insert old new _ _ og
    (slot_context_old_word slot) (slot_context_new_word slot)) as (prefix & suffix & order).
  apply outer_piece_rows_graft, at_slot.
Qed.

Theorem slot_inner_rows_graft D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ig og ib ob nb n
    (x : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib n)
    outer_distinct inner_distinct distinct left right i side :
  tree_inputs old = left ++ root insert :: right ->
  piece_kernel_row D new ntyped (inner_image slot ig) nb n
    (slot_plug_inner D insert old new ityped otyped ntyped slot ig og ib ob nb n
      x y outer_distinct inner_distinct distinct) i side =
  graft_slot_rows left right (piece_kernel_row D old otyped og ob 0 x 0 false)
    (piece_kernel_row D insert ityped ig ib n y i side).
Proof.
  intro at_slot. unfold slot_plug_inner, inner_vertex_layout.
  destruct (slot_inner_factors_in_composite insert old new _ _ ig
    (slot_context_old_word slot) (slot_context_new_word slot)) as (prefix & suffix & order).
  apply inner_piece_rows_graft, at_slot.
Qed.
