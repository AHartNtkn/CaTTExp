From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms Nu PlanarComplexOrder PlanarPieces SlotAtoms SlotGeometry SlotLabels SlotAtomLabels
  SlotAssemblyOrder SlotCoordinateFrontier.
Import ListNotations.

Definition assembly_positive_child (D : look) (labels : nat -> nat) children i :=
  existsb (fun item =>
    slot_has_shape item && negb (levels (D (labels (slot_descriptor_root item))) =? 0))
    (slot_word (nth i children (Edge 0))).

Lemma assembly_positive_child_at D labels children i child offset item :
  nth_error children i = Some child ->
  slot_has_shape item = true -> levels (D (labels (slot_descriptor_root item))) <> 0 ->
  In (offset, item) (slot_shapes_at 0 (slot_word child)) ->
  assembly_positive_child D labels children i = true.
Proof.
  intros at_i shaped positive present. unfold assembly_positive_child.
  erewrite nth_error_nth by exact at_i.
  apply existsb_exists. exists item. split.
  - now apply slot_shapes_in_word in present.
  - rewrite shaped. cbn. apply Bool.negb_true_iff, Nat.eqb_neq, positive.
Qed.

Lemma assembly_named_anchor_installed D labels children done a descriptor :
  slot_has_shape descriptor = true ->
  levels (D (labels (slot_descriptor_root descriptor))) <> 0 ->
  (match a with
   | assembly_parent => True
   | assembly_child i local =>
       In i done /\ exists child, nth_error children i = Some child /\
          In (local, descriptor) (slot_shapes_at 0 (slot_word child))
   end) ->
  installed_assembly_anchor (tree_child_arity children)
    (assembly_positive_child D labels children) done a.
Proof.
  intros shaped positive origin. destruct a as [|i local]; [exact I|].
  destruct origin as (installed & child & position & annotated).
  split; [exact installed|]. split.
  - exact (assembly_positive_child_at D labels children i child local descriptor position shaped positive annotated).
  - rewrite (tree_child_arity_at children i child position), <- slot_inputs_exact.
    exact (proj2 (slot_shape_gap_bound _ _ _ _ annotated)).
Qed.

Lemma assembly_descriptor_reads_root V :
  slot_descriptor_root (vertex_slot_descriptor V) = root V.
Proof. destruct V; reflexivity. Qed.

Theorem assembly_scheduled_positive_coordinates_agree D P pivot Y children prefix remaining
    (typed : planar D (Vertex P pivot Y children)) final_gap a fixed V W vgap wgap :
  let final := Vertex P pivot Y children in
  let labels := piece_atom_labels D final typed final_gap a fixed in
  let partial := Vertex P pivot Y (installed_children (rev prefix) 0 children) in
  NoDup (tree_vars final) -> pivot <= length children ->
  child_installation_order (assembly_positive_child D labels children) pivot (length children) =
    prefix ++ remaining ->
  has_shape V = true -> levels (D (labels (root V))) <> 0 ->
  In (vgap, vertex_slot_descriptor V) (slot_shapes_at 0 (slot_word partial)) ->
  has_shape W = true -> levels (D (labels (root W))) <> 0 ->
  In (wgap, vertex_slot_descriptor W) (slot_shapes_at 0 (slot_word partial)) ->
  vgap = wgap.
Proof.
  intros final labels partial distinct bound order shape_v positive_v occurs_v shape_w positive_w occurs_w.
  destruct (assembly_positive_partial_anchor D P pivot Y children (rev prefix)
    typed final_gap a fixed V vgap distinct bound shape_v positive_v occurs_v)
    as (v_anchor & v_partial & v_final & v_owner).
  destruct (assembly_positive_partial_anchor D P pivot Y children (rev prefix)
    typed final_gap a fixed W wgap distinct bound shape_w positive_w occurs_w)
    as (w_anchor & w_partial & w_final & w_owner).
  assert (installed : forall anchor V0, has_shape V0 = true -> levels (D (labels (root V0))) <> 0 ->
    (match anchor with
     | assembly_parent => True
     | assembly_child i local => In i (rev prefix) /\ exists child, nth_error children i = Some child /\
         In (local, vertex_slot_descriptor V0) (slot_shapes_at 0 (slot_word child))
     end) ->
    installed_assembly_anchor (tree_child_arity children)
      (assembly_positive_child D labels children) (rev prefix) anchor).
  { intros anchor V0 shaped positive owner.
    eapply assembly_named_anchor_installed with (descriptor := vertex_slot_descriptor V0).
    - now rewrite vertex_slot_descriptor_has_shape.
    - now rewrite assembly_descriptor_reads_root.
    - exact owner. }
  rewrite <- v_partial, <- w_partial.
  eapply child_installation_common_gap; try eassumption.
  - exact (installed v_anchor V shape_v positive_v v_owner).
  - exact (installed w_anchor W shape_w positive_w w_owner).
  - now rewrite v_final, w_final.
Qed.

Lemma assembly_shape_annotated T V :
  In V (tree_vertices T) -> has_shape V = true ->
  exists g, In (g, vertex_slot_descriptor V) (slot_shapes_at 0 (slot_word T)).
Proof.
  intros occurs shaped.
  pose proof (vertex_slot_descriptor_in_word T V occurs) as present.
  assert (descriptor_shape : slot_has_shape (vertex_slot_descriptor V) = true)
    by now rewrite vertex_slot_descriptor_has_shape.
  set (item := vertex_slot_descriptor V) in *.
  revert present. generalize (slot_word T) as word. generalize 0 as offset.
  intros offset word. revert offset.
  induction word as [|[X|P g Y ins] word IH]; intros offset present.
  - contradiction.
  - destruct present as [wrong|later]; [rewrite <- wrong in descriptor_shape; discriminate|].
    now apply (IH (S offset)).
  - destruct present as [<-|later]; [exists offset; now left|].
    destruct (IH offset later) as (k & at_k). exists k. now right.
Qed.

Lemma assembly_annotation_active T V g :
  NoDup (tree_vars T) -> In V (tree_vertices T) -> has_shape V = true ->
  In (g, vertex_slot_descriptor V) (slot_shapes_at 0 (slot_word T)) ->
  In V (gap_factors T g).
Proof.
  intros distinct occurs shaped annotated.
  assert (selected : In (vertex_slot_descriptor V) (slot_factors (slot_word T) g)).
  { unfold slot_factors. apply in_map_iff. exists (g, vertex_slot_descriptor V).
    split; [reflexivity|]. apply filter_In. split; [exact annotated|].
    cbn [fst snd]. now rewrite vertex_slot_descriptor_has_shape, shaped, Nat.eqb_refl. }
  rewrite slot_factors_exact in selected. apply in_map_iff in selected as (W & same & active).
  assert (belongs : In W (tree_vertices T)).
  { apply gap_factors_spec in active as [at_gap shape].
    apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T g). }
  assert (V = W).
  { eapply tree_roots_injective; try eassumption.
    now apply SlotAtoms.vertex_slot_descriptor_root; symmetry. }
  now subst W.
Qed.

Theorem assembly_scheduled_partial_atom D P pivot Y children prefix remaining
    (typed : planar D (Vertex P pivot Y children)) final_gap a fixed
    (partial_typed : planar D (Vertex P pivot Y (installed_children (rev prefix) 0 children))) :
  let final := Vertex P pivot Y children in
  let labels := piece_atom_labels D final typed final_gap a fixed in
  let partial := Vertex P pivot Y (installed_children (rev prefix) 0 children) in
  NoDup (tree_vars final) -> NoDup (tree_vars partial) -> pivot <= length children ->
  child_installation_order (assembly_positive_child D labels children) pivot (length children) =
    prefix ++ remaining ->
  exists gap (basis : dc_basis (piece_complex D partial partial_typed gap))
    (component : piece_components D partial partial_typed gap) table,
    gap <= length (tree_inputs partial) /\ basis_atom (piece_complex D partial partial_typed gap) basis table /\
    forall V, In V (tree_vertices partial) -> has_shape V = true ->
    piece_atom_labels D partial partial_typed gap basis component (root V) = labels (root V).
Proof.
  intros final labels partial final_distinct partial_distinct bound order.
  assert (gap_exists : exists gap, gap <= length (tree_inputs partial) /\
    forall V, In V (tree_vertices partial) -> has_shape V = true -> levels (D (labels (root V))) <> 0 ->
      In V (gap_factors partial gap)).
  { set (test := fun V => has_shape V && negb (levels (D (labels (root V))) =? 0)).
    destruct (existsb test (tree_vertices partial)) eqn:any_positive.
    - apply existsb_exists in any_positive as (W & visible & yes).
      unfold test in yes. apply Bool.andb_true_iff in yes as [shape_w positive_w].
      apply Bool.negb_true_iff, Nat.eqb_neq in positive_w.
      destruct (assembly_shape_annotated partial W visible shape_w) as (gap & at_gap).
      exists gap. split.
      + rewrite <- slot_inputs_exact.
        exact (proj2 (slot_shape_gap_bound _ _ _ _ at_gap)).
      + intros V occurs shaped positive_v.
        destruct (assembly_shape_annotated partial V occurs shaped) as (other_gap & at_other).
        assert (same : other_gap = gap).
        { exact (assembly_scheduled_positive_coordinates_agree D P pivot Y children prefix remaining
            typed final_gap a fixed V W other_gap gap final_distinct bound order
            shaped positive_v at_other shape_w positive_w at_gap). }
        subst other_gap. now apply assembly_annotation_active.
    - exists 0. split; [apply Nat.le_0_l|].
      intros V occurs shaped positive_v. exfalso.
      assert (yes : existsb test (tree_vertices partial) = true).
      { apply existsb_exists. exists V. split; [exact occurs|].
        unfold test. rewrite shaped. cbn. now apply Bool.negb_true_iff, Nat.eqb_neq. }
      congruence. }
  destruct gap_exists as (gap & gap_bound & positive_at_gap).
  destruct (assembly_restrict_atom_labels D final typed final_gap a fixed partial gap
    final_distinct partial_distinct (fun V in_tree shape => assembly_partial_descriptors_restrict P pivot Y children (rev prefix) V bound in_tree shape)
    positive_at_gap) as [active fixed_zero].
  destruct (assembly_named_atom_exists D partial partial_typed gap labels active fixed_zero partial_distinct)
    as (basis & table & atom & reads).
  exists gap, basis, (piece_component_from_labels D partial partial_typed gap labels fixed_zero), table.
  now split; [exact gap_bound|].
Qed.

(* Each geometric operation reduces to this ordered tensor of atoms;
   the two whiskering cases use the unit atom as their left input. *)
Theorem assembly_materialized_tensor_step D T typed gap labels desired left right tl tr
    prefix suffix (order : map vertex_slot_descriptor (gap_factors T gap) =
      prefix ++ map vertex_slot_descriptor (left ++ right) ++ suffix)
    active fixed a b x y
    (xa : basis_atom (tensor_product (vertex_complexes D left tl)) a x)
    (ya : basis_atom (tensor_product (vertex_complexes D right tr)) b y) :
  NoDup (tree_vars T) ->
  (forall V, In V (gap_fixed T gap) -> labels (root V) = desired (root V)) ->
  (forall V, In V (vertex_slot_pads _ _
    (vertex_slot_layout_block (gap_factors T gap) (left ++ right) prefix suffix order)) ->
    labels (root V) = desired (root V)) ->
  tensor_basis_names D left tl a = map (fun V => desired (root V)) left ->
  tensor_basis_names D right tr b = map (fun V => desired (root V)) right ->
  let layout := vertex_slot_layout_block (gap_factors T gap) (left ++ right) prefix suffix order in
  let basis := vertex_slot_basis D labels left right (gap_factors T gap) tl tr
    (gap_factors_typed D T gap typed) layout active (a,b) in
  let cell := vertex_slot_tensor D labels left right (gap_factors T gap) tl tr
    (gap_factors_typed D T gap typed) layout active
    (dc_degree a) (dc_degree b) (exist _ x (atom_cell _ _ _ xa)) (exist _ y (atom_cell _ _ _ ya)) in
  basis_atom (piece_complex D T typed gap) basis (proj1_sig cell) /\
  forall V, In V (tree_vertices T) -> has_shape V = true ->
    piece_atom_labels D T typed gap basis (piece_component_from_labels D T typed gap labels fixed)
      (root V) = desired (root V).
Proof.
  intros distinct fixed_match pad_match left_read right_read layout basis cell.
  split; [exact (vertex_slot_tensor_atom D labels left right (gap_factors T gap) tl tr
    (gap_factors_typed D T gap typed) layout active a b x y xa ya)|].
  apply assembly_atom_labels_at_shaped_root; [exact distinct| |].
  - unfold piece_component_from_labels. rewrite assembly_fixed_basis_from_labels_names.
    now apply map_ext_in.
  - unfold piece_basis_names, basis. eapply vertex_slot_basis_names.
    + apply vertex_slot_layout_block_aligned.
    + now apply assembly_layout_pad_labels.
    + exact left_read.
    + exact right_read.
Qed.

Theorem assembly_named_atoms_equal D T typed gap bound n
    (x y : piece_cells D T typed gap bound n) a b :
  NoDup (tree_vars T) ->
  basis_atom (piece_complex D T typed gap) a (proj1_sig (snd x)) ->
  basis_atom (piece_complex D T typed gap) b (proj1_sig (snd y)) ->
  (forall V, In V (tree_vertices T) -> has_shape V = true ->
    piece_atom_labels D T typed gap a (fst x) (root V) =
    piece_atom_labels D T typed gap b (fst y) (root V)) ->
  a = b /\ piece_cell_equal D T typed gap bound n x y.
Proof.
  intros distinct xa ya matches.
  destruct (piece_atom_labels_read_split D T typed gap a (fst x) distinct) as [xf xa_names].
  destruct (piece_atom_labels_read_split D T typed gap b (fst y) distinct) as [yf ya_names].
  assert (basis_equal : a = b).
  { apply tensor_basis_names_inj. change (piece_basis_names D T typed gap a = piece_basis_names D T typed gap b).
    rewrite <- xa_names, <- ya_names. apply map_ext_in.
    intros V [annotated shape]%gap_factors_spec. apply matches; [|exact shape].
    apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T gap). }
  split; [exact basis_equal|]. subst b. split.
  - apply fixed_basis_names_inj. rewrite <- xf, <- yf. apply map_ext_in.
    intros V (i & annotated & shape & away)%gap_fixed_spec. apply matches; [|exact shape].
    apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T i).
  - eapply basis_atom_unique; [apply piece_basis_eq_dec|exact xa|exact ya].
Qed.

Theorem assembly_geometric_atom_step D insert old new ityped otyped ntyped ig og ng ib ob ox iy n m
    (outer : piece_cells D old otyped og ob n) (inner : piece_cells D insert ityped ig ib m)
    plug outer_distinct inner_distinct distinct desired left right
    (tl : Forall (vertex_globular D) left) (tr : Forall (vertex_globular D) right) prefix suffix
    (order : map vertex_slot_descriptor (gap_factors new ng) =
      prefix ++ map vertex_slot_descriptor (left ++ right) ++ suffix)
    a b x y
    (xa : basis_atom (tensor_product (vertex_complexes D left tl)) a x)
    (ya : basis_atom (tensor_product (vertex_complexes D right tr)) b y) :
  (ox = false \/ incl (map root (gap_factors old og)) (map root (left ++ right))) ->
  (iy = false \/ incl (map root (gap_factors insert ig)) (map root (left ++ right))) ->
  (forall W, In W (tree_vertices old) -> has_shape W = true ->
    (ox = false \/ In W (gap_fixed old og)) ->
    piece_labels_at_root D old otyped og ob (piece_point_face D old otyped og ob n false outer) (root W) =
      desired (root W)) ->
  (forall W, In W (tree_vertices insert) -> has_shape W = true ->
    (iy = false \/ In W (gap_fixed insert ig)) ->
    piece_labels_at_root D insert ityped ig ib (piece_point_face D insert ityped ig ib m false inner) (root W) =
      desired (root W)) ->
  tensor_basis_names D left tl a = map (fun V => desired (root V)) left ->
  tensor_basis_names D right tr b = map (fun V => desired (root V)) right ->
  let labels := plug_piece_component_labels D insert old new ityped otyped ig og ib ob ox iy n m
    outer inner plug outer_distinct inner_distinct distinct in
  let choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig labels) in
  let layout := vertex_slot_layout_block (gap_factors new ng) (left ++ right) prefix suffix order in
  let basis := vertex_slot_basis D (proj1_sig labels) left right (gap_factors new ng) tl tr
    (gap_factors_typed D new ng ntyped) layout (proj1 choices) (a,b) in
  let cell := vertex_slot_tensor D (proj1_sig labels) left right (gap_factors new ng) tl tr
    (gap_factors_typed D new ng ntyped) layout (proj1 choices)
    (dc_degree a) (dc_degree b) (exist _ x (atom_cell _ _ _ xa)) (exist _ y (atom_cell _ _ _ ya)) in
  basis_atom (piece_complex D new ntyped ng) basis (proj1_sig cell) /\
  forall V, In V (tree_vertices new) -> has_shape V = true ->
    piece_atom_labels D new ntyped ng basis
      (piece_component_from_labels D new ntyped ng (proj1_sig labels) (proj2 choices)) (root V) =
    desired (root V).
Proof.
  intros outer_kept inner_kept outer_read inner_read left_read right_read labels choices layout basis cell.
  destruct (assembly_plug_fixed_and_pad_labels D insert old new ityped otyped ig og ng ib ob ox iy n m
    outer inner plug outer_distinct inner_distinct distinct desired (left ++ right) prefix suffix order
    outer_kept inner_kept outer_read inner_read) as [fixed_match pad_match].
  exact (assembly_materialized_tensor_step D new ntyped ng (proj1_sig labels) desired left right tl tr
    prefix suffix order (proj1 choices) (proj2 choices) a b x y xa ya distinct
    fixed_match pad_match left_read right_read).
Qed.
