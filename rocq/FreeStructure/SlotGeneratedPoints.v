From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Peano_dec Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms Nu PlanarPieces PlanarMaps
  SlotGeometry SlotLabels SlotAtomLabels SlotPlugging SlotAssemblyOrder SlotScheduledAtoms
  SlotCoordinateFrontier SlotAtomOperations SlotGeneration SlotAssemblyStep SlotAssemblyChoices SlotGeneratedAtoms.
Import ListNotations.

Definition has_named_generated_zero D T (typed : planar D T) labels gap (bound : gap <= length (tree_inputs T)) :=
  exists basis table fixed (atom : basis_atom (piece_complex D T typed gap) basis table),
    dc_degree basis = 0 /\
    slot_generated D T typed gap bound (dc_degree basis) (fixed, exist _ table (atom_cell _ _ _ atom)) /\
    named_slot_atom D T typed gap basis fixed labels.

Theorem generated_zero_graft_at D insert old new it ot nt (slot : slot_context insert old new)
    (od : NoDup (tree_vars old)) (id : NoDup (tree_vars insert)) (nd : NoDup (tree_vars new)) labels ng nb :
  (forall og ob, has_named_generated_zero D old ot labels og ob) ->
  (forall ig ib, has_named_generated_zero D insert it labels ig ib) ->
  has_named_generated_zero D new nt labels ng nb.
Proof.
  intros old_all inner_all.
  destruct (point_graft_gap_coverage insert old new slot ng nb) as [(og & ob & <-)|(ig & ib & <-)].
  - destruct (old_all og ob) as (a & x & ofix & xa & za & built_a & named_a).
    set (ib := Nat.le_0_l (length (tree_inputs insert))).
    destruct (inner_all 0 ib) as (b & y & ifix & yb & zb & built_b & named_b).
    set (point := slot_atom_zero_cell D insert it 0 ib b y ifix yb zb).
    assert (point_named : named_slot_point D insert it 0 ib point labels)
      by (apply named_slot_atom_zero_point; assumption).
    assert (point_generated : slot_generated D insert it 0 ib 0 point)
      by (now apply slot_generated_zero_repack).
    destruct (slot_outer_named_atom D insert old new it ot nt slot od id nd labels 0 og ib ob nb
      a x ofix xa point named_a point_named) as (c & atom & named & degree).
    pose (outer := (ofix, exist _ x (atom_cell _ _ _ xa)) : piece_cells D old ot og ob (dc_degree a)).
    set (result := slot_plug_outer D insert old new it ot nt slot 0 og ib ob nb (dc_degree a) outer point od id nd).
    assert (constructed : slot_generated D new nt (outer_image slot og) nb (dc_degree a) result).
    { eapply (generated_graft D insert old new it ot nt slot od id nd og ob (dc_degree a) outer
        0 ib 0 point); [exact built_a|exact point_generated|apply atom_graft_outer]. }
    exists c, (proj1_sig (snd result)), (fst result), atom.
    split; [now rewrite degree|]. split; [|exact named].
    eapply slot_generated_atom_repack; [symmetry; exact degree|exact constructed].
  - destruct (inner_all ig ib) as (b & y & ifix & yb & zb & built_b & named_b).
    set (ob := Nat.le_0_l (length (tree_inputs old))).
    destruct (old_all 0 ob) as (a & x & ofix & xa & za & built_a & named_a).
    set (point := slot_atom_zero_cell D old ot 0 ob a x ofix xa za).
    assert (point_named : named_slot_point D old ot 0 ob point labels)
      by (apply named_slot_atom_zero_point; assumption).
    assert (point_generated : slot_generated D old ot 0 ob 0 point)
      by (now apply slot_generated_zero_repack).
    destruct (slot_inner_named_atom D insert old new it ot nt slot od id nd labels ig 0 ib ob nb
      b y ifix yb point named_b point_named) as (c & atom & named & degree).
    pose (inner := (ifix, exist _ y (atom_cell _ _ _ yb)) : piece_cells D insert it ig ib (dc_degree b)).
    set (result := slot_plug_inner D insert old new it ot nt slot ig 0 ib ob nb (dc_degree b) point inner od id nd).
    assert (constructed : slot_generated D new nt (inner_image slot ig) nb (dc_degree b) result).
    { eapply (generated_graft D insert old new it ot nt slot od id nd 0 ob 0 point
        ig ib (dc_degree b) inner); [exact point_generated|exact built_b|apply atom_graft_inner]. }
    exists c, (proj1_sig (snd result)), (fst result), atom.
    split; [now rewrite degree|]. split; [|exact named].
    eapply slot_generated_atom_repack; [symmetry; exact degree|exact constructed].
Qed.


Definition shaped_zero_labels D T labels :=
  forall V, In V (tree_vertices T) -> has_shape V = true -> vertex_zero_at D (labels (root V)) V.

Lemma assembly_zero_labels_restrict D T U labels :
  shaped_zero_labels D T labels ->
  (forall V, In V (tree_vertices U) -> has_shape V = true ->
    exists W, In W (tree_vertices T) /\ vertex_slot_descriptor V = vertex_slot_descriptor W) ->
  shaped_zero_labels D U labels.
Proof.
  intros valid occurs V vertex shape.
  destruct (occurs V vertex shape) as (W & in_final & same).
  assert (roots : root V = root W) by now apply SlotAtoms.vertex_slot_descriptor_root.
  assert (variables : vertex_variables V = vertex_variables W).
  { destruct V, W; cbn [vertex_slot_descriptor slot_item_of vertex_variables] in *;
      try discriminate; congruence. }
  assert (shape_w : has_shape W = true).
  { now rewrite <- vertex_slot_descriptor_has_shape, <- same, vertex_slot_descriptor_has_shape. }
  destruct (valid W in_final shape_w) as [known zero]. unfold vertex_zero_at.
  now rewrite roots, variables.
Qed.

Lemma assembly_zero_atom_exists D T typed labels gap :
  NoDup (tree_vars T) -> shaped_zero_labels D T labels ->
  exists basis table component (atom : basis_atom (piece_complex D T typed gap) basis table),
    dc_degree basis = 0 /\ named_slot_atom D T typed gap basis component labels.
Proof.
  intros distinct valid.
  assert (active : Forall (fun V => In (labels (root V)) (vertex_variables V)) (gap_factors T gap)).
  { apply Forall_forall. intros V [annotated shape]%gap_factors_spec.
    assert (occurs : In V (tree_vertices T)).
    { apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T gap). }
    exact (proj1 (valid V occurs shape)). }
  assert (fixed : Forall (fun V => vertex_zero_at D (labels (root V)) V) (gap_fixed T gap)).
  { apply Forall_forall. intros V (i & annotated & shape & _)%gap_fixed_spec.
    apply valid; [|exact shape].
    apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T i). }
  destruct (assembly_named_atom_exists D T typed gap labels active fixed distinct)
    as (basis & table & atom & named).
  exists basis, table, (piece_component_from_labels D T typed gap labels fixed), atom.
  split; [|exact named].
  rewrite (named_slot_atom_degree D T typed gap basis _ labels distinct named).
  assert (zero_on_active : forall V, In V (gap_factors T gap) -> levels (D (labels (root V))) = 0).
  { intros V [annotated shape]%gap_factors_spec.
    assert (occurs : In V (tree_vertices T)).
    { apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T gap). }
    exact (proj2 (valid V occurs shape)). }
  assert (zero_sum : forall vs, (forall V, In V vs -> levels (D (labels (root V))) = 0) ->
    fold_right (fun V n => levels (D (labels (root V))) + n) 0 vs = 0).
  { induction vs as [|V vs IH]; intros zero; [reflexivity|].
    cbn. rewrite (zero V) by now left. cbn. apply IH. intros W member. apply zero. now right. }
  now apply zero_sum.
Qed.

Local Lemma empty_installed_zero children offset :
  installed_children [] offset children = map Edge (map root children).
Proof. revert offset. induction children; intro offset; cbn; now rewrite ?IHchildren. Qed.

Lemma scheduled_zero_generation D P pivot Y children (typed : planar D (Vertex P pivot Y children)) labels :
  NoDup (tree_vars (Vertex P pivot Y children)) -> pivot <= length children ->
  shaped_zero_labels D (Vertex P pivot Y children) labels ->
  (forall i child, nth_error children i = Some child ->
    forall (child_typed : planar D child) ig ib, has_named_generated_zero D child child_typed labels ig ib) ->
  forall prefix remaining,
    child_installation_order (fun _ => false) pivot (length children) = prefix ++ remaining ->
    forall (partial_typed : planar D (Vertex P pivot Y (installed_children (rev prefix) 0 children))),
      NoDup (tree_vars (Vertex P pivot Y (installed_children (rev prefix) 0 children))) ->
      forall gap bound, has_named_generated_zero D _ partial_typed labels gap bound.
Proof.
  intros distinct pivot_bound zero children_built prefix.
  induction prefix as [|i prefix IH] using rev_ind; intros remaining order partial_typed partial_distinct gap bound.
  - assert (valid : shaped_zero_labels D (Vertex P pivot Y (installed_children [] 0 children)) labels).
    { eapply assembly_zero_labels_restrict; [exact zero|].
      intros V occurs shape. exact (assembly_partial_descriptors_restrict P pivot Y children []
        V pivot_bound occurs shape). }
    destruct (assembly_zero_atom_exists D _ partial_typed labels gap partial_distinct valid)
      as (basis & table & component & atom & degree & named).
    exists basis, table, component, atom. split; [exact degree|]. split; [|exact named].
    cbn [rev] in *.
    remember (installed_children [] 0 children) as leaves eqn:leaves_eq in *.
    assert (corolla : leaves = map Edge (map root children)) by now rewrite leaves_eq, empty_installed_zero.
    clear leaves_eq. subst leaves. eapply generated_corolla; [reflexivity|exact atom].
  - remember (rev (prefix ++ [i])) as done eqn:done_eq in *.
    assert (done_next : done = i :: rev prefix) by now rewrite done_eq, rev_app_distr.
    clear done_eq. subst done.
    rewrite <- app_assoc in order. cbn [app] in order.
    pose proof (child_installation_order_complete (fun _ => false) pivot (length children)) as permutation.
    rewrite order in permutation.
    assert (position_valid : i < length children).
    { assert (occurs : In i (prefix ++ i :: remaining)) by (apply in_or_app; right; now left).
      apply (Permutation_in i (Permutation_sym permutation)) in occurs.
      apply in_seq in occurs. exact (proj2 occurs). }
    destruct (nth_error children i) as [child|] eqn:position.
    2: apply nth_error_None in position; lia.
    assert (fresh : ~ In i (rev prefix)).
    { pose proof (Permutation_NoDup permutation (seq_NoDup (length children) 0)) as unique.
      intro occurs. apply (NoDup_remove_2 prefix remaining i unique), in_or_app. left.
      now apply <- in_rev. }
    destruct (installed_children_next D P pivot Y children (rev prefix) i child typed distinct fresh position)
      as (_ & old_typed & _ & old_distinct & _).
    assert (child_typed : planar D child).
    { inversion typed as [|? ? ? ? _ _ _ branch_typed]; subst.
      apply (proj1 (Forall_forall _ _) branch_typed). now apply nth_error_In in position. }
    assert (child_distinct : NoDup (tree_vars child)).
    { apply (connected_subtree_nodup child (Vertex P pivot Y children)); [|exact distinct].
      apply connected_in_branch with (T := child); [now apply nth_error_In in position|].
      apply connected_at_root, rooted_cut_reflexive. }
    set (slot := proj1_sig (installed_children_slot_context P pivot Y children (rev prefix) i child
      pivot_bound fresh position)).
    exact (generated_zero_graft_at D child _ _ child_typed old_typed partial_typed slot
      old_distinct child_distinct partial_distinct labels gap bound
      (IH (i :: remaining) order old_typed old_distinct) (children_built i child position child_typed)).
Qed.

Theorem every_named_zero_generated D T (typed : planar D T) labels :
  NoDup (tree_vars T) -> shaped_zero_labels D T labels ->
  forall gap bound, has_named_generated_zero D T typed labels gap bound.
Proof.
  revert typed labels.
  induction T as [X|P pivot Y children children_IH] using nested_tree_ind;
    intros typed labels distinct zero gap bound.
  - assert (atom : basis_atom (piece_complex D (Edge X) typed gap) tt point_table).
    { exact (point_basis_atom tt). }
    exists tt, point_table, tt, atom. split; [reflexivity|].
    split; [apply generated_edge|]. intros V bad. contradiction.
  - set (final := Vertex P pivot Y children).
    set (schedule := child_installation_order (fun _ => false) pivot (length children)).
    assert (pivot_bound : pivot <= length children) by (inversion typed; assumption).
    assert (children_built : forall i child, nth_error children i = Some child ->
      forall (child_typed : planar D child) ig ib, has_named_generated_zero D child child_typed labels ig ib).
    { intros i child position child_typed ig ib.
      assert (child_distinct : NoDup (tree_vars child)).
      { apply (connected_subtree_nodup child final); [|exact distinct].
        apply connected_in_branch with (T := child); [now apply nth_error_In in position|].
        apply connected_at_root, rooted_cut_reflexive. }
      pose proof (proj1 (Forall_forall _ _) children_IH child (nth_error_In _ _ position)) as child_IH.
      apply child_IH; [exact child_distinct|].
      eapply assembly_zero_labels_restrict; [exact zero|].
      intros V occurs shape.
      destruct (assembly_shape_annotated child V occurs shape) as (g & annotation).
      assert (final_annotation :
        In (assembly_anchor_gap (tree_child_arity children) pivot (assembly_child i g),
          vertex_slot_descriptor V) (slot_shapes_at 0 (slot_word final))).
      { apply slot_vertex_shapes_anchor; [exact pivot_bound|].
        exists (assembly_child i g). split; [reflexivity|now exists child]. }
      apply slot_shapes_in_word in final_annotation.
      destruct (vertex_slot_descriptor_origin final (vertex_slot_descriptor V)
        ltac:(now rewrite vertex_slot_descriptor_has_shape) final_annotation) as (W & inside & equal).
      exists W. split; [exact inside|symmetry; exact equal]. }
    assert (all_installed : installed_children (rev schedule) 0 children = children).
    { apply installed_children_all. intros i [_ bounded]. apply (proj1 (in_rev schedule i)).
      unfold schedule. eapply Permutation_in; [apply child_installation_order_complete|].
      apply in_seq. split; [apply Nat.le_0_l|exact bounded]. }
    assert (order : schedule = schedule ++ []) by now rewrite app_nil_r.
    assert (step : forall (pt : planar D (Vertex P pivot Y (installed_children (rev schedule) 0 children))),
      NoDup (tree_vars (Vertex P pivot Y (installed_children (rev schedule) 0 children))) ->
      forall gap bound, has_named_generated_zero D _ pt labels gap bound).
    { exact (scheduled_zero_generation D P pivot Y children typed labels
        distinct pivot_bound zero children_built schedule [] order). }
    fold final. revert step. rewrite all_installed. intro step. now apply step.
Qed.

Theorem every_zero_atom_generated D T typed gap bound a table fixed
    (atom : basis_atom (piece_complex D T typed gap) a table) :
  NoDup (tree_vars T) -> dc_degree a = 0 ->
  slot_generated D T typed gap bound (dc_degree a)
    (fixed, exist _ table (atom_cell _ _ _ atom)).
Proof.
  intros distinct at_zero.
  set (labels := piece_atom_labels D T typed gap a fixed).
  set (point := slot_atom_zero_cell D T typed gap bound a table fixed atom at_zero).
  assert (point_names : named_slot_point D T typed gap bound point labels).
  { apply named_slot_atom_zero_point; [exact distinct|]. intros ? ? ?. reflexivity. }
  assert (zero : shaped_zero_labels D T labels).
  { intros V occurs shape.
    pose proof (piece_labels_at_root_zero D T typed gap bound point distinct V occurs) as vertex.
    now rewrite (point_names V occurs shape) in vertex. }
  destruct (every_named_zero_generated D T typed labels distinct zero gap bound)
    as (basis & result_table & component & result_atom & _ & generated & names).
  assert (basis_eq : basis = a).
  { apply tensor_basis_names_inj.
    change (piece_basis_names D T typed gap basis = piece_basis_names D T typed gap a).
    destruct (piece_atom_labels_read_split D T typed gap basis component distinct) as [_ result].
    destruct (piece_atom_labels_read_split D T typed gap a fixed distinct) as [_ target].
    rewrite <- result, <- target. apply map_ext_in.
    intros W [at_gap shaped]%gap_factors_spec. apply names; [|exact shaped].
    apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T gap). }
  subst basis.
  eapply generated_equal; [exact generated|].
  apply (proj2 (assembly_named_atoms_equal D T typed gap bound (dc_degree a)
    (component, exist _ result_table (atom_cell _ _ _ result_atom))
    (fixed, exist _ table (atom_cell _ _ _ atom)) a a distinct result_atom atom names)).
Qed.

Theorem every_piece_atom_generated D T typed gap bound a table fixed
    (atom : basis_atom (piece_complex D T typed gap) a table) :
  NoDup (tree_vars T) ->
  slot_generated D T typed gap bound (dc_degree a)
    (fixed, exist _ table (atom_cell _ _ _ atom)).
Proof.
  intro distinct. destruct (Nat.eq_dec (dc_degree a) 0).
  - now apply every_zero_atom_generated.
  - now apply every_positive_atom_generated.
Qed.
