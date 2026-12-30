From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Peano_dec Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms Nu PlanarPieces SlotLabels SlotGeometry SlotAssemblyOrder SlotCoordinateFrontier SlotScheduledAtoms SlotAssemblyChoices SlotAtomLabels
  SlotPlugging SlotGeneration SlotAssemblyStep SlotAtomOperations.
Import ListNotations.

(* Local seeds are exactly edge units and atoms of corollas. Relating a
   positive corolla atom to its declaration is a separate semantic lemma. *)
Inductive slot_generated (D : look) :
  forall T (typed : planar D T) gap bound dimension,
    piece_cells D T typed gap bound dimension -> Prop :=
| generated_edge X typed gap bound (x : piece_cells D (Edge X) typed gap bound 0) :
    slot_generated D (Edge X) typed gap bound 0 x
| generated_corolla P pivot Y inputs typed gap bound dimension
    (x : piece_cells D (Vertex P pivot Y (map Edge inputs)) typed gap bound dimension) a :
    dc_degree a = dimension ->
    basis_atom (piece_complex D (Vertex P pivot Y (map Edge inputs)) typed gap) a (proj1_sig (snd x)) ->
    slot_generated D (Vertex P pivot Y (map Edge inputs)) typed gap bound dimension x
| generated_graft insert old new it ot nt slot outer_distinct inner_distinct distinct
    og ob n (x : piece_cells D old ot og ob n) ig ib m (y : piece_cells D insert it ig ib m)
    ng nb k (z : piece_cells D new nt ng nb k) :
    slot_generated D old ot og ob n x ->
    slot_generated D insert it ig ib m y ->
    geometric_atom_graft D insert old new it ot nt slot outer_distinct inner_distinct distinct
      og ob n x ig ib m y ng nb k z ->
    slot_generated D new nt ng nb k z
| generated_equal T typed gap bound n x y :
    slot_generated D T typed gap bound n x ->
    piece_cell_equal D T typed gap bound n x y ->
    slot_generated D T typed gap bound n y.

Theorem slot_generated_atom_repack D T typed gap bound n
    (x : piece_cells D T typed gap bound n) a
    (atom : basis_atom (piece_complex D T typed gap) a (proj1_sig (snd x)))
    (degree : n = dc_degree a) :
    slot_generated D T typed gap bound n x ->
    slot_generated D T typed gap bound (dc_degree a)
      (fst x, exist _ (proj1_sig (snd x)) (atom_cell _ _ _ atom)).
Proof.
  subst n.
  intro generated. eapply generated_equal; [exact generated|].
  split; [reflexivity|]. apply table_eq_refl.
Qed.

Theorem slot_generated_zero_repack D T typed gap bound a table fixed atom
    (zero : dc_degree a = 0) :
    slot_generated D T typed gap bound (dc_degree a)
      (fixed, exist _ table (atom_cell _ _ _ atom)) ->
    slot_generated D T typed gap bound 0
      (slot_atom_zero_cell D T typed gap bound a table fixed atom zero).
Proof.
  unfold slot_atom_zero_cell.
  generalize (atom_cell _ _ _ atom).
  revert zero.
  generalize (dc_degree a).
  intros n at_zero current reaches. destruct at_zero. exact reaches.
Qed.

Theorem slot_generated_follow_graft D insert old new it ot nt slot od id nd labels
    og ob n (x : piece_cells D old ot og ob n)
    ig ib m (y : piece_cells D insert it ig ib m) :
  slot_generated D old ot og ob n x ->
  slot_generated D insert it ig ib m y ->
  named_graft_exists D insert old new it ot nt slot od id nd labels og ob n x ig ib m y ->
  exists gap (bound : gap <= length (tree_inputs new)) basis table fixed
    (atom : basis_atom (piece_complex D new nt gap) basis table),
    slot_generated D new nt gap bound (dc_degree basis)
      (fixed, exist _ table (atom_cell _ _ _ atom)) /\
    named_slot_atom D new nt gap basis fixed labels.
Proof.
  intros old_built inner_built (gap & bound & k & result & basis & operation & atom & named & degree).
  exists gap, bound, basis, (proj1_sig (snd result)), (fst result), atom.
  split; [|exact named].
  eapply slot_generated_atom_repack; [symmetry; exact degree|].
  exact (generated_graft D insert old new it ot nt slot od id nd og ob n x ig ib m y gap bound k result old_built inner_built operation).
Qed.

Theorem slot_generated_atom_step D insert old new it ot nt (slot : slot_context insert old new)
    (od : NoDup (tree_vars old)) (id : NoDup (tree_vars insert)) (nd : NoDup (tree_vars new)) labels
    og ob ig ib a b x y ofix ifix
    (xa : basis_atom (piece_complex D old ot og) a x)
    (yb : basis_atom (piece_complex D insert it ig) b y) :
  named_slot_atom D old ot og a ofix labels ->
  named_slot_atom D insert it ig b ifix labels ->
  (dc_degree a <> 0 -> dc_degree b <> 0 ->
    slot_neighbouring_gaps (length (slot_inputs (slot_context_left slot))) (length (tree_inputs insert)) og ig) ->
  slot_generated D old ot og ob (dc_degree a) (ofix, exist _ x (atom_cell _ _ _ xa)) ->
  slot_generated D insert it ig ib (dc_degree b) (ifix, exist _ y (atom_cell _ _ _ yb)) ->
  exists gap (bound : gap <= length (tree_inputs new)) basis table fixed
    (atom : basis_atom (piece_complex D new nt gap) basis table),
    slot_generated D new nt gap bound (dc_degree basis)
      (fixed, exist _ table (atom_cell _ _ _ atom)) /\
    named_slot_atom D new nt gap basis fixed labels.
Proof.
  intros named_a named_b neighbour built_a built_b.
  destruct (named_graft_choose D insert old new it ot nt slot od id nd labels og ob ig ib
    a b x y ofix ifix xa yb named_a named_b neighbour)
    as [(zero & step)|[(zero & step)|(_ & _ & step)]].
  - eapply slot_generated_follow_graft; [exact built_a| |exact step].
    now apply slot_generated_zero_repack.
  - eapply slot_generated_follow_graft; [|exact built_b|exact step].
    now apply slot_generated_zero_repack.
  - eapply slot_generated_follow_graft; [exact built_a|exact built_b|exact step].
Qed.

Definition has_named_generated_atom D T (typed : planar D T) labels :=
  exists gap (bound : gap <= length (tree_inputs T)) basis table fixed
    (atom : basis_atom (piece_complex D T typed gap) basis table),
    slot_generated D T typed gap bound (dc_degree basis)
      (fixed, exist _ table (atom_cell _ _ _ atom)) /\
    named_slot_atom D T typed gap basis fixed labels.

Local Lemma empty_installed_children children offset :
  installed_children [] offset children = map Edge (map root children).
Proof. revert offset. induction children; intro offset; cbn; now rewrite ?IHchildren. Qed.

Theorem scheduled_named_generation D P pivot Y children
    (typed : planar D (Vertex P pivot Y children)) final_gap a fixed :
  let final := Vertex P pivot Y children in
  let labels := piece_atom_labels D final typed final_gap a fixed in
  NoDup (tree_vars final) -> pivot <= length children ->
  (forall i child, nth_error children i = Some child ->
    forall (child_typed : planar D child), has_named_generated_atom D child child_typed labels) ->
  forall prefix remaining,
    child_installation_order (assembly_positive_child D labels children) pivot (length children) =
      prefix ++ remaining ->
    forall (partial_typed : planar D (Vertex P pivot Y (installed_children (rev prefix) 0 children))),
      NoDup (tree_vars (Vertex P pivot Y (installed_children (rev prefix) 0 children))) ->
      has_named_generated_atom D _ partial_typed labels.
Proof.
  intros final labels distinct pivot_bound children_built prefix.
  induction prefix as [|i prefix IH] using rev_ind; intros remaining order partial_typed partial_distinct.
  - destruct (assembly_scheduled_partial_atom D P pivot Y children [] remaining typed final_gap a fixed
      partial_typed distinct partial_distinct pivot_bound order)
      as (gap & basis & component & table & bound & atom & named).
    exists gap, bound, basis, table, component, atom. split; [|exact named].
    cbn [rev] in *.
    remember (installed_children [] 0 children) as leaves eqn:leaves_eq in *.
    assert (corolla : leaves = map Edge (map root children)) by now rewrite leaves_eq, empty_installed_children.
    clear leaves_eq. subst leaves. eapply generated_corolla; [reflexivity|exact atom].
  - remember (rev (prefix ++ [i])) as done eqn:done_eq in *.
    assert (done_next : done = i :: rev prefix) by now rewrite done_eq, rev_app_distr.
    clear done_eq. subst done.
    rewrite <- app_assoc in order. cbn [app] in order.
    pose proof (child_installation_order_complete (assembly_positive_child D labels children)
      pivot (length children)) as permutation.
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
    { apply (connected_subtree_nodup child final); [|exact distinct].
      apply connected_in_branch with (T := child); [now apply nth_error_In in position|].
      apply connected_at_root, rooted_cut_reflexive. }
    destruct (IH (i :: remaining) order old_typed old_distinct)
      as (og & ob & oa & ox & ofix & oa_atom & built_a & names_a).
    destruct (children_built i child position child_typed)
      as (ig & ib & ia & ix & ifix & ia_atom & built_b & names_b).
    set (slot := proj1_sig (installed_children_slot_context P pivot Y children (rev prefix) i child
      pivot_bound fresh position)).
    eapply (slot_generated_atom_step D child _ _ child_typed old_typed partial_typed slot
      old_distinct child_distinct partial_distinct labels og ob ig ib oa ia ox ix ofix ifix oa_atom ia_atom);
      try eassumption.
    intros outer_positive inner_positive. unfold slot.
    eapply assembly_named_inputs_neighbour; try eassumption.
    apply Permutation_rev.
Qed.

Theorem every_atom_has_named_generation D T (typed : planar D T) final_gap a fixed :
  NoDup (tree_vars T) ->
  has_named_generated_atom D T typed (piece_atom_labels D T typed final_gap a fixed).
Proof.
  revert typed final_gap a fixed.
  induction T as [X|P pivot Y children children_IH] using nested_tree_ind;
    intros typed final_gap a fixed distinct.
  - assert (point_atom : basis_atom (piece_complex D (Edge X) typed 0) tt point_table).
    { exact (point_basis_atom tt). }
    exists 0, (Nat.le_0_l _), tt, point_table, tt, point_atom.
    split; [apply generated_edge|]. intros V bad. contradiction.
  - set (final := Vertex P pivot Y children).
    set (labels := piece_atom_labels D final typed final_gap a fixed).
    set (schedule := child_installation_order (assembly_positive_child D labels children) pivot (length children)).
    assert (pivot_bound : pivot <= length children) by (inversion typed; assumption).
    assert (children_built : forall i child, nth_error children i = Some child ->
      forall (child_typed : planar D child), has_named_generated_atom D child child_typed labels).
    { intros i child position child_typed.
      assert (child_distinct : NoDup (tree_vars child)).
      { apply (connected_subtree_nodup child final); [|exact distinct].
        apply connected_in_branch with (T := child); [now apply nth_error_In in position|].
        apply connected_at_root, rooted_cut_reflexive. }
      destruct (assembly_incoming_atom D P pivot Y children typed final_gap a fixed i child child_typed
        distinct child_distinct pivot_bound position)
        as (child_gap & child_basis & child_fixed & child_table & _ & atom & names).
      pose proof (proj1 (Forall_forall _ _) children_IH child (nth_error_In _ _ position)) as child_IH.
      destruct (child_IH child_typed child_gap child_basis child_fixed child_distinct)
        as (g & bound & basis & table & component & witness & generated & reads).
      exists g, bound, basis, table, component, witness. split; [exact generated|].
      intros V occurs shape. rewrite (reads V occurs shape). exact (names V occurs shape). }
    assert (all_installed : installed_children (rev schedule) 0 children = children).
    { apply installed_children_all. intros i [_ bounded]. apply (proj1 (in_rev schedule i)).
      unfold schedule. eapply Permutation_in; [apply child_installation_order_complete|].
      apply in_seq. split; [apply Nat.le_0_l|exact bounded]. }
    assert (order : schedule = schedule ++ []) by now rewrite app_nil_r.
    assert (step : forall (pt : planar D (Vertex P pivot Y (installed_children (rev schedule) 0 children))),
      NoDup (tree_vars (Vertex P pivot Y (installed_children (rev schedule) 0 children))) ->
      has_named_generated_atom D _ pt labels).
    { exact (scheduled_named_generation D P pivot Y children typed final_gap a fixed
        distinct pivot_bound children_built schedule [] order). }
    fold labels. revert step. rewrite all_installed. intro step. now apply step.
Qed.

Theorem every_positive_atom_generated D T typed final_gap final_bound a table fixed
    (atom : basis_atom (piece_complex D T typed final_gap) a table) :
  NoDup (tree_vars T) -> dc_degree a <> 0 ->
  slot_generated D T typed final_gap final_bound (dc_degree a)
    (fixed, exist _ table (atom_cell _ _ _ atom)).
Proof.
  intros distinct positive.
  set (labels := piece_atom_labels D T typed final_gap a fixed).
  assert (target_names : named_slot_atom D T typed final_gap a fixed labels) by (intros ? ? ?; reflexivity).
  destruct (named_slot_atom_positive D T typed final_gap a fixed labels distinct target_names positive)
    as (V & target_active & positive_label).
  destruct (every_atom_has_named_generation D T typed final_gap a fixed distinct)
    as (g & bound & basis & result_table & component & result_atom & generated & names).
  pose proof (proj1 (gap_factors_spec T final_gap V) target_active) as [annotated shape].
  assert (occurs : In V (tree_vertices T)).
  { apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T final_gap). }
  assert (result_active : In V (gap_factors T g)).
  { apply (assembly_positive_final_gap D T typed g basis component V distinct occurs shape).
    now rewrite (names V occurs shape). }
  pose proof (slot_factor_annotated _ _ _ target_active) as target_annotation.
  pose proof (slot_factor_annotated _ _ _ result_active) as result_annotation.
  assert (g_eq : g = final_gap).
  { eapply (slot_descriptor_gap_unique (slot_word T) 0 (vertex_slot_descriptor V)).
    - now rewrite vertex_slot_descriptor_has_shape.
    - now apply slot_roots_nodup.
    - exact result_annotation.
    - exact target_annotation. }
  subst g.
  assert (basis_eq : basis = a).
  { apply tensor_basis_names_inj.
    change (piece_basis_names D T typed final_gap basis = piece_basis_names D T typed final_gap a).
    destruct (piece_atom_labels_read_split D T typed final_gap basis component distinct) as [_ result].
    destruct (piece_atom_labels_read_split D T typed final_gap a fixed distinct) as [_ target].
    rewrite <- result, <- target. apply map_ext_in.
    intros W [at_gap shaped]%gap_factors_spec. apply names; [|exact shaped].
    apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T final_gap). }
  subst basis.
  assert (same_bound : bound = final_bound).
  { apply le_unique. }
  subst bound.
  eapply generated_equal; [exact generated|].
  apply (proj2 (assembly_named_atoms_equal D T typed final_gap final_bound (dc_degree a)
    (component, exist _ result_table (atom_cell _ _ _ result_atom))
    (fixed, exist _ table (atom_cell _ _ _ atom)) a a distinct result_atom atom names)).
Qed.
