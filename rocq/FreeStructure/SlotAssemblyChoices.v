From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms PlanarPieces SlotGeometry SlotLabels
  SlotAtomLabels SlotAssemblyOrder SlotPlugging SlotCoordinateFrontier SlotScheduledAtoms SlotAtomOperations.
Import ListNotations.

Theorem assembly_incoming_positive_gap D P pivot Y children
    (typed : planar D (Vertex P pivot Y children)) final_gap a fixed i child V local :
  let final := Vertex P pivot Y children in
  let labels := piece_atom_labels D final typed final_gap a fixed in
  NoDup (tree_vars final) -> pivot <= length children ->
  nth_error children i = Some child ->
  In V (gap_factors child local) -> levels (D (labels (root V))) <> 0 ->
  assembly_positive_child D labels children i = true /\
    assembly_anchor_gap (tree_child_arity children) pivot (assembly_child i local) = final_gap.
Proof.
  intros final labels distinct bound at_i in_gap positive.
  pose proof (slot_factor_annotated child local V in_gap) as local_annotation.
  pose proof (proj2 (proj1 (gap_factors_spec child local V) in_gap)) as shape.
  assert (descriptor_shape : slot_has_shape (vertex_slot_descriptor V) = true)
    by now rewrite vertex_slot_descriptor_has_shape.
  split.
  - eapply assembly_positive_child_at; [exact at_i|exact descriptor_shape| |exact local_annotation].
    now rewrite assembly_descriptor_reads_root.
  - assert (final_annotation :
      In (assembly_anchor_gap (tree_child_arity children) pivot (assembly_child i local),
          vertex_slot_descriptor V) (slot_shapes_at 0 (slot_word final))).
    { apply slot_vertex_shapes_anchor; [exact bound|].
      exists (assembly_child i local). split; [reflexivity|now exists child]. }
    pose proof (slot_shapes_in_word _ _ _ _ final_annotation) as occurs.
    destruct (vertex_slot_descriptor_origin final _ descriptor_shape occurs) as (W & belongs & same).
    assert (active : In W (gap_factors final final_gap)).
    { eapply (assembly_positive_final_gap D final typed final_gap a fixed W); try eassumption.
      - now rewrite <- vertex_slot_descriptor_has_shape, same.
      - now rewrite (SlotAtoms.vertex_slot_descriptor_root W V same). }
    pose proof (slot_factor_annotated final final_gap W active) as annotated. rewrite same in annotated.
    exact (slot_descriptor_gap_unique (slot_word final) 0 (vertex_slot_descriptor V) _ _
      descriptor_shape (slot_roots_nodup final distinct) final_annotation annotated).
Qed.

Theorem assembly_incoming_atom D P pivot Y children
    (typed : planar D (Vertex P pivot Y children)) final_gap a fixed i child
    (child_typed : planar D child) :
  let final := Vertex P pivot Y children in
  let labels := piece_atom_labels D final typed final_gap a fixed in
  NoDup (tree_vars final) -> NoDup (tree_vars child) -> pivot <= length children ->
  nth_error children i = Some child ->
  exists gap (basis : dc_basis (piece_complex D child child_typed gap))
    (component : piece_components D child child_typed gap) table,
    gap <= length (tree_inputs child) /\ basis_atom (piece_complex D child child_typed gap) basis table /\
    named_slot_atom D child child_typed gap basis component labels.
Proof.
  intros final labels distinct child_distinct bound position.
  assert (corresponds : forall V, In V (tree_vertices child) -> has_shape V = true ->
    exists W, In W (tree_vertices final) /\ vertex_slot_descriptor V = vertex_slot_descriptor W).
  { intros V occurs shape.
    destruct (assembly_shape_annotated child V occurs shape) as (g & annotation).
    assert (final_annotation :
      In (assembly_anchor_gap (tree_child_arity children) pivot (assembly_child i g),
          vertex_slot_descriptor V) (slot_shapes_at 0 (slot_word final))).
    { apply slot_vertex_shapes_anchor; [exact bound|].
      exists (assembly_child i g). split; [reflexivity|now exists child]. }
    apply slot_shapes_in_word in final_annotation.
    destruct (vertex_slot_descriptor_origin final (vertex_slot_descriptor V)
      ltac:(now rewrite vertex_slot_descriptor_has_shape) final_annotation) as (W & inside & equal).
    exists W. split; [exact inside|symmetry; exact equal]. }
  assert (gap_exists : exists gap, gap <= length (tree_inputs child) /\
    forall V, In V (tree_vertices child) -> has_shape V = true -> levels (D (labels (root V))) <> 0 ->
        In V (gap_factors child gap)).
  { set (test := fun V => has_shape V && negb (levels (D (labels (root V))) =? 0)).
    destruct (existsb test (tree_vertices child)) eqn:any_positive.
    - apply existsb_exists in any_positive as (W & occurs_w & positive).
      unfold test in positive. apply Bool.andb_true_iff in positive as [shape_w positive_w].
      apply Bool.negb_true_iff, Nat.eqb_neq in positive_w.
      destruct (assembly_shape_annotated child W occurs_w shape_w) as (gap & annotated).
      exists gap. split.
      + rewrite <- slot_inputs_exact. exact (proj2 (slot_shape_gap_bound _ _ _ _ annotated)).
      + intros V occurs shape positive_v.
        destruct (assembly_shape_annotated child V occurs shape) as (local & present).
        pose proof (assembly_annotation_active child W gap child_distinct occurs_w shape_w annotated) as active_w.
        pose proof (assembly_annotation_active child V local child_distinct occurs shape present) as active_v.
        destruct (assembly_incoming_positive_gap D P pivot Y children typed final_gap a fixed i child W gap
          distinct bound position active_w positive_w) as [_ final_w].
        destruct (assembly_incoming_positive_gap D P pivot Y children typed final_gap a fixed i child V local
          distinct bound position active_v positive_v) as [_ final_v].
        cbn [assembly_anchor_gap] in final_w, final_v.
        assert (local = gap) by lia. now subst local.
    - exists 0. split; [apply Nat.le_0_l|].
      intros V occurs shaped positive_v. exfalso.
      assert (yes : existsb test (tree_vertices child) = true).
      { apply existsb_exists. exists V. split; [exact occurs|].
        unfold test. rewrite shaped. cbn. now apply Bool.negb_true_iff, Nat.eqb_neq. }
      congruence. }
  destruct gap_exists as (gap & gap_bound & positive_at_gap).
  destruct (assembly_restrict_atom_labels D final typed final_gap a fixed child gap
    distinct child_distinct corresponds positive_at_gap) as [active fixed_zero].
  destruct (assembly_named_atom_exists D child child_typed gap labels active fixed_zero child_distinct)
    as (basis & table & atom & reads).
  exists gap, basis, (piece_component_from_labels D child child_typed gap labels fixed_zero), table.
  now split; [exact gap_bound|].
Qed.

Theorem assembly_named_inputs_neighbour D P pivot Y children prefix done i pending child
    (typed : planar D (Vertex P pivot Y children)) final_gap a fixed
    (partial_typed : planar D (Vertex P pivot Y (installed_children done 0 children)))
    (child_typed : planar D child) og ig outer_basis inner_basis outer_fixed inner_fixed
    (pivot_bound : pivot <= length children) fresh position :
  let final := Vertex P pivot Y children in
  let partial := Vertex P pivot Y (installed_children done 0 children) in
  let labels := piece_atom_labels D final typed final_gap a fixed in
  let slot := proj1_sig (installed_children_slot_context P pivot Y children done i child pivot_bound fresh position) in
  NoDup (tree_vars final) -> NoDup (tree_vars partial) -> NoDup (tree_vars child) ->
  child_installation_order (assembly_positive_child D labels children) pivot (length children) =
    prefix ++ i :: pending ->
  Permutation prefix done ->
  named_slot_atom D partial partial_typed og outer_basis outer_fixed labels ->
  named_slot_atom D child child_typed ig inner_basis inner_fixed labels ->
  dc_degree outer_basis <> 0 -> dc_degree inner_basis <> 0 ->
  slot_neighbouring_gaps (length (slot_inputs (slot_context_left slot))) (length (tree_inputs child)) og ig.
Proof.
  intros final partial labels slot final_distinct partial_distinct child_distinct order history outer_named inner_named outer_positive inner_positive.
  destruct (named_slot_atom_positive D partial partial_typed og outer_basis outer_fixed labels
    partial_distinct outer_named outer_positive) as (V & active_v & positive_v).
  destruct (named_slot_atom_positive D child child_typed ig inner_basis inner_fixed labels
    child_distinct inner_named inner_positive) as (W & active_w & positive_w).
  pose proof (slot_factor_annotated partial og V active_v) as v_at.
  pose proof (proj2 (proj1 (gap_factors_spec partial og V) active_v)) as v_shape.
  destruct (assembly_positive_partial_anchor D P pivot Y children done typed final_gap a fixed V og
    final_distinct pivot_bound v_shape positive_v v_at) as (anchor & at_outer & at_final & outer_provenance).
  destruct (assembly_incoming_positive_gap D P pivot Y children typed final_gap a fixed i child W ig
    final_distinct pivot_bound position active_w positive_w) as [selected incoming_final].
  assert (incoming_bound : ig <= length (tree_inputs child)).
  { pose proof (slot_factor_annotated child ig W active_w) as at_ig.
    rewrite <- slot_inputs_exact. exact (proj2 (slot_shape_gap_bound _ _ _ _ at_ig)). }
  rewrite <- at_outer. unfold slot.
  eapply installed_children_slot_neighbours; try eassumption.
  - eapply assembly_named_anchor_installed with (descriptor := vertex_slot_descriptor V).
    + now rewrite vertex_slot_descriptor_has_shape.
    + now rewrite assembly_descriptor_reads_root.
    + exact outer_provenance.
  - now rewrite at_final, <- incoming_final.
Qed.

Theorem point_graft_gap_coverage insert old new (slot : slot_context insert old new) g :
  g <= length (tree_inputs new) ->
  (exists og, og <= length (tree_inputs old) /\ outer_image slot og = g) \/
  (exists ig, ig <= length (tree_inputs insert) /\ inner_image slot ig = g).
Proof.
  intro bound.
  pose proof (slot_context_input_lengths insert old new slot) as [old_length new_length].
  set (h := length (slot_inputs (slot_context_left slot))) in *.
  set (a := length (tree_inputs insert)) in *.
  destruct (Nat.le_gt_cases g h) as [before|after].
  - left. exists g. split; [lia|].
    unfold outer_image, outer_gap_image. fold h a.
    assert ((g <=? h) = true) by now apply Nat.leb_le. now rewrite H.
  - destruct (Nat.le_gt_cases g (h + a)) as [inside|outside].
    + right. exists (g - h). split; [lia|]. unfold inner_image. fold h. lia.
    + left. exists (S (g - a)). split; [lia|].
      unfold outer_image, outer_gap_image. fold h a.
      assert ((S (g - a) <=? h) = false) by (apply Nat.leb_gt; lia).
      rewrite H. lia.
Qed.
