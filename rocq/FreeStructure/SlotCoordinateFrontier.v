From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms Nu PlanarComplexOrder PlanarPieces PlanarMaps SlotAtoms SlotAtomLabels SlotGeometry SlotLabels SlotAssemblyOrder.
Import ListNotations.

Lemma tree_child_prefix_succ child children i :
  child_prefix_arity (tree_child_arity (child :: children)) (S i) =
  length (tree_inputs child) + child_prefix_arity (tree_child_arity children) i.
Proof.
  induction i as [|i IH]; [now cbn; rewrite Nat.add_0_r|].
  change (child_prefix_arity (tree_child_arity (child :: children)) (S i) +
    tree_child_arity (child :: children) (S i) =
    length (tree_inputs child) +
      (child_prefix_arity (tree_child_arity children) i + tree_child_arity children i)).
  rewrite IH. change (tree_child_arity (child :: children) (S i)) with (tree_child_arity children i).
  lia.
Qed.

Theorem slot_forest_shapes_anchor children offset gap descriptor :
  In (gap, descriptor) (slot_shapes_at offset (slot_forest_word children)) <->
  exists i child local,
    nth_error children i = Some child /\
    In (local, descriptor) (slot_shapes_at 0 (slot_word child)) /\
    gap = offset + child_prefix_arity (tree_child_arity children) i + local.
Proof.
  revert offset gap. induction children as [|head tail IH]; intros offset gap.
  - split; [contradiction|]. intros (i & child & local & found & _). destruct i; discriminate.
  - change (slot_forest_word (head :: tail)) with (slot_word head ++ slot_forest_word tail).
    rewrite slot_shapes_app, slot_inputs_exact, in_app_iff, IH.
    assert (head_iff : In (gap, descriptor) (slot_shapes_at offset (slot_word head)) <->
      exists local, In (local, descriptor) (slot_shapes_at 0 (slot_word head)) /\ gap = offset + local).
    { rewrite <- (Nat.add_0_r offset) at 1. rewrite slot_shapes_shift, in_map_iff.
      split.
      - intros ([local item] & same & inside). cbn in same. inversion same; subst. now exists local.
      - intros (local & inside & ->). exists (local, descriptor). auto. }
    rewrite head_iff. split.
    + intros [(local & inside & ->)|(i & child & local & at_i & inside & ->)].
      * exists 0, head, local. cbn [nth_error child_prefix_arity]. now rewrite Nat.add_0_r.
      * exists (S i), child, local. cbn [nth_error]. rewrite tree_child_prefix_succ.
        split; [exact at_i|split; [exact inside|lia]].
    + intros ([|i] & child & local & found & inside & same).
      * cbn [nth_error] in found. inversion found; subst child. left. exists local.
        cbn [child_prefix_arity] in same. rewrite Nat.add_0_r in same. auto.
      * cbn [nth_error] in found. rewrite tree_child_prefix_succ in same.
        right. exists i, child, local. split; [exact found|split; [exact inside|lia]].
Qed.

Lemma tree_child_prefix_inputs children i :
  i <= length children ->
  child_prefix_arity (tree_child_arity children) i = length (flat_map tree_inputs (firstn i children)).
Proof.
  revert i. induction children as [|child children IH]; intros [|i] bounded; try reflexivity.
  - cbn in bounded. lia.
  - rewrite tree_child_prefix_succ, IH by (cbn in bounded; lia).
    cbn [firstn flat_map]. now rewrite length_app.
Qed.

Theorem slot_vertex_shapes_anchor P pivot Y children gap descriptor :
  pivot <= length children ->
  In (gap, descriptor) (slot_shapes_at 0 (slot_word (Vertex P pivot Y children))) <->
  exists anchor, assembly_anchor_gap (tree_child_arity children) pivot anchor = gap /\
    match anchor with
    | assembly_parent => descriptor = slot_shape P pivot Y (map root children)
    | assembly_child i local =>
        exists child, nth_error children i = Some child /\
          In (local, descriptor) (slot_shapes_at 0 (slot_word child))
    end.
Proof.
  intro bound.
  assert (split_membership :
    In (gap, descriptor) (slot_shapes_at 0 (slot_word (Vertex P pivot Y children))) <->
    (gap, descriptor) = (child_prefix_arity (tree_child_arity children) pivot,
        slot_shape P pivot Y (map root children)) \/
    In (gap, descriptor) (slot_shapes_at 0 (slot_forest_word children))).
  { pose proof (firstn_skipn pivot children) as children_split.
    rewrite slot_word_vertex, slot_shapes_app, slot_forest_inputs.
    rewrite tree_child_prefix_inputs by exact bound.
    replace (slot_forest_word children) with (slot_forest_word (firstn pivot children ++ skipn pivot children))
      by now rewrite children_split.
    rewrite slot_forest_app, slot_shapes_app, slot_forest_inputs.
    cbn [Nat.add slot_shapes_at]. rewrite !in_app_iff. cbn [In]. intuition congruence. }
  rewrite split_membership, slot_forest_shapes_anchor. split.
  - intros [parent|(i & child & local & found & present & ->)].
    + inversion parent. exists assembly_parent. cbn [assembly_anchor_gap]. auto.
    + exists (assembly_child i local). split; [reflexivity|]. now exists child.
  - intros ([|i local] & equal & position).
    + left. cbn [assembly_anchor_gap] in equal. congruence.
    + right. destruct position as (child & found & present).
      exists i, child, local. cbn [assembly_anchor_gap] in equal. auto.
Qed.

Lemma slot_factor_annotated T gap V :
  In V (gap_factors T gap) ->
  In (gap, vertex_slot_descriptor V) (slot_shapes_at 0 (slot_word T)).
Proof.
  intro in_factors.
  pose proof (in_map vertex_slot_descriptor _ _ in_factors) as present.
  assert (factor : In (vertex_slot_descriptor V) (slot_factors (slot_word T) gap))
    by (rewrite slot_factors_exact; exact present).
  unfold slot_factors in factor.
  apply in_map_iff in factor as ([g item] & equal & listed).
  apply filter_In in listed as [listed test]. cbn in equal, test.
  apply Bool.andb_true_iff in test as [_ test]. apply Nat.eqb_eq in test.
  now subst g item.
Qed.

Theorem slot_active_coordinate_anchor P pivot Y children gap V :
  pivot <= length children ->
  In V (gap_factors (Vertex P pivot Y children) gap) ->
  exists anchor, assembly_anchor_gap (tree_child_arity children) pivot anchor = gap /\
    match anchor with
    | assembly_parent => vertex_slot_descriptor V = slot_shape P pivot Y (map root children)
    | assembly_child i local =>
        exists child, nth_error children i = Some child /\
          In (local, vertex_slot_descriptor V) (slot_shapes_at 0 (slot_word child))
    end.
Proof.
  intros bound coordinate. apply slot_vertex_shapes_anchor; [exact bound|].
  now apply slot_factor_annotated.
Qed.

Local Lemma installed_children_lookup done offset children i child :
  nth_error children i = Some child ->
  nth_error (installed_children done offset children) i =
  Some (if in_dec Nat.eq_dec (offset + i) done then child else Edge (root child)).
Proof.
  revert offset i. induction children as [|head tail IH]; intros offset [|i] found; try discriminate.
  - cbn [nth_error] in found. inversion found; subst head. cbn [installed_children nth_error].
    now rewrite Nat.add_0_r.
  - cbn [installed_children nth_error] in *. rewrite IH by exact found.
    now rewrite Nat.add_succ_r.
Qed.

Local Lemma installed_children_roots done offset children :
  map root (installed_children done offset children) = map root children.
Proof.
  revert offset. induction children as [|child children IH]; intro offset; [reflexivity|].
  cbn [installed_children map]. rewrite IH. destruct (in_dec Nat.eq_dec offset done); reflexivity.
Qed.

Local Lemma installed_children_count done offset children :
  length (installed_children done offset children) = length children.
Proof. revert offset. induction children; intro offset; cbn; auto. Qed.

Lemma installed_children_coordinate_prefix done children j :
  j <= length children ->
  child_prefix_arity (tree_child_arity (installed_children done 0 children)) j =
  child_prefix_arity (partial_child_arity (tree_child_arity children) done) j.
Proof.
  induction j as [|j IH]; intro bound; [reflexivity|].
  cbn [child_prefix_arity]. rewrite IH by lia.
  destruct (nth_error children j) as [child|] eqn:position.
  2: apply nth_error_None in position; lia.
  unfold partial_child_arity.
  rewrite (tree_child_arity_at children j child position).
  pose proof (installed_children_lookup done 0 children j child position) as at_j.
  cbn [Nat.add] in at_j.
  rewrite (tree_child_arity_at _ _ _ at_j).
  destruct (in_dec Nat.eq_dec j done); reflexivity.
Qed.

Theorem materialized_slot_coordinate P pivot Y children done anchor descriptor :
  pivot <= length children ->
  (match anchor with
   | assembly_parent => descriptor = slot_shape P pivot Y (map root children)
   | assembly_child i local => In i done /\
       exists child, nth_error children i = Some child /\
         In (local, descriptor) (slot_shapes_at 0 (slot_word child))
   end) ->
  In (assembly_anchor_gap (partial_child_arity (tree_child_arity children) done) pivot anchor,
    descriptor) (slot_shapes_at 0 (slot_word (Vertex P pivot Y (installed_children done 0 children)))).
Proof.
  intros bound origin.
  apply slot_vertex_shapes_anchor; [now rewrite installed_children_count|].
  exists anchor. destruct anchor as [|i local]; cbn [assembly_anchor_gap] in *.
  - split; [now apply installed_children_coordinate_prefix|].
    now rewrite installed_children_roots.
  - destruct origin as (installed & child & found & inside).
    assert (i < length children) by (apply nth_error_Some; congruence).
    split; [now rewrite installed_children_coordinate_prefix by lia|].
    exists child. split; [|exact inside].
    rewrite (installed_children_lookup done 0 children i child found).
    cbn [Nat.add]. destruct (in_dec Nat.eq_dec i done); [reflexivity|contradiction].
Qed.

Lemma slot_shape_gap_bound offset word gap descriptor :
  In (gap, descriptor) (slot_shapes_at offset word) ->
  offset <= gap <= offset + length (slot_inputs word).
Proof.
  revert offset. induction word as [|[X|P g Y ins] word IH]; intros offset present.
  - contradiction.
  - change (offset <= gap <= offset + S (length (slot_inputs word))).
    apply IH in present. lia.
  - change (offset <= gap <= offset + length (slot_inputs word)).
    cbn [slot_shapes_at In] in present.
    destruct present as [equal|present]; [inversion equal; lia|now apply IH].
Qed.

Corollary materialized_active_slot_coordinate P pivot Y children done anchor descriptor :
  pivot <= length children -> slot_has_shape descriptor = true ->
  (match anchor with
   | assembly_parent => descriptor = slot_shape P pivot Y (map root children)
   | assembly_child i local => In i done /\
       exists child, nth_error children i = Some child /\
         In (local, descriptor) (slot_shapes_at 0 (slot_word child))
   end) ->
  In descriptor (slot_factors (slot_word (Vertex P pivot Y (installed_children done 0 children)))
    (assembly_anchor_gap (partial_child_arity (tree_child_arity children) done) pivot anchor)).
Proof.
  intros bound shape origin.
  pose proof (materialized_slot_coordinate P pivot Y children done anchor descriptor bound origin) as occurs.
  unfold slot_factors. apply in_map_iff.
  eexists (_, descriptor). split; [reflexivity|].
  apply filter_In. split; [exact occurs|]. cbn [fst snd]. now rewrite shape, Nat.eqb_refl.
Qed.

(* Both unary and binary plugging use this transport of coordinate names.
   The fixed and padded coordinates are furnished by the geometric plug. *)
Theorem slot_block_preserves_coordinate_names D given desired left right output tl tr tu
    prefix suffix
    (order : map vertex_slot_descriptor output =
       prefix ++ map vertex_slot_descriptor (left ++ right) ++ suffix)
    zeroes a b :
  (forall V, In (vertex_slot_descriptor V) (prefix ++ suffix) ->
    given (root V) = desired (root V)) ->
  tensor_basis_names D left tl a = map (fun V => desired (root V)) left ->
  tensor_basis_names D right tr b = map (fun V => desired (root V)) right ->
  tensor_basis_names D output tu
    (vertex_slot_basis D given left right output tl tr tu
      (vertex_slot_layout_block output (left ++ right) prefix suffix order) zeroes (a,b)) =
  map (fun V => desired (root V)) output.
Proof.
  intros pads left_match right_match.
  eapply vertex_slot_basis_names.
  - apply vertex_slot_layout_block_aligned.
  - now apply vertex_slot_layout_block_pads.
  - exact left_match.
  - exact right_match.
Qed.

Local Lemma map_agrees_at {A B} (f h : A -> B) xs V :
  map f xs = map h xs -> In V xs -> f V = h V.
Proof.
  induction xs as [|x xs IH]; [contradiction|].
  cbn. intros same [<-|inside]; injection same as head tail; auto.
Qed.

Lemma assembly_fixed_basis_from_labels_names D vs typed labels selected :
  fixed_basis_names D vs typed (fixed_basis_from_labels D vs typed labels selected) =
  map (fun V => labels (root V)) vs.
Proof.
  revert typed selected. induction vs as [|V vs IH]; intros typed selected; [reflexivity|].
  cbn [fixed_basis_names fixed_basis_from_labels map fst snd proj1_sig].
  rewrite IH. destruct V; [pose proof (Forall_inv typed); contradiction|].
  destruct (Forall_inv selected). reflexivity.
Qed.

Theorem assembly_point_from_labels_read D T typed gap bound labels active fixed :
  NoDup (tree_vars T) ->
  let x := piece_point_from_labels D T typed gap bound labels active fixed in
  forall V, In V (tree_vertices T) -> has_shape V = true ->
  piece_labels_at_root D T typed gap bound x (root V) = labels (root V).
Proof.
  intros distinct x V occurs shaped.
  pose proof (shaped_vertex_in_gap_partition T V gap occurs shaped) as [outside|inside]%in_app_or.
  - pose proof (piece_point_fixed_labels_read D T typed gap bound x distinct) as read.
    unfold x, piece_point_from_labels, piece_component_from_labels in read.
    cbn [piece_zero_cell fst] in read. rewrite assembly_fixed_basis_from_labels_names in read.
    exact (map_agrees_at (fun W => piece_labels_at_root D T typed gap bound x (root W))
      (fun W => labels (root W)) (gap_fixed T gap) V read outside).
  - pose proof (piece_point_from_labels_read D T typed gap bound labels active fixed distinct) as read.
    fold x in read. exact (map_agrees_at (fun W => piece_labels_at_root D T typed gap bound x (root W))
      (fun W => labels (root W)) (gap_factors T gap) V read inside).
Qed.

Theorem assembly_atom_face_fixed_label D T typed gap bound n
    (x : piece_cells D T typed gap bound n) a side V :
  NoDup (tree_vars T) -> In V (gap_fixed T gap) ->
  piece_labels_at_root D T typed gap bound (piece_point_face D T typed gap bound n side x) (root V) =
  piece_atom_labels D T typed gap a (fst x) (root V).
Proof.
  intros distinct outside.
  pose proof (piece_face_fixed_labels_read D T typed gap bound n side x distinct) as read.
  destruct (piece_atom_labels_read_split D T typed gap a (fst x) distinct) as [atom_read _].
  rewrite <- atom_read in read. exact (map_agrees_at
    (fun W => piece_labels_at_root D T typed gap bound (piece_point_face D T typed gap bound n side x) (root W))
    (fun W => piece_atom_labels D T typed gap a (fst x) (root W)) (gap_fixed T gap) V read outside).
Qed.

Theorem assembly_plug_unretained_label D insert old new ityped otyped ig og ib ob ox iy n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    plug outer_distinct inner_distinct distinct desired V :
  In V (tree_vertices new) -> has_shape V = true ->
  (ox = false \/ ~ In (root V) (map root (gap_factors old og))) ->
  (iy = false \/ ~ In (root V) (map root (gap_factors insert ig))) ->
  (forall W, In W (tree_vertices old) -> has_shape W = true ->
    (ox = false \/ In W (gap_fixed old og)) ->
    piece_labels_at_root D old otyped og ob (piece_point_face D old otyped og ob n false x) (root W) =
      desired (root W)) ->
  (forall W, In W (tree_vertices insert) -> has_shape W = true ->
    (iy = false \/ In W (gap_fixed insert ig)) ->
    piece_labels_at_root D insert ityped ig ib (piece_point_face D insert ityped ig ib m false y) (root W) =
      desired (root W)) ->
  proj1_sig (plug_piece_component_labels D insert old new ityped otyped ig og ib ob ox iy n m
     x y plug outer_distinct inner_distinct distinct) (root V) = desired (root V).
Proof.
  intros occurs shape no_outer no_inner old_names inner_names.
  rewrite (plug_piece_reference_at_unretained D insert old new ityped otyped ig og ib ob ox iy n m
    x y plug outer_distinct inner_distinct distinct V occurs shape no_outer no_inner).
  destruct (slot_descriptor_shaped_origin insert old new V plug distinct occurs shape)
    as (W & same & origin).
  assert (same_root : root V = root W).
  { now apply SlotAtoms.vertex_slot_descriptor_root; symmetry. }
  assert (shape_w : has_shape W = true).
  { rewrite <- vertex_slot_descriptor_has_shape, same, vertex_slot_descriptor_has_shape. exact shape. }
  unfold plug_piece_labels. cbn [proj1_sig]. unfold plug_word_labels.
  destruct (existsb (Nat.eqb (root V)) (slot_roots (slot_word insert))); rewrite same_root.
  - apply inner_names; [exact origin|exact shape_w|].
    destruct no_inner as [disabled|outside]; [now left|right].
    pose proof (shaped_vertex_in_gap_partition insert W ig origin shape_w) as [fixed|active]%in_app_or;
      [exact fixed|]. exfalso. apply outside. rewrite same_root. now apply in_map.
  - apply old_names; [exact origin|exact shape_w|].
    destruct no_outer as [disabled|outside]; [now left|right].
    pose proof (shaped_vertex_in_gap_partition old W og origin shape_w) as [fixed|active]%in_app_or;
      [exact fixed|]. exfalso. apply outside. rewrite same_root. now apply in_map.
Qed.

Theorem assembly_plug_fixed_and_pad_labels D insert old new ityped otyped ig og ng ib ob ox iy n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    plug outer_distinct inner_distinct distinct desired retained before after
    (order : map vertex_slot_descriptor (gap_factors new ng) =
      before ++ map vertex_slot_descriptor retained ++ after) :
  (ox = false \/ incl (map root (gap_factors old og)) (map root retained)) ->
  (iy = false \/ incl (map root (gap_factors insert ig)) (map root retained)) ->
  (forall W, In W (tree_vertices old) -> has_shape W = true ->
    (ox = false \/ In W (gap_fixed old og)) ->
    piece_labels_at_root D old otyped og ob (piece_point_face D old otyped og ob n false x) (root W) =
      desired (root W)) ->
  (forall W, In W (tree_vertices insert) -> has_shape W = true ->
    (iy = false \/ In W (gap_fixed insert ig)) ->
    piece_labels_at_root D insert ityped ig ib (piece_point_face D insert ityped ig ib m false y) (root W) =
      desired (root W)) ->
  let actual := proj1_sig (plug_piece_component_labels D insert old new ityped otyped ig og ib ob ox iy n m
    x y plug outer_distinct inner_distinct distinct) in
  (forall V, In V (gap_fixed new ng) -> actual (root V) = desired (root V)) /\
  (forall V, In V (vertex_slot_pads _ _
    (vertex_slot_layout_block (gap_factors new ng) retained before after order)) ->
    actual (root V) = desired (root V)).
Proof.
  intros outer_inside inner_inside outer_read inner_read actual.
  assert (label : forall V, In V (tree_vertices new) -> has_shape V = true ->
    ~ In (root V) (map root retained) -> actual (root V) = desired (root V)).
  { intros V occurs shape outside.
    eapply assembly_plug_unretained_label; try eassumption.
    - destruct outer_inside as [disabled|inside]; [now left|right]. auto.
    - destruct inner_inside as [disabled|inside]; [now left|right]. auto. }
  split.
  - intros V fixed.
    pose proof (gap_fixed_root_not_active new ng V distinct fixed) as not_active.
    apply gap_fixed_spec in fixed as (i & annotated & shape & _).
    apply label; [|exact shape|].
    + apply (Permutation_in _ (word_vertices_exact new)). now apply (gap_vertex_word new i).
    + intro retained_root. apply not_active.
      rewrite <- !slot_descriptor_roots in retained_root |- *.
      apply in_map_iff in retained_root as (item & same & retained_item).
      apply in_map_iff. exists item. split; [exact same|].
      rewrite order. apply in_or_app. right. now apply in_or_app; left.
  - intros V pad.
    pose proof (vertex_slot_pads_target _ _ _ _ pad) as active.
    apply gap_factors_spec in active as [annotated shape].
    apply label; [|exact shape|].
    + apply (Permutation_in _ (word_vertices_exact new)). now apply (gap_vertex_word new ng).
    + eapply slot_block_pad_root_not_retained; [|exact pad].
      now apply gap_factor_roots_nodup.
Qed.

Lemma assembly_layout_pad_labels from into (layout : vertex_slot_layout from into) actual desired :
  (forall V, In V (vertex_slot_pads _ _ layout) -> actual V = desired V) ->
  layout_pad_labels _ _ layout actual desired.
Proof.
  induction layout; intro read; cbn [layout_pad_labels vertex_slot_pads] in *.
  - exact I.
  - now apply IHlayout.
  - split; [apply read; now left|]. apply IHlayout. intros V inside. apply read. now right.
Qed.

Theorem assembly_block_coordinate_step D T typed gap labels desired left right tl tr
    prefix suffix (order : map vertex_slot_descriptor (gap_factors T gap) =
      prefix ++ map vertex_slot_descriptor (left ++ right) ++ suffix)
    active fixed a b
    (target_fixed : piece_components D T typed gap) :
  (forall V, In V (gap_fixed T gap) -> labels (root V) = desired (root V)) ->
  (forall V, In V (vertex_slot_pads _ _
    (vertex_slot_layout_block (gap_factors T gap) (left ++ right) prefix suffix order)) ->
    labels (root V) = desired (root V)) ->
  tensor_basis_names D left tl a = map (fun V => desired (root V)) left ->
  tensor_basis_names D right tr b = map (fun V => desired (root V)) right ->
  fixed_basis_names D _ (gap_fixed_typed D T gap typed) target_fixed =
    map (fun V => desired (root V)) (gap_fixed T gap) ->
  piece_component_from_labels D T typed gap labels fixed = target_fixed /\
  tensor_basis_names D (gap_factors T gap) (gap_factors_typed D T gap typed)
    (vertex_slot_basis D labels left right (gap_factors T gap) tl tr (gap_factors_typed D T gap typed)
      (vertex_slot_layout_block (gap_factors T gap) (left ++ right) prefix suffix order) active (a,b)) =
  map (fun V => desired (root V)) (gap_factors T gap).
Proof.
  intros fixed_match pads left_match right_match desired_fixed. split.
  - unfold piece_component_from_labels. apply fixed_basis_labels_roundtrip. rewrite desired_fixed.
    now apply map_ext_in.
  - eapply vertex_slot_basis_names.
    + apply vertex_slot_layout_block_aligned.
    + now apply assembly_layout_pad_labels.
    + exact left_match.
    + exact right_match.
Qed.

Theorem assembly_atom_labels_at_shaped_root D T typed gap a fixed desired :
  NoDup (tree_vars T) ->
  fixed_basis_names D _ (gap_fixed_typed D T gap typed) fixed =
    map (fun V => desired (root V)) (gap_fixed T gap) ->
  piece_basis_names D T typed gap a =
    map (fun V => desired (root V)) (gap_factors T gap) ->
  forall V, In V (tree_vertices T) -> has_shape V = true ->
    piece_atom_labels D T typed gap a fixed (root V) = desired (root V).
Proof.
  intros distinct fixed_names active_names V occurs shape.
  destruct (piece_atom_labels_read_split D T typed gap a fixed distinct) as [fixed_read active_read].
  rewrite fixed_names in fixed_read. rewrite active_names in active_read.
  pose proof (shaped_vertex_in_gap_partition T V gap occurs shape) as [outside|inside]%in_app_or.
  - exact (map_agrees_at (fun W => piece_atom_labels D T typed gap a fixed (root W))
      (fun W => desired (root W)) _ V fixed_read outside).
  - exact (map_agrees_at (fun W => piece_atom_labels D T typed gap a fixed (root W))
      (fun W => desired (root W)) _ V active_read inside).
Qed.

Theorem assembly_named_atom_exists D T typed gap labels
    (active : Forall (fun V => In (labels (root V)) (vertex_variables V)) (gap_factors T gap)) fixed :
  NoDup (tree_vars T) ->
  exists (a : dc_basis (piece_complex D T typed gap)) (t : table (piece_complex D T typed gap)),
    basis_atom (piece_complex D T typed gap) a t /\
    (forall V, In V (tree_vertices T) -> has_shape V = true ->
      piece_atom_labels D T typed gap a (piece_component_from_labels D T typed gap labels fixed)
        (root V) = labels (root V)).
Proof.
  intro distinct.
  set (a := tensor_coordinates_from_labels D (gap_factors T gap)
    (gap_factors_typed D T gap typed) labels active).
  destruct (piece_complex_unital_basis D T typed gap distinct a) as (t & atom).
  exists a, t. split; [exact atom|].
  apply assembly_atom_labels_at_shaped_root; [exact distinct| |].
  - unfold piece_component_from_labels. apply assembly_fixed_basis_from_labels_names.
  - unfold piece_basis_names, a. apply tensor_coordinates_from_labels_names.
Qed.

Local Lemma assembly_forall_read {A B} (R : A -> B -> Prop) f xs :
  Forall2 R (map f xs) xs -> Forall (fun x => R (f x) x) xs.
Proof.
  induction xs as [|x xs IH]; intro read; [constructor|].
  inversion read; subst. constructor; auto.
Qed.

Theorem assembly_atom_label_valid D T typed gap a fixed :
  NoDup (tree_vars T) ->
  forall V, In V (tree_vertices T) -> has_shape V = true ->
  In (piece_atom_labels D T typed gap a fixed (root V)) (vertex_variables V).
Proof.
  intros distinct V occurs shape.
  pose proof (shaped_vertex_in_gap_partition T V gap occurs shape) as [outside|inside]%in_app_or.
  - pose proof (piece_atom_labels_fixed_zero D T typed gap a fixed distinct) as valid.
    apply Forall_forall with (x := V) in valid; [exact (proj1 valid)|exact outside].
  - destruct (piece_atom_labels_read_split D T typed gap a fixed distinct) as [_ read].
    pose proof (tensor_basis_names_spec D _ _ a) as valid.
    change (Forall2 (fun c v => In c (vertex_variables v)) (piece_basis_names D T typed gap a)
      (gap_factors T gap)) in valid.
    rewrite <- read in valid. apply assembly_forall_read in valid.
    exact (proj1 (Forall_forall _ _) valid V inside).
Qed.

Theorem assembly_restrict_atom_labels D final final_typed final_gap a fixed T gap :
  NoDup (tree_vars final) -> NoDup (tree_vars T) ->
  (forall V, In V (tree_vertices T) -> has_shape V = true ->
    exists W, In W (tree_vertices final) /\ vertex_slot_descriptor V = vertex_slot_descriptor W) ->
  (forall V, In V (tree_vertices T) -> has_shape V = true ->
    levels (D (piece_atom_labels D final final_typed final_gap a fixed (root V))) <> 0 ->
    In V (gap_factors T gap)) ->
  let labels := piece_atom_labels D final final_typed final_gap a fixed in
  Forall (fun V => In (labels (root V)) (vertex_variables V)) (gap_factors T gap) /\
  Forall (fun V => vertex_zero_at D (labels (root V)) V) (gap_fixed T gap).
Proof.
  intros distinct partial_distinct corresponds positive labels.
  assert (valid : forall V, In V (tree_vertices T) -> has_shape V = true ->
    In (labels (root V)) (vertex_variables V)).
  { intros V occurs shaped.
    destruct (corresponds V occurs shaped) as (W & belongs & same).
    assert (roots : root V = root W) by now apply SlotAtoms.vertex_slot_descriptor_root.
    assert (shape_w : has_shape W = true).
    { now rewrite <- vertex_slot_descriptor_has_shape, <- same, vertex_slot_descriptor_has_shape. }
    assert (variables : vertex_variables V = vertex_variables W).
    { destruct V, W; cbn [vertex_slot_descriptor slot_item_of vertex_variables] in *;
        try discriminate; congruence. }
    rewrite roots, variables. exact (assembly_atom_label_valid D final final_typed final_gap a fixed distinct W belongs shape_w). }
  split; apply Forall_forall.
  - intros V [annotated shape]%gap_factors_spec. apply valid; [|exact shape].
    apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T gap).
  - intros V outside.
    destruct (proj1 (gap_fixed_spec T gap V) outside) as (i & annotated & shape & away).
    assert (occurs : In V (tree_vertices T)).
    { apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T i). }
    split; [now apply valid|].
    destruct (Nat.eq_dec (levels (D (labels (root V)))) 0) as [zero|nonzero]; [exact zero|].
    exfalso. apply (gap_fixed_root_not_active T gap V).
    + exact partial_distinct.
    + exact outside.
    + apply in_map. exact (positive V occurs shape nonzero).
Qed.

Theorem assembly_partial_slot_origin P pivot Y children done gap descriptor :
  pivot <= length children ->
  In (gap, descriptor)
    (slot_shapes_at 0 (slot_word (Vertex P pivot Y (installed_children done 0 children)))) ->
  exists anchor,
    assembly_anchor_gap (partial_child_arity (tree_child_arity children) done) pivot anchor = gap /\
    (match anchor with
     | assembly_parent => True
     | assembly_child i local => In i done /\ exists child, nth_error children i = Some child /\
         In (local, descriptor) (slot_shapes_at 0 (slot_word child))
     end) /\
    In (assembly_anchor_gap (tree_child_arity children) pivot anchor, descriptor)
      (slot_shapes_at 0 (slot_word (Vertex P pivot Y children))).
Proof.
  intros bound partial.
  assert (partial_bound : pivot <= length (installed_children done 0 children))
    by now rewrite installed_children_count.
  destruct (proj1 (slot_vertex_shapes_anchor _ _ _ _ _ _ partial_bound) partial)
    as ([|i local] & current & attached).
  - exists assembly_parent. cbn [assembly_anchor_gap] in current |- *.
    rewrite installed_children_coordinate_prefix in current by exact bound.
    split; [exact current|]. split; [exact I|].
    apply slot_vertex_shapes_anchor; [exact bound|]. exists assembly_parent. split; [reflexivity|].
    now rewrite installed_children_roots in attached.
  - destruct attached as (partial_child & position & inside).
    assert (at_index : i < length children).
    { rewrite <- (installed_children_count done 0 children).
      apply nth_error_Some. congruence. }
    destruct (nth_error children i) as [child|] eqn:found; [|apply nth_error_None in found; lia].
    rewrite (installed_children_lookup done 0 children i child found) in position.
    cbn [Nat.add] in position.
    destruct (in_dec Nat.eq_dec i done) as [installed|pending].
    + inversion position; subst partial_child.
      exists (assembly_child i local). cbn [assembly_anchor_gap] in current |- *.
      rewrite installed_children_coordinate_prefix in current by lia.
      split; [exact current|]. split; [split; [exact installed|now exists child]|].
      apply slot_vertex_shapes_anchor; [exact bound|]. exists (assembly_child i local).
      split; [reflexivity|]. now exists child.
    + inversion position; subst partial_child. contradiction.
Qed.

Lemma slot_shapes_in_word word offset gap descriptor :
  In (gap, descriptor) (slot_shapes_at offset word) ->
  In descriptor word.
Proof.
  revert offset. induction word as [|[X|P g Y ins] word IH]; intros offset present.
  - contradiction.
  - right. now apply (IH (S offset)).
  - cbn [slot_shapes_at] in present. destruct present as [equal|present].
    + inversion equal; now left.
    + right. now apply (IH offset).
Qed.

Lemma vertex_slot_descriptor_origin T descriptor :
  slot_has_shape descriptor = true -> In descriptor (slot_word T) ->
  exists V, In V (tree_vertices T) /\ vertex_slot_descriptor V = descriptor.
Proof.
  intros shape occurs. unfold slot_word in occurs.
  apply in_map_iff in occurs as ([X|V] & same & occurs).
  - rewrite <- same in shape. discriminate.
  - exists V. split; [|exact same].
    apply (Permutation_in _ (word_vertices_exact T)). unfold word_vertices.
    apply in_flat_map. exists (word_vertex V). now split; [|left].
Qed.

Lemma vertex_slot_descriptor_in_word T V :
  In V (tree_vertices T) -> In (vertex_slot_descriptor V) (slot_word T).
Proof.
  intro occurs. apply (Permutation_in _ (Permutation_sym (word_vertices_exact T))) in occurs.
  unfold word_vertices in occurs. apply in_flat_map in occurs as ([X|W] & listed & same).
  - contradiction.
  - destruct same as [<-|[]]. unfold slot_word, vertex_slot_descriptor. now apply in_map.
Qed.

Corollary assembly_partial_descriptors_restrict P pivot Y children done V :
  pivot <= length children ->
  In V (tree_vertices (Vertex P pivot Y (installed_children done 0 children))) ->
  has_shape V = true ->
  exists W, In W (tree_vertices (Vertex P pivot Y children)) /\
    vertex_slot_descriptor V = vertex_slot_descriptor W.
Proof.
  intros bound occurs shaped.
  assert (word_annotation : forall word offset item, slot_has_shape item = true ->
    In item word -> exists g, In (g, item) (slot_shapes_at offset word)).
  { induction word as [|[X|Q h Z inputs] word IH]; intros offset item shape in_word.
    - contradiction.
    - destruct in_word as [wrong|later]; [rewrite <- wrong in shape; discriminate|].
      now apply (IH (S offset) item shape).
    - destruct in_word as [<-|later]; [exists offset; now left|].
      destruct (IH offset item shape later) as (g & present). exists g. now right. }
  assert (annotated : exists g, In (g, vertex_slot_descriptor V)
    (slot_shapes_at 0 (slot_word (Vertex P pivot Y (installed_children done 0 children))))).
  { apply word_annotation; [now rewrite vertex_slot_descriptor_has_shape|].
    now apply vertex_slot_descriptor_in_word. }
  destruct annotated as (g & present).
  destruct (assembly_partial_slot_origin P pivot Y children done g (vertex_slot_descriptor V)
    bound present) as (anchor & _ & _ & visible).
  apply slot_shapes_in_word in visible.
  destruct (vertex_slot_descriptor_origin _ (vertex_slot_descriptor V) ltac:(rewrite vertex_slot_descriptor_has_shape; exact shaped) visible)
    as (W & present_w & descriptor_w).
  exists W. split; [exact present_w|symmetry; exact descriptor_w].
Qed.

Lemma slot_descriptor_gap_unique word offset descriptor a b :
  slot_has_shape descriptor = true -> NoDup (slot_roots word) ->
  In (a, descriptor) (slot_shapes_at offset word) ->
  In (b, descriptor) (slot_shapes_at offset word) -> a = b.
Proof.
  revert offset. induction word as [|[X|P g Y ins] word IH]; intros offset shape distinct first other.
  - contradiction.
  - now apply (IH (S offset)).
  - change (NoDup (Y :: slot_roots word)) in distinct.
    inversion distinct as [|? ? absent distinct_tail]; subst.
    cbn [slot_shapes_at] in first, other.
    destruct first as [at_first|later_first], other as [at_other|later_other].
    + congruence.
    + inversion at_first; subst. exfalso. apply absent.
      apply slot_root_occurs with (P := P) (g := g) (ins := ins).
      now apply slot_shapes_in_word in later_other.
    + inversion at_other; subst. exfalso. apply absent.
      apply slot_root_occurs with (P := P) (g := g) (ins := ins).
      now apply slot_shapes_in_word in later_first.
    + now apply (IH offset).
Qed.

Lemma assembly_positive_final_gap D T typed g a fixed W :
  NoDup (tree_vars T) -> In W (tree_vertices T) -> has_shape W = true ->
  levels (D (piece_atom_labels D T typed g a fixed (root W))) <> 0 ->
  In W (gap_factors T g).
Proof.
  intros distinct occurs shape positive.
  pose proof (shaped_vertex_in_gap_partition T W g occurs shape) as [outside|inside]%in_app_or;
    [|exact inside].
  exfalso. apply positive.
  pose proof (piece_atom_labels_fixed_zero D T typed g a fixed distinct) as valid.
  apply Forall_forall with (x := W) in valid; [exact (proj2 valid)|exact outside].
Qed.

Theorem assembly_positive_partial_anchor D P pivot Y children done
    (typed : planar D (Vertex P pivot Y children)) final_gap a fixed V current :
  let final := Vertex P pivot Y children in
  let labels := piece_atom_labels D final typed final_gap a fixed in
  NoDup (tree_vars final) ->
  pivot <= length children ->
  has_shape V = true ->
  levels (D (labels (root V))) <> 0 ->
  In (current, vertex_slot_descriptor V)
    (slot_shapes_at 0 (slot_word (Vertex P pivot Y (installed_children done 0 children)))) ->
  exists anchor,
    assembly_anchor_gap (partial_child_arity (tree_child_arity children) done) pivot anchor = current /\
    assembly_anchor_gap (tree_child_arity children) pivot anchor = final_gap /\
    (match anchor with
     | assembly_parent => True
     | assembly_child i local =>
         In i done /\ exists child, nth_error children i = Some child /\
           In (local, vertex_slot_descriptor V) (slot_shapes_at 0 (slot_word child))
     end).
Proof.
  intros final labels distinct bound shape positive present.
  destruct (assembly_partial_slot_origin P pivot Y children done current
    (vertex_slot_descriptor V) bound present) as (anchor & at_current & installed & at_final).
  assert (descriptor_shape : slot_has_shape (vertex_slot_descriptor V) = true)
    by now rewrite vertex_slot_descriptor_has_shape.
  pose proof (slot_shapes_in_word _ _ _ _ at_final) as in_word.
  destruct (vertex_slot_descriptor_origin final _ descriptor_shape in_word) as (W & occurs & same).
  assert (shape_w : has_shape W = true) by now rewrite <- vertex_slot_descriptor_has_shape, same.
  assert (active : In W (gap_factors final final_gap)).
  { eapply (assembly_positive_final_gap D final typed final_gap a fixed W); try eassumption.
    now rewrite (SlotAtoms.vertex_slot_descriptor_root W V same). }
  pose proof (slot_factor_annotated final final_gap W active) as annotated. rewrite same in annotated.
  assert (at_gap : assembly_anchor_gap (tree_child_arity children) pivot anchor = final_gap).
  { exact (slot_descriptor_gap_unique (slot_word final) 0 (vertex_slot_descriptor V) _ _
      descriptor_shape (slot_roots_nodup final distinct) at_final annotated). }
  exists anchor. split; [exact at_current|]. split; [exact at_gap|].
  exact installed.
Qed.
