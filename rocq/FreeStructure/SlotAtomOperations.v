From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation Logic.Eqdep_dec.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms BasisTransport Nu PlanarPieces SlotGeometry
  PlanarMaps SlotLabels SlotAtomLabels SlotAtoms SlotPlugging SlotCoordinateFrontier SlotScheduledAtoms.
Import ListNotations.

Definition named_slot_atom D T typed gap
    (a : dc_basis (piece_complex D T typed gap)) fixed (labels : nat -> nat) :=
  forall V, In V (tree_vertices T) -> has_shape V = true ->
    piece_atom_labels D T typed gap a fixed (root V) = labels (root V).

Definition named_slot_point D T typed gap bound (x : piece_cells D T typed gap bound 0)
    (labels : nat -> nat) :=
  forall V, In V (tree_vertices T) -> has_shape V = true ->
    piece_labels_at_root D T typed gap bound x (root V) = labels (root V).

Local Lemma named_slot_atom_basis D T typed gap a fixed labels :
  NoDup (tree_vars T) -> named_slot_atom D T typed gap a fixed labels ->
  tensor_basis_names D (gap_factors T gap) (gap_factors_typed D T gap typed) a =
    map (fun V => labels (root V)) (gap_factors T gap).
Proof.
  intros distinct named.
  destruct (piece_atom_labels_read_split D T typed gap a fixed distinct) as [_ read].
  change (piece_basis_names D T typed gap a = map (fun V => labels (root V)) (gap_factors T gap)).
  rewrite <- read. apply map_ext_in.
  intros V [annotated shape]%gap_factors_spec. apply named; [|exact shape].
  apply (Permutation_in _ (word_vertices_exact T)). now apply (gap_vertex_word T gap).
Qed.

Local Lemma named_slot_atom_face D T typed gap bound n
    (x : piece_cells D T typed gap bound n) a labels :
  NoDup (tree_vars T) -> named_slot_atom D T typed gap a (fst x) labels ->
  forall W, In W (tree_vertices T) -> has_shape W = true ->
    (true = false \/ In W (gap_fixed T gap)) ->
    piece_labels_at_root D T typed gap bound (piece_point_face D T typed gap bound n false x) (root W) =
      labels (root W).
Proof.
  intros distinct named W occurs shape [bad|fixed]; [discriminate|].
  rewrite (assembly_atom_face_fixed_label D T typed gap bound n x a false W distinct fixed).
  now apply named.
Qed.

Local Lemma named_slot_point_face D T typed gap bound
    (x : piece_cells D T typed gap bound 0) labels :
  named_slot_point D T typed gap bound x labels ->
  forall W, In W (tree_vertices T) -> has_shape W = true ->
    (false = false \/ In W (gap_fixed T gap)) ->
    piece_labels_at_root D T typed gap bound (piece_point_face D T typed gap bound 0 false x) (root W) =
      labels (root W).
Proof.
  intros named W occurs shape _.
  unfold piece_labels_at_root. rewrite piece_point_face_labels. exact (named W occurs shape).
Qed.

Local Lemma slot_coordinate_factors T gap :
  map vertex_slot_descriptor (gap_factors T gap) = slot_factors (slot_word T) gap.
Proof. symmetry. apply slot_factors_exact. Qed.

Section Operations.
Context (D : look) (insert old new : tree)
  (it : planar D insert) (ot : planar D old) (nt : planar D new)
  (slot : slot_context insert old new)
  (outer_distinct : NoDup (tree_vars old))
  (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new))
  (labels : nat -> nat).

Theorem slot_outer_named_atom ig og ib ob nb a x fixed (xa : basis_atom (piece_complex D old ot og) a x)
    (inner : piece_cells D insert it ig ib 0) :
  named_slot_atom D old ot og a fixed labels ->
  named_slot_point D insert it ig ib inner labels ->
  let outer : piece_cells D old ot og ob (dc_degree a) := (fixed, exist _ x (atom_cell _ _ _ xa)) in
  let result := slot_plug_outer D insert old new it ot nt slot ig og ib ob nb (dc_degree a)
    outer inner outer_distinct inner_distinct distinct in
  exists b, basis_atom (piece_complex D new nt (outer_image slot og)) b (proj1_sig (snd result)) /\
    named_slot_atom D new nt (outer_image slot og) b (fst result) labels /\ dc_degree b = dc_degree a.
Proof.
  intros atom point outer result.
  unfold result, slot_plug_outer, plug_piece_outer_cell, outer_vertex_layout.
  destruct (slot_outer_factors_in_composite insert old new _ _ og
    (slot_context_old_word slot) (slot_context_new_word slot)) as [prefix [suffix geometry]].
  match goal with
  | |- context [vertex_slot_layout_block _ _ _ _ ?proof] => pose (order := proof)
  end.
  destruct (assembly_geometric_atom_step D insert old new it ot nt ig og (outer_image slot og)
    ib ob true false (dc_degree a) 0 outer inner (slot_context_plug slot)
    outer_distinct inner_distinct distinct labels [] (gap_factors old og)
    (Forall_nil _) (gap_factors_typed D old og ot) prefix suffix order
    tt a point_table x (point_basis_atom tt) xa) as [built named].
  - right. intros r occurs. exact occurs.
  - now left.
  - now apply (named_slot_atom_face D old ot og ob _ outer a labels outer_distinct).
  - now apply named_slot_point_face.
  - reflexivity.
  - now apply (named_slot_atom_basis D old ot og a fixed labels outer_distinct).
  - eexists. split; [exact built|]. split; [exact named|].
    match goal with
    | |- dc_degree (vertex_slot_basis ?env ?names ?left ?right ?target ?tl ?tr ?tu ?layout ?choices ?pair) = _ =>
      exact (basis_map_degree _ _ _ (proj2_sig (vertex_slot_map env names left right target tl tr tu layout choices)) pair)
    end.
Qed.
Theorem slot_inner_named_atom ig og ib ob nb a x fixed (xa : basis_atom (piece_complex D insert it ig) a x)
    (outer : piece_cells D old ot og ob 0) :
  named_slot_atom D insert it ig a fixed labels ->
  named_slot_point D old ot og ob outer labels ->
  let inner : piece_cells D insert it ig ib (dc_degree a) := (fixed, exist _ x (atom_cell _ _ _ xa)) in
  let result := slot_plug_inner D insert old new it ot nt slot ig og ib ob nb (dc_degree a)
    outer inner outer_distinct inner_distinct distinct in
  exists b, basis_atom (piece_complex D new nt (inner_image slot ig)) b (proj1_sig (snd result)) /\
    named_slot_atom D new nt (inner_image slot ig) b (fst result) labels /\ dc_degree b = dc_degree a.
Proof.
  intros atom point inner result.
  unfold result, slot_plug_inner, plug_piece_inner_cell, inner_vertex_layout.
  destruct (slot_inner_factors_in_composite insert old new _ _ ig
    (slot_context_old_word slot) (slot_context_new_word slot)) as [prefix [suffix geometry]].
  match goal with
  | |- context [vertex_slot_layout_block _ _ _ _ ?proof] => pose (order := proof)
  end.
  destruct (assembly_geometric_atom_step D insert old new it ot nt ig og (inner_image slot ig)
    ib ob false true 0 (dc_degree a) outer inner (slot_context_plug slot)
    outer_distinct inner_distinct distinct labels [] (gap_factors insert ig)
    (Forall_nil _) (gap_factors_typed D insert ig it) prefix suffix order
    tt a point_table x (point_basis_atom tt) xa) as [built named].
  - now left.
  - right. intros r occurs. exact occurs.
  - now apply named_slot_point_face.
  - now apply (named_slot_atom_face D insert it ig ib _ inner a labels inner_distinct).
  - reflexivity.
  - now apply (named_slot_atom_basis D insert it ig a fixed labels inner_distinct).
  - eexists. split; [exact built|]. split; [exact named|].
    match goal with
    | |- dc_degree (vertex_slot_basis ?env ?names ?left ?right ?target ?tl ?tr ?tu ?layout ?choices ?pair) = _ =>
      exact (basis_map_degree _ _ _ (proj2_sig (vertex_slot_map env names left right target tl tr tu layout choices)) pair)
    end.
Qed.

Theorem slot_left_named_atom :
  let h := length (slot_inputs (slot_context_left slot)) in
  let arity := length (tree_inputs insert) in
  forall ob ib nb a b x y ofix ifix
    (xa : basis_atom (piece_complex D old ot h) a x)
    (yb : basis_atom (piece_complex D insert it 0) b y),
  named_slot_atom D old ot h a ofix labels ->
  named_slot_atom D insert it 0 b ifix labels ->
  let outer : piece_cells D old ot h ob (dc_degree a) := (ofix, exist _ x (atom_cell _ _ _ xa)) in
  let inner : piece_cells D insert it 0 ib (dc_degree b) := (ifix, exist _ y (atom_cell _ _ _ yb)) in
  let result := slot_plug_left_neighbour D insert old new it ot nt slot ib ob nb
    (dc_degree a) (dc_degree b) outer inner outer_distinct inner_distinct distinct in
  exists c, basis_atom (piece_complex D new nt h) c (proj1_sig (snd result)) /\
    named_slot_atom D new nt h c (fst result) labels /\ dc_degree c = dc_degree a + dc_degree b.
Proof.
  intros h arity ob ib nb a b x y ofix ifix xa yb oa ia outer inner result.
  unfold result, slot_plug_left_neighbour, plug_piece_by_vertex_layout, left_neighbour_vertex_layout.
  destruct (slot_factors_left_neighbour_suffix insert old new _ _
    (slot_context_old_word slot) (slot_context_new_word slot)) as [suffix geometry].
  pose (prefix := @nil slot_item).
  match goal with
  | |- context [vertex_slot_layout_block _ _ _ _ ?proof] => pose (order := proof)
  end.
  destruct (assembly_geometric_atom_step D insert old new it ot nt 0 h h
    ib ob true true (dc_degree a) (dc_degree b) outer inner (slot_context_plug slot)
    outer_distinct inner_distinct distinct labels (gap_factors old h) (gap_factors insert 0)
    (gap_factors_typed D old h ot) (gap_factors_typed D insert 0 it) prefix suffix order
    a b x y xa yb) as [built named].
  - right. intros r occurs. apply in_map_iff in occurs as (V & <- & present).
    apply in_map. apply in_or_app. now left.
  - right. intros r occurs. apply in_map_iff in occurs as (V & <- & present).
    apply in_map. apply in_or_app. now right.
  - now apply (named_slot_atom_face D old ot h ob _ outer a labels outer_distinct).
  - now apply (named_slot_atom_face D insert it 0 ib _ inner b labels inner_distinct).
  - now apply (named_slot_atom_basis D old ot h a ofix labels outer_distinct).
  - now apply (named_slot_atom_basis D insert it 0 b ifix labels inner_distinct).
  - eexists. split; [exact built|]. split; [exact named|].
    match goal with
    | |- dc_degree (vertex_slot_basis ?env ?names ?left ?right ?target ?tl ?tr ?tu ?layout ?choices ?pair) = _ =>
      exact (basis_map_degree _ _ _ (proj2_sig (vertex_slot_map env names left right target tl tr tu layout choices)) pair)
    end.
Qed.

Theorem slot_right_named_atom :
  let h := length (slot_inputs (slot_context_left slot)) in
  let arity := length (tree_inputs insert) in
  forall ob ib nb a b x y ofix ifix
    (xa : basis_atom (piece_complex D old ot (S h)) a x)
    (yb : basis_atom (piece_complex D insert it arity) b y),
  named_slot_atom D old ot (S h) a ofix labels ->
  named_slot_atom D insert it arity b ifix labels ->
  let outer : piece_cells D old ot (S h) ob (dc_degree a) := (ofix, exist _ x (atom_cell _ _ _ xa)) in
  let inner : piece_cells D insert it arity ib (dc_degree b) := (ifix, exist _ y (atom_cell _ _ _ yb)) in
  let result := slot_plug_right_neighbour D insert old new it ot nt slot ib ob nb
    (dc_degree a) (dc_degree b) outer inner outer_distinct inner_distinct distinct in
  exists c, basis_atom (piece_complex D new nt (h + arity)) c (proj1_sig (snd result)) /\
    named_slot_atom D new nt (h + arity) c (fst result) labels /\ dc_degree c = dc_degree b + dc_degree a.
Proof.
  intros h arity ob ib nb a b x y ofix ifix xa yb oa ia outer inner result.
  unfold result, slot_plug_right_neighbour, plug_piece_by_reversed_vertex_layout, right_neighbour_vertex_layout.
  destruct (slot_factors_right_neighbour_prefix insert old new _ _
    (slot_context_old_word slot) (slot_context_new_word slot)) as [prefix geometry].
  pose (suffix := @nil slot_item).
  match goal with
  | |- context [vertex_slot_layout_block _ _ _ _ ?proof] => pose (order := proof)
  end.
  destruct (assembly_geometric_atom_step D insert old new it ot nt arity (S h) (h + arity)
    ib ob true true (dc_degree a) (dc_degree b) outer inner (slot_context_plug slot)
    outer_distinct inner_distinct distinct labels (gap_factors insert arity) (gap_factors old (S h))
    (gap_factors_typed D insert arity it) (gap_factors_typed D old (S h) ot) prefix suffix order
    b a y x yb xa) as [built named].
  - right. intros r occurs. apply in_map_iff in occurs as (V & <- & present).
    apply in_map. apply in_or_app. now right.
  - right. intros r occurs. apply in_map_iff in occurs as (V & <- & present).
    apply in_map. apply in_or_app. now left.
  - now apply (named_slot_atom_face D old ot (S h) ob _ outer a labels outer_distinct).
  - now apply (named_slot_atom_face D insert it arity ib _ inner b labels inner_distinct).
  - now apply (named_slot_atom_basis D insert it arity b ifix labels inner_distinct).
  - now apply (named_slot_atom_basis D old ot (S h) a ofix labels outer_distinct).
  - eexists. split; [exact built|]. split; [exact named|].
    match goal with
    | |- dc_degree (vertex_slot_basis ?env ?names ?left ?right ?target ?tl ?tr ?tu ?layout ?choices ?pair) = _ =>
      exact (basis_map_degree _ _ _ (proj2_sig (vertex_slot_map env names left right target tl tr tu layout choices)) pair)
    end.
Qed.
End Operations.

Lemma named_slot_atom_degree D T typed gap a fixed labels :
  NoDup (tree_vars T) -> named_slot_atom D T typed gap a fixed labels ->
  dc_degree a = fold_right (fun V n => levels (D (labels (root V))) + n) 0 (gap_factors T gap).
Proof.
  intros distinct named. etransitivity; [exact (tensor_basis_names_degree D (gap_factors T gap) (gap_factors_typed D T gap typed) a)|].
  rewrite (named_slot_atom_basis D T typed gap a fixed labels distinct named).
  induction (gap_factors T gap); cbn; congruence.
Qed.

Local Lemma slot_map_snd_combine {A B} (xs : list A) (ys : list B) :
  length xs = length ys -> map snd (combine xs ys) = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] same; try discriminate; [reflexivity|].
  cbn. f_equal. apply IH. now injection same.
Qed.

Lemma named_slot_atom_as_point D T typed gap bound
    (cell : piece_cells D T typed gap bound 0) a labels :
  NoDup (tree_vars T) ->
  basis_atom (piece_complex D T typed gap) a (proj1_sig (snd cell)) ->
  dc_degree a = 0 ->
  named_slot_atom D T typed gap a (fst cell) labels ->
  named_slot_point D T typed gap bound cell labels.
Proof.
  intros distinct atom zero named V occurs shape.
  pose proof (piece_point_labels_read D T typed gap bound cell distinct) as point_read.
  destruct (piece_atom_labels_read_split D T typed gap a (fst cell) distinct) as [fixed_read active_read].
  pose proof (atom_top _ _ _ atom false) as top. rewrite zero in top.
  unfold piece_point_labels in point_read. rewrite top, map_app in point_read.
  assert (lf : length (gap_fixed T gap) =
    length (fixed_basis_names D _ (gap_fixed_typed D T gap typed) (fst cell))).
  { rewrite <- fixed_read, length_map. reflexivity. }
  assert (la : length (gap_factors T gap) = length (piece_basis_names D T typed gap a)).
  { rewrite <- active_read, length_map. reflexivity. }
  rewrite map_app, !slot_map_snd_combine in point_read by assumption.
  rewrite <- fixed_read, <- active_read, <- !map_app in point_read.
  rewrite <- (named V occurs shape).
  pose proof (shaped_vertex_in_gap_partition T V gap occurs shape) as member.
  revert point_read member.
  generalize (gap_fixed T gap ++ gap_factors T gap) as coordinates.
  induction coordinates as [|W coordinates IH]; cbn; intros same member; [contradiction|].
  destruct member as [<-|inside].
  - now injection same.
  - injection same as _ tail. now apply IH.
Qed.

Lemma named_slot_atom_positive D T typed gap a fixed labels :
  NoDup (tree_vars T) -> named_slot_atom D T typed gap a fixed labels ->
  dc_degree a <> 0 ->
  exists V, In V (gap_factors T gap) /\ levels (D (labels (root V))) <> 0.
Proof.
  intros distinct named nonzero. rewrite (named_slot_atom_degree D T typed gap a fixed labels distinct named) in nonzero.
  induction (gap_factors T gap) as [|V vs IH]; [contradiction|].
  destruct (Nat.eq_dec (levels (D (labels (root V)))) 0) as [zero|positive].
  - cbn in nonzero. rewrite zero in nonzero.
    destruct (IH nonzero) as (W & present & high). exists W. split; [now right|exact high].
  - exists V. split; [now left|exact positive].
Qed.
