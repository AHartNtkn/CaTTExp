(* A map in a free planar structure chooses a zero-dimensional label at
   every vertex of one connected subtree. Its ordered boundary is fixed. *)
From Stdlib Require Import Lists.List ZArith.BinInt ZArith.Znat Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex Nu PlanarPieces PlanarComplexOrder.
Import ListNotations.
Open Scope nat_scope.

Definition zero_vertex_labels D S (labels : nat -> nat) : Prop :=
  forall V, In V (tree_vertices S) ->
    In (labels (root V)) (vertex_variables V) /\ levels (D (labels (root V))) = 0.

Record planar_map D T ins out := {
  planar_map_tree : tree;
  planar_map_connected : connected_subtree planar_map_tree T;
  planar_map_inputs : tree_inputs planar_map_tree = ins;
  planar_map_output : root planar_map_tree = out;
  planar_map_labels : nat -> nat;
  planar_map_labels_zero : zero_vertex_labels D planar_map_tree planar_map_labels
}.

Arguments planar_map_tree {D T ins out} _.
Arguments planar_map_connected {D T ins out} _.
Arguments planar_map_inputs {D T ins out} _.
Arguments planar_map_output {D T ins out} _.
Arguments planar_map_labels {D T ins out} _.
Arguments planar_map_labels_zero {D T ins out} _.

Definition planar_map_equal D T ins out (left right : planar_map D T ins out) : Prop :=
  planar_map_tree left = planar_map_tree right /\
  forall V, In V (tree_vertices (planar_map_tree left)) ->
    planar_map_labels left (root V) = planar_map_labels right (root V).

Definition unique_planar_map D T ins out : Prop :=
  exists f : planar_map D T ins out, forall f', planar_map_equal D T ins out f f'.

Local Lemma vertex_zero_augmentation D V (typed : vertex_globular D V)
    (a : dc_basis (vertex_complex D V typed)) :
  dc_degree a = 0 -> dc_augmentation a = 1%Z.
Proof.
  destruct V; [contradiction|].
  cbn [vertex_complex lambda_complex dc_augmentation dc_degree].
  intros zero. unfold globe_augmentation. now rewrite zero.
Qed.

Local Lemma vertex_product_zero_augmentation D vs typed
    (a : dc_basis (tensor_product (vertex_complexes D vs typed))) :
  dc_degree a = 0 -> dc_augmentation a = 1%Z.
Proof.
  revert typed a. induction vs as [|V vs IH].
  - intros typed [] _. reflexivity.
  - intros typed [a rest].
    change (dc_degree a + dc_degree rest = 0 ->
      (dc_augmentation a * dc_augmentation rest)%Z = 1%Z).
    intros zero. rewrite vertex_zero_augmentation, IH by lia. reflexivity.
Qed.

Theorem piece_zero_augmentation D S (typed : planar D S) g
    (a : dc_basis (piece_complex D S typed g)) :
  dc_degree a = 0 -> dc_augmentation a = 1%Z.
Proof. apply vertex_product_zero_augmentation. Qed.

Local Definition zero_basis_table K (a : dc_basis K) : table K :=
  fun i _ => match i with O => [a] | S _ => [] end.

Local Lemma zero_basis_table_cell K (a : dc_basis K) :
  dc_degree a = 0 -> dc_augmentation a = 1%Z -> nu_cell K 0 (zero_basis_table K a).
Proof.
  intros zero augment. constructor.
  - intros [|i] side; cbn [zero_basis_table]; constructor; [exact zero|constructor].
  - intros side. unfold row. cbn [zero_basis_table].
    rewrite evaluate_positive_cons, augment. reflexivity.
  - intros [|i] side test; unfold row; cbn [zero_basis_table positive_chain map evaluate]; lia.
  - reflexivity.
  - intros [|i] side above; [lia|reflexivity].
Qed.

Definition piece_zero_cell D S (typed : planar D S) g bound
    (component : piece_components D S typed g) (a : dc_basis (piece_complex D S typed g))
    (zero : dc_degree a = 0) : piece_cells D S typed g bound 0 :=
  (component, exist _ (zero_basis_table _ a)
    (zero_basis_table_cell _ a zero (piece_zero_augmentation D S typed g a zero))).

Lemma piece_zero_cell_top D S (typed : planar D S) g bound component a zero side :
  proj1_sig (snd (piece_zero_cell D S typed g bound component a zero)) 0 side = [a].
Proof. reflexivity. Qed.

Local Lemma zero_chain_augmentation K
    (augment : forall a : dc_basis K, dc_degree a = 0 -> dc_augmentation a = 1%Z) bs :
  Forall (fun a : dc_basis K => dc_degree a = 0) bs ->
  evaluate (positive_chain bs) dc_augmentation = Z.of_nat (length bs).
Proof.
  induction 1 as [|a rest zero _ IH]; [reflexivity|].
  rewrite evaluate_positive_cons, (augment a zero), IH.
  cbn [length]. rewrite Nat2Z.inj_succ. lia.
Qed.

Theorem piece_zero_cell_basis D S (typed : planar D S) g bound
    (x : piece_cells D S typed g bound 0) :
  exists a : dc_basis (piece_complex D S typed g),
    dc_degree a = 0 /\ forall side, proj1_sig (snd x) 0 side = [a].
Proof.
  destruct x as [component [rows valid]]. cbn [snd proj1_sig].
  destruct valid as [grades augmentation boundary top truncation].
  set (bs := rows 0 false).
  assert (size : length bs = 1).
  { specialize (augmentation false). unfold row in augmentation. fold bs in augmentation.
    rewrite (zero_chain_augmentation (piece_complex D S typed g) (piece_zero_augmentation D S typed g) bs)
      in augmentation by apply grades. lia. }
  destruct bs as [|a [|b more]] eqn:negative; try discriminate.
  exists a. split.
  - pose proof (grades 0 false) as graded. fold bs in graded. now rewrite negative, Forall_cons_iff in graded.
  - intros [|]; [|exact negative].
    apply Permutation_length_1_inv.
    apply (positive_chain_equiv (piece_basis_eq_dec D S typed g)).
    rewrite <- negative. exact top.
Qed.

Theorem piece_zero_cell_equal_iff D S (typed : planar D S) g bound
    (x y : piece_cells D S typed g bound 0) :
  piece_cell_equal D S typed g bound 0 x y <->
  fst x = fst y /\ proj1_sig (snd x) 0 false = proj1_sig (snd y) 0 false.
Proof.
  destruct (piece_zero_cell_basis D S typed g bound x) as (a & _ & x_top).
  destruct (piece_zero_cell_basis D S typed g bound y) as (b & _ & y_top).
  unfold piece_cell_equal, nu_equal. rewrite x_top, y_top.
  split.
  - intros [fixed rows]. split; [exact fixed|].
    symmetry. apply Permutation_length_1_inv.
    apply (positive_chain_equiv (piece_basis_eq_dec D S typed g)).
    intros test. specialize (rows 0 false test). unfold row in rows.
    now rewrite x_top, y_top in rows.
  - intros [fixed tops]. split; [exact fixed|].
    intros [|i] side test; unfold row.
    + now rewrite x_top, y_top, tops.
    + now rewrite !(nu_truncate _ _ _ (proj2_sig (snd x))),
        !(nu_truncate _ _ _ (proj2_sig (snd y))) by lia.
Qed.
