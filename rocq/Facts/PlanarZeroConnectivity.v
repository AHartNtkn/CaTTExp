(* Lift basis connectivity to the semantic zero points of each planar piece. *)
From Stdlib Require Import Lists.List Lia ZArith.BinInt.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarMaps PlanarPieces SlotLabels ZeroBasisConnectivity.
From CaTTExp.Facts Require Import GeneratorGapUniqueness PlanarSemanticAction PlanarComponentLocalization.
Import ListNotations.
Local Close Scope Z_scope.

Section Lift.
Context (K : directed_complex) (augment : forall a : dc_basis K, dc_degree a = 0 -> dc_augmentation a = 1%Z).

Local Definition point_of a (zero : dc_degree a = 0) : nu K 0 :=
  exist _ (PlanarMaps.zero_basis_table K a) (PlanarMaps.zero_basis_table_cell K a zero (augment a zero)).

Local Lemma point_of_respects_proof a (first second : dc_degree a = 0) :
  nu_equal K 0 (point_of a first) (point_of a second).
Proof. apply table_eq_refl. Qed.

Local Lemma canonical_point (x : nu K 0) :
  exists a (zero : dc_degree a = 0), nu_equal K 0 (point_of a zero) x.
Proof.
  destruct x as [rows valid].
  set (bs := rows 0 false).
  assert (size : length bs = 1).
  { pose proof (nu_augment K 0 rows valid false) as augmented. unfold row in augmented. fold bs in augmented.
    rewrite (PlanarMaps.zero_chain_augmentation K augment bs) in augmented by apply (nu_grade K 0 rows valid).
    lia. }
  destruct bs as [|a [|b rest]] eqn:negative; try discriminate.
  assert (zero : dc_degree a = 0).
  { pose proof (nu_grade K 0 rows valid 0 false) as graded.
    fold bs in graded. now rewrite negative, Forall_cons_iff in graded. }
  exists a, zero. intros [|i] side test.
  - change (evaluate (positive_chain [a]) test = row K rows 0 side test).
    rewrite <- negative. destruct side; [apply (nu_top K 0 rows valid)|reflexivity].
  - unfold row. cbn [point_of proj1_sig PlanarMaps.zero_basis_table].
    now rewrite (nu_truncate K 0 rows valid (S i) side) by lia.
Qed.

Local Lemma edge_cell a b (za : dc_degree a = 0) (zb : dc_degree b = 0) :
  basis_edge K a b ->
  exists z : nu K 1, nu_equal K 0 (nu_face K 1 0 false z) (point_of a za) /\
    nu_equal K 0 (nu_face K 1 0 true z) (point_of b zb).
Proof.
  intros (e & grade & delta).
  assert (admissible : admissible_top K 0 (proj1_sig (point_of a za)) (proj1_sig (point_of b zb)) [e]).
  { split; [now constructor|].
    intro test. unfold row. cbn [point_of proj1_sig PlanarMaps.zero_basis_table].
    rewrite !evaluate_positive_cons. cbn. rewrite !BinInt.Z.add_0_r. exact (delta test). }
  destruct (proj1 (filler_top_iff K 0 _ _ [e] (proj2_sig (point_of a za))
    (proj2_sig (point_of b zb)) ltac:(intros i side f below; lia)) admissible)
    as (rows & valid & source & target & _).
  now exists (exist _ rows valid).
Qed.

Theorem connected_basis_gives_connected_points :
  zero_basis_connected K -> zero_points_connected K.
Proof.
  intros connected P respects edges x y at_x.
  destruct (canonical_point x) as (a & za & point_x).
  destruct (canonical_point y) as (b & zb & point_y).
  apply (respects _ _ point_y).
  set (Q := fun d : dc_basis K => forall zero : dc_degree d = 0, P (point_of d zero)).
  assert (at_basis : Q a).
  { intros zero. apply (respects _ _ (point_of_respects_proof a za zero)).
    apply (respects _ _ (table_eq_sym K _ _ point_x)), at_x. }
  assert (through_edges : forall c d, dc_degree c = 0 -> dc_degree d = 0 ->
    basis_edge K c d -> Q c <-> Q d).
  { intros c d zc zd edge. destruct (edge_cell c d zc zd edge) as (z & source & target).
    split; intros accepted arbitrary_zero.
    - apply (respects _ _ (point_of_respects_proof d zd arbitrary_zero)).
      apply (respects _ _ target), (proj1 (edges z)).
      apply (respects _ _ (table_eq_sym K _ _ source)), accepted.
    - apply (respects _ _ (point_of_respects_proof c zc arbitrary_zero)).
      apply (respects _ _ source), (proj2 (edges z)).
      apply (respects _ _ (table_eq_sym K _ _ target)), accepted. }
  exact (connected Q through_edges a b za zb at_basis zb).
Qed.
End Lift.

Local Lemma planar_vertex_zero_basis_connected D V (typed : vertex_globular D V) :
  zero_basis_connected (vertex_complex D V typed).
Proof. destruct V; [contradiction|]. apply globe_zero_basis_connected. Qed.

Lemma planar_vertex_tensor_zero_basis_connected D vertices typed :
  zero_basis_connected (tensor_product (vertex_complexes D vertices typed)).
Proof.
  revert typed. induction vertices as [|V rest IH]; intro typed.
  - apply point_zero_basis_connected.
  - apply tensor_zero_basis_connected; [apply planar_vertex_zero_basis_connected|apply IH].
Qed.

Theorem planar_piece_zero_points_connected D T (typed : planar D T) g :
  zero_points_connected (piece_complex D T typed g).
Proof.
  apply connected_basis_gives_connected_points.
  - apply piece_zero_augmentation.
  - apply planar_vertex_tensor_zero_basis_connected.
Qed.

Theorem certified_piece_basis_localized D E T U S V (ambient : planar D T) (target : planar E U)
    (cut : connected_subtree S T) (cut' : connected_subtree V U) xs ys
    (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys)
    (distinct : NoDup xs) (distinct' : NoDup ys)
    rho v (assignment : planar_assignment D E xs ys rho v)
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S))
    (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V))
    (component : piece_components D S (proj1 (connected_subtree_properties D T S cut) ambient) g) :
  exists component',
    forall a : dc_basis (piece_complex D S
      (proj1 (connected_subtree_properties D T S cut) ambient) g), exists bs,
      Forall2 (fun b G => generator_realizes_piece E V
        (proj1 (connected_subtree_properties E U V cut') target) g G component' b)
        bs (image v (piece_basis_generator D S
          (proj1 (connected_subtree_properties D T S cut) ambient) g component a)).
Proof.
  set (p := snd (piece_reference_point D S (proj1 (connected_subtree_properties D T S cut) ambient)
    g bound component)).
  destruct (certified_action_on_piece D E T U S V ambient target cut cut' xs ys names names'
    distinct distinct' rho v assignment inputs output g bound bound' 0 (component,p))
    as (q & acts).
  exists (fst q).
  eapply (localized_images_of_source_basis D E T U S V ambient target cut cut' xs ys names names'
    distinct distinct' rho v assignment inputs output g bound bound' component (fst q));
    [apply planar_piece_zero_points_connected|exact acts|reflexivity].
Qed.
