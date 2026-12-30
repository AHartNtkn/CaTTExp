(* Named witnesses for the geometric SC at an identity or total cell. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu PlanarMaps PlanarPieces TotalMap.
From CaTTExp.Facts Require Import IdentityCoherence KernelPieces NamedCoherenceStatements PieceFillers PlanarImageFunctor
  PlanarMapSubstitution PlanarMapValues PlanarSemanticAction PositiveTotalCell SemanticCoherenceDecision
  SimultaneousWhiskCoherence TotalCellCoherence TypedEqualityTowers.
Import ListNotations.

Theorem named_object_identity : object_identity_case.
Proof.
  intros Γ T ambient D xs names X declared object.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  pose proof (planar_declared_object_edge D T xs X ambient names distinct declared object) as cut.
  pose proof (object_identity_the_cell D xs X distinct (ex_intro _ T (conj ambient names)) declared object)
    as kernel.
  exists cut.
  assert (unique : forall f, planar_map_equal D T [X] X (planar_edge_map D T X cut) f).
  { intro f. split.
    - change (Edge X = planar_map_tree f).
      eapply connected_subtree_inputs_unique;
        [exact (Permutation_NoDup (Permutation_sym names) distinct)|exact cut|apply planar_map_connected| |].
      + symmetry. exact (planar_map_output f).
      + symmetry. exact (planar_map_inputs f).
    - intros V impossible. contradiction. }
  split; [reflexivity|]. split; [exact unique|].
  split.
  - exists [X], X. split; [reflexivity|]. split; [reflexivity|].
    now exists (planar_edge_map D T X cut).
  - split; [exact kernel|]. now exists X.
Qed.

Theorem named_piece_identity : piece_identity_case.
Proof.
  intros Γ T ambient D xs names C cut g bound A t u n x y typed values equal identity.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  destruct (connected_piece_identity D T C ambient cut xs names distinct g bound n x y equal)
    as [fills unique].
  split; [exact fills|]. split; [exact unique|].
  split.
  { exact (TypedEqualityTowers.piece_identity_top Γ T C ambient cut g bound n x). }
  assert (unique_filler : unique_piece_filler Γ C typed g bound n x y).
  { exists identity. split; [exact fills|].
    intros other filling. destruct (unique other filling) as [components rows].
    split; [now symmetry|now apply table_eq_sym]. }
  destruct values as
    [l r x y left right
    |B a b l r x y profile lower_l lower_r left right
    |X l r edge shape gap object top_edge left right
    |B a b l r n x y values same left right].
  - assert (boundary : forall (P : forall S (typed_S : planar D S) b,
        piece_cells D S typed_S g b 0 -> piece_cells D S typed_S g b 0 -> Prop),
      P C typed bound x y ->
      semantic_piece_boundary Γ T ambient g (maps (map var (tree_inputs C)) (var (root C))) l r P).
    { intros P property. exists C, cut, bound, x, y.
      exact (conj eq_refl (conj left (conj right (conj I (conj I property))))). }
    split.
    + now apply boundary.
    + split.
      * now apply boundary.
      * destruct (connected_piece_identity_the_cell D T C ambient cut xs names distinct g bound
          0 x y (maps (map var (tree_inputs C)) (var (root C))) l r equal eq_refl eq_refl left right)
          as (_ & _ & _ & kernel). exact kernel.
  - assert (boundary : forall (P : forall V (typed_V : planar D V) b,
        piece_cells D V typed_V g b (S (levels B)) -> piece_cells D V typed_V g b (S (levels B)) -> Prop),
      P C typed bound x y ->
      semantic_piece_boundary Γ T ambient g (cell To g B a b) l r P).
    { intros P property. exists C, cut, bound, x, y.
      exact (conj profile (conj left (conj right (conj lower_l (conj lower_r property))))). }
    split.
    + now apply boundary.
    + split.
      * now apply boundary.
      * destruct (connected_piece_identity_the_cell D T C ambient cut xs names distinct g bound
          (S (levels B)) x y (cell To g B a b) l r equal profile eq_refl left right)
          as (_ & _ & _ & kernel). exact kernel.
  - split; [|exact I].
    exists C, cut, bound, 0, edge, edge. split; [now apply equality_object_identities|exact equal].
  - split; [|exact I].
    exists C, cut, bound, (S n), (TypedEqualityTowers.piece_identity Γ T C ambient cut g bound n x),
      (TypedEqualityTowers.piece_identity Γ T C ambient cut g bound n y).
    split; [now apply equality_cell_identities|exact equal].
Qed.

Theorem named_shapeless_total_map : shapeless_total_map_case.
Proof.
  intros Γ T ambient D xs names no_shapes ins out.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  pose proof (shapeless_total_map_the_cell D T xs ambient names distinct no_shapes) as witness.
  assert (one : exactly_one (is_map D xs ins out) [total_map T]).
  { inversion witness; subst.
    match goal with
    | H : map var _ = map var _ |- _ => apply PlanarMapSubstitution.map_var_names_injective in H; subst
    end.
    assumption. }
  destruct one as [map_value unique_chain].
  destruct (planar_map_chain_complete D T ambient xs names distinct ins out _ map_value) as (tau & top).
  pose proof (connected_at_root T T (SimultaneousWhiskCoherence.rooted_cut_reflexive T)) as cut.
  assert (whole_tree : planar_map_tree tau = T).
  { eapply connected_subtree_inputs_unique;
      [exact (Permutation_NoDup (Permutation_sym names) distinct)|apply planar_map_connected|exact cut| |].
    - exact (planar_map_output tau).
    - exact (planar_map_inputs tau). }
  assert (unique : forall f, planar_map_equal D T ins out tau f).
  { intro f. apply (planar_map_chain_equal D T xs names distinct ins out).
    rewrite top.
    apply unique_chain, (planar_map_chain_sound D T ambient xs names ins out). }
  exists tau. split; [exact whole_tree|]. split; [exact top|]. split; [exact unique|].
  split; [|exact witness].
  exists ins, out. split; [reflexivity|]. split; [reflexivity|]. now exists tau.
Qed.

Theorem named_positive_total_cell : positive_total_cell_case.
Proof.
  intros Γ T ambient D xs names g shaped together factors n.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  pose proof (positive_total_cell_the_cell D T ambient xs names distinct g shaped together) as total.
  cbv zeta in total.
  destruct total as (data & canonical & degree & tau & table & labels & faces & fills & unique & kernel).
  exists (connected_at_root T T (SimultaneousWhiskCoherence.rooted_cut_reflexive T)).
  exists (positive_total_gap_bound T g n (shaped_total_gap_dimension T g shaped together)).
  exists data. split; [exact canonical|]. split; [exact degree|]. exists tau.
  split; [exact table|]. split; [exact labels|]. split; [exact faces|].
  split; [exact fills|]. split; [exact unique|].
  intros A t u profile dimension left_value right_value.
  pose proof (kernel A t u profile dimension left_value right_value) as named.
  split; [exact named|].
  intros Σ checked formed free.
  apply (Logic.proj1 (kernel_SC_iff_semantic_SC Γ T ambient Σ checked names (cell To g A t u) formed free)).
  exact (ex_intro _ _ named).
Qed.

Theorem named_total_cell_gap_classification : total_cell_gap_classification.
Proof. exact total_cell_classification. Qed.
