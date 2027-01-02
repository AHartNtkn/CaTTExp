(* Edge-preserving diagrams of a kernel planar tree into a unit-labelled
   unary chain. The vertex components use the existing free planar
   maps, so the test applies to arbitrary source trees. *)
From Stdlib Require Import Lia Lists.List.
From CaTTExp.Kernel Require Import PastingDeclarations.
From CaTTExp.FreeStructure Require Import PlanarPieces PlanarMaps.
From CaTTExp.Soundness Require Import PlanarUnaryIntervals PlanarUnaryMaps.
Import ListNotations.

Inductive planar_diagram_into_unary_chain (n : nat) (position : nat -> nat) : tree -> Prop :=
| unary_target_edge x :
    position x <= n ->
    planar_diagram_into_unary_chain n position (Edge x)
| unary_target_vertex P g y children :
    Forall (planar_diagram_into_unary_chain n position) children ->
    inhabited (planar_map planar_unary_lookup (planar_unary_interval 0 n)
      (map (fun T => 2 * position (root T)) children) (2 * position y)) ->
    planar_diagram_into_unary_chain n position (Vertex P g y children).

Inductive monotone_unary_positions (n : nat) (position : nat -> nat) : tree -> Prop :=
| position_edge x : position x <= n -> monotone_unary_positions n position (Edge x)
| position_vertex P g y T :
    monotone_unary_positions n position T ->
    position (root T) <= position y ->
    position y <= n ->
    monotone_unary_positions n position (Vertex P g y [T]).

Theorem planar_diagram_into_unary_chain_iff n position T :
  planar_diagram_into_unary_chain n position T <-> monotone_unary_positions n position T.
Proof.
  split.
  - revert T. apply (nested_tree_ind (fun T => planar_diagram_into_unary_chain n position T -> monotone_unary_positions n position T)).
    + intros x maps. inversion maps. now constructor.
    + intros P g y children IH maps.
      inversion maps as [|? ? ? ? child_maps [cell]]; subst.
      destruct (connected_unary_interval_endpoints _ _ _ (planar_map_connected cell))
        as [a [b [lower [ordered [upper [inputs output]]]]]].
      rewrite (planar_map_inputs cell) in inputs.
      rewrite (planar_map_output cell) in output.
      destruct children as [|child [|child' rest]]; cbn in inputs; try discriminate.
      apply position_vertex.
      * apply (Forall_inv IH), (Forall_inv child_maps).
      * injection inputs as input. lia.
      * lia.
  - induction 1 as [x bound|P g y T child IH order bound].
    + now constructor.
    + apply unary_target_vertex.
      * now constructor.
      * constructor. exact (planar_unary_map_between n _ _ order bound).
Qed.

Corollary planar_diagram_into_unary_requires_unary n position T :
  planar_diagram_into_unary_chain n position T -> unary_pasting T.
Proof.
  rewrite planar_diagram_into_unary_chain_iff. induction 1; now constructor.
Qed.

Inductive planar_tree_edge (x : nat) : tree -> Prop :=
| planar_tree_root_edge T : root T = x -> planar_tree_edge x T
| planar_tree_branch_edge P g y children T :
    In T children -> planar_tree_edge x T -> planar_tree_edge x (Vertex P g y children).

Lemma monotone_unary_positions_bound n p T :
  monotone_unary_positions n p T ->
  forall x, planar_tree_edge x T -> p x <= n.
Proof.
  induction 1; intros e occurs.
  - inversion occurs; subst. exact H.
  - inversion occurs as [U root_eq|P0 g0 y0 ts child member edge]; subst; cbn in *.
    + now subst.
    + destruct member as [<- | []]. now apply IHmonotone_unary_positions.
Qed.

Lemma constant_unary_positions T n p k :
  unary_pasting T -> k <= n ->
  (forall x, planar_tree_edge x T -> p x = k) ->
  monotone_unary_positions n p T.
Proof.
  induction 1 as [x|P g y T unary IH]; intros bound same.
  - constructor. rewrite same; [exact bound|]. now constructor.
  - assert (root_y : p y = k) by (apply same; now constructor).
    assert (inside : forall x, planar_tree_edge x T -> p x = k).
    { intros x occurs. apply same.
      eapply planar_tree_branch_edge; [now left|exact occurs]. }
    constructor.
    + now apply IH.
    + rewrite root_y, inside; [lia|]. now constructor.
    + now rewrite root_y.
Qed.

(* The two edges of the binary spine meet only at the middle vertex,
   even when they are evaluated on an arbitrary planar tree. *)
Theorem planar_unary_binary_spine_intersection T p q :
  planar_diagram_into_unary_chain 1 p T ->
  planar_diagram_into_unary_chain 1 q T ->
  (forall x, planar_tree_edge x T -> p x = S (q x)) ->
  planar_diagram_into_unary_chain 0 q T /\  (forall x, planar_tree_edge x T -> p x = 1 /\ q x = 0).
Proof.
  intros first last agrees.
  assert (bounds := monotone_unary_positions_bound _ _ _
    ((proj1 (planar_diagram_into_unary_chain_iff _ _ _)) first)).
  assert (at_joint : forall x, planar_tree_edge x T -> p x = 1 /\ q x = 0).
  { intros x occurs. specialize (agrees x occurs). specialize (bounds x occurs). split; lia. }
  split; [|exact at_joint].
  apply planar_diagram_into_unary_chain_iff.
  apply (constant_unary_positions T 0 q 0); [eapply planar_diagram_into_unary_requires_unary; exact last | lia |].
  intros x occurs. exact (proj2 (at_joint x occurs)).
Qed.
