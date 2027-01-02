(* Read maps between edges of the planar unit-labelled chain in the
   kernel's free planar structure. Each interval has one point label
   at each vertex. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces PlanarMaps.
From CaTTExp.Soundness Require Import PlanarUnaryIntervals.
Import ListNotations.

Definition planar_unary_lookup (x : nat) : ty :=
  if Nat.even x then star else maps [var (x - 1)] (var (S x)).

Lemma planar_unary_lookup_edge x : planar_unary_lookup (2 * x) = star.
Proof. unfold planar_unary_lookup. now rewrite Nat.even_mul. Qed.

Lemma planar_unary_lookup_arrow x : planar_unary_lookup (2 * x + 1) = maps [var (2 * x)] (var (2 * S x)).
Proof.
  unfold planar_unary_lookup. rewrite Nat.even_add, Nat.even_mul. cbn [Nat.even Bool.eqb andb].
  replace (2 * x + 1 - 1) with (2 * x) by lia.
  replace (S (2 * x + 1)) with (2 * S x) by lia. reflexivity.
Qed.

Theorem planar_unary_interval_typed a n : planar planar_unary_lookup (planar_unary_interval a n).
Proof.
  induction n as [|n IH].
  - constructor. apply planar_unary_lookup_edge.
  - cbn [planar_unary_interval]. constructor.
    + apply planar_unary_lookup_edge.
    + cbn. lia.
    + cbn [map]. rewrite planar_unary_interval_root.
      constructor.
      * rewrite planar_unary_lookup_arrow. replace (S (a + n)) with (a + S n) by lia. reflexivity.
      * constructor.
    + now constructor.
Qed.

Local Lemma planar_unary_vertex_singleton a n V :
  In V (tree_vertices (planar_unary_interval a n)) ->
  vertex_variables V = [root V - 1].
Proof.
  induction n as [|n IH]; cbn [planar_unary_interval tree_vertices flat_map]; [contradiction|].
  rewrite app_nil_r. intros [<- | below].
  - cbn [vertex_variables root globe_vars]. f_equal. lia.
  - now apply IH.
Qed.

Local Lemma lookup_level_zero x : levels (planar_unary_lookup x) = 0.
Proof. unfold planar_unary_lookup. destruct (Nat.even x); reflexivity. Qed.

Definition planar_unary_map_between n first last (ordered : first <= last) (in_range : last <= n) :
  planar_map planar_unary_lookup (planar_unary_interval 0 n) [2 * first] (2 * last).
Proof.
  refine (Build_planar_map _ _ _ _ (planar_unary_interval first (last - first))
    _ _ _ (fun v => v - 1) _).
  - change (connected_subtree (planar_unary_interval (0 + first) (last - first)) (planar_unary_interval 0 n)).
    apply planar_unary_interval_connected. lia.
  - apply planar_unary_interval_inputs.
  - rewrite planar_unary_interval_root. lia.
  - intros V inside. split.
    + rewrite (planar_unary_vertex_singleton _ _ _ inside). now left.
    + apply lookup_level_zero.
Defined.

Theorem planar_unary_map_between_unique n first last
  (u v : planar_map planar_unary_lookup (planar_unary_interval 0 n) [2 * first] (2 * last)) :
  planar_map_equal _ _ _ _ u v.
Proof.
  pose proof (planar_unary_connected_interval_exact _ _ _ _ (planar_map_connected u)
    (planar_map_inputs u) (planar_map_output u)) as [_ [_ left]].
  pose proof (planar_unary_connected_interval_exact _ _ _ _ (planar_map_connected v)
    (planar_map_inputs v) (planar_map_output v)) as [_ [_ right]].
  split; [now rewrite left, right|].
  intros V inside.
  pose proof (proj1 (planar_map_labels_zero u V inside)) as u_label.
  assert (v_inside : In V (tree_vertices (planar_map_tree v))) by now rewrite right, <- left.
  pose proof (proj1 (planar_map_labels_zero v V v_inside)) as v_label.
  rewrite left in inside.
  pose proof (planar_unary_vertex_singleton _ _ _ inside) as singleton.
  rewrite singleton in u_label, v_label.
  destruct u_label as [first_eq | []], v_label as [last_eq | []]. congruence.
Qed.

Corollary planar_unary_map_between_iff n first last :
  (exists u : planar_map planar_unary_lookup (planar_unary_interval 0 n) [2 * first] (2 * last),
    forall v, planar_map_equal _ _ _ _ u v) <-> first <= last /\ last <= n.
Proof.
  split.
  - intros [u _].
    pose proof (planar_unary_connected_interval_exact _ _ _ _ (planar_map_connected u)
      (planar_map_inputs u) (planar_map_output u)) as [lower [upper _]].
    now split.
  - intros [lower upper]. exists (planar_unary_map_between n first last lower upper).
    apply planar_unary_map_between_unique.
Qed.
