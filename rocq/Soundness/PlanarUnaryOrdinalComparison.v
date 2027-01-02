(* On a unit-labelled source chain, the planar readout is represented
   by the very monotone ordinal maps used by UnaryChainSite. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List.
Import ListNotations.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Soundness Require Import SimplicialSets PlanarUnaryIntervals PlanarUnaryReadout.

Lemma planar_interval_positions_iff n p a m :
  monotone_unary_positions n p (planar_unary_interval a m) <->
  p (2 * (a + m)) <= n /\
  (forall k, k < m -> p (2 * (a + k)) <= p (2 * (a + S k))).
Proof.
  induction m as [|m IH].
  - split.
    + intros pos. inversion pos; subst. replace (a + 0) with a by lia. split; [assumption|lia].
    + intros [bound _]. replace (a + 0) with a in bound by lia. now constructor.
  - split.
    + intros pos. inversion pos as [|P g y T before order bound]; subst.
      rewrite planar_unary_interval_root in order.
      split; [exact bound|].
      intros k below. destruct (Nat.eq_dec k m) as [-> | different]; [exact order|].
      apply (proj2 (proj1 IH before)). lia.
    + intros [bound steps].
      pose proof (steps m (Nat.lt_succ_diag_r m)) as order.
      apply position_vertex.
      * apply IH. split; [lia|]. intros k below. apply steps. lia.
      * now rewrite planar_unary_interval_root.
      * exact bound.
Qed.

Local Lemma consecutive_positions_order p m :
  (forall k, k < m -> p (2 * k) <= p (2 * S k)) ->
  forall x y, x <= y -> y <= m -> p (2 * x) <= p (2 * y).
Proof.
  intros steps x y ordered. induction ordered.
  - lia.
  - intros bounded. transitivity (p (2 * m0)).
    + apply IHordered. lia.
    + apply steps. lia.
Qed.

Definition planar_chain_to_ordinal {m n p}
  (shape : planar_diagram_into_unary_chain n p (planar_unary_interval 0 m)) : SimplexMap m n.
Proof.
  pose proof (proj1 (planar_interval_positions_iff n p 0 m)
    (proj1 (planar_diagram_into_unary_chain_iff n p _) shape)) as data.
  pose proof (proj1 data) as bound. pose proof (proj2 data) as steps.
  change (p (2 * m) <= n) in bound.
  assert (ordered : forall x y, x <= y -> y <= m -> p (2 * x) <= p (2 * y)).
  { apply consecutive_positions_order. exact steps. }
  unshelve refine (Build_SimplexMap m n (fun x => exist _ (p (2 * proj1_sig x)) _) _).
  - pose proof (ordered _ _ (proj2_sig x) (Nat.le_refl m)). lia.
  - cbn. intros x y xy. apply ordered; [exact xy|exact (proj2_sig y)].
Defined.

Definition ordinal_chain_positions {m n} (f : SimplexMap m n) (edge : nat) : nat :=
  proj1_sig (simplex_at f (exist _ (Nat.min m (Nat.div2 edge)) (Nat.le_min_l _ _))).

Lemma ordinal_chain_positions_at {m n} (f : SimplexMap m n) (x : SimplexVertex m) :
  ordinal_chain_positions f (2 * proj1_sig x) = proj1_sig (simplex_at f x).
Proof.
  unfold ordinal_chain_positions.
  assert (half : Nat.div2 (2 * proj1_sig x) = proj1_sig x).
  { rewrite Nat.div2_div. now rewrite Nat.mul_comm, Nat.div_mul. }
  f_equal. f_equal. apply simplex_vertex_ext.
  change (Nat.min m (Nat.div2 (2 * proj1_sig x)) = proj1_sig x).
  rewrite half. apply Nat.min_r. exact (proj2_sig x).
Qed.

Theorem ordinal_chain_is_planar {m n} (f : SimplexMap m n) :
  planar_diagram_into_unary_chain n (ordinal_chain_positions f) (planar_unary_interval 0 m).
Proof.
  apply planar_diagram_into_unary_chain_iff, planar_interval_positions_iff.
  split.
  - change (ordinal_chain_positions f (2 * proj1_sig (exist (fun x => x <= m) m (Nat.le_refl m))) <= n).
    rewrite ordinal_chain_positions_at. apply proj2_sig.
  - intros k lower.
    assert (next : S k <= m) by exact lower.
    assert (at_k : k <= m) by lia.
    change (ordinal_chain_positions f (2 * proj1_sig (exist (fun x => x <= m) k at_k)) <=
      ordinal_chain_positions f (2 * proj1_sig (exist (fun x => x <= m) (S k) next))).
    rewrite !ordinal_chain_positions_at. apply simplex_monotone. cbn. lia.
Qed.

Theorem ordinal_chain_round_trip {m n} (f : SimplexMap m n) :
  planar_chain_to_ordinal (ordinal_chain_is_planar f) = f.
Proof.
  apply simplex_map_ext. intros x. apply simplex_vertex_ext.
  change (ordinal_chain_positions f (2 * proj1_sig x) = proj1_sig (simplex_at f x)).
  apply ordinal_chain_positions_at.
Qed.

Lemma planar_unary_interval_edge_index a m x :
  planar_tree_edge x (planar_unary_interval a m) ->
  exists k, k <= m /\ x = 2 * (a + k).
Proof.
  induction m as [|m IH].
  - intros inside. inversion inside; subst.
    exists 0. split; [lia|]. apply planar_unary_interval_root.
  - intros inside. change (planar_tree_edge x (Vertex (Glob (2 * (a + m) + 1) []) 0 (2 * (a + S m))
      [planar_unary_interval a m])) in inside.
    inversion inside as [T at_root|P g y Ts child member occurs]; subst.
    + exists (S m). split; [lia|]. reflexivity.
    + destruct member as [<-|[]].
      destruct (IH occurs) as [k [bound equal]]. exists k. split; [lia|exact equal].
Qed.

Theorem planar_chain_round_trip {m n p}
  (f : planar_diagram_into_unary_chain n p (planar_unary_interval 0 m)) :
  forall edge, planar_tree_edge edge (planar_unary_interval 0 m) ->
  ordinal_chain_positions (planar_chain_to_ordinal f) edge = p edge.
Proof.
  intros edge inside.
  destruct (planar_unary_interval_edge_index _ _ _ inside) as [k [bound ->]].
  change (ordinal_chain_positions (planar_chain_to_ordinal f)
    (2 * proj1_sig (exist (fun k => k <= m) k bound)) = p (2 * k)).
  rewrite ordinal_chain_positions_at. reflexivity.
Qed.
