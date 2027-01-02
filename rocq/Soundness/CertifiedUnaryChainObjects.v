(* The kernel's unit-labelled chains are actual objects of the
   certified planar site, including all their declaration names. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Soundness Require Import SimplicialSets PlanarUnaryIntervals PlanarUnaryMaps CertifiedPlanarAssignments.
Import ListNotations.

Lemma planar_unary_interval_names a n :
  tree_vars (planar_unary_interval a n) = rev (seq (2 * a) (2 * n + 1)).
Proof.
  induction n as [|n IH]; [reflexivity|].
  replace (2 * S n + 1) with (S (S (2 * n + 1))) by lia.
  rewrite (seq_S (S (2 * n + 1))), (seq_S (2 * n + 1)), !rev_app_distr. cbn [planar_unary_interval tree_vars globe_vars flat_map app rev].
  rewrite IH, app_nil_r. replace (2 * (a + S n)) with (2 * a + S (2 * n + 1)) by lia.
  replace (2 * (a + n) + 1) with (2 * a + (2 * n + 1)) by lia. reflexivity.
Qed.

Definition certified_unary_chain (n : nat) : CertifiedPlanarObject.
Proof.
  refine {| planar_object_tree := planar_unary_interval 0 n;
    planar_object_lookup := planar_unary_lookup;
    planar_object_formed := planar_unary_interval_typed 0 n |}.
  rewrite planar_unary_interval_names. apply NoDup_rev, seq_NoDup.
Defined.

Lemma certified_unary_chain_name n c :
  In c (planar_object_names (certified_unary_chain n)) <-> c <= 2 * n.
Proof.
  unfold planar_object_names. cbn [certified_unary_chain planar_object_tree].
  rewrite planar_unary_interval_names, <- in_rev, in_seq. lia.
Qed.

Theorem certified_unary_chain_declaration n c :
  In c (planar_object_names (certified_unary_chain n)) ->
  (exists k, k <= n /\ c = 2 * k /\ planar_unary_lookup c = star) \/
  (exists k, k < n /\ c = 2 * k + 1 /\
    planar_unary_lookup c = maps [var (2 * k)] (var (2 * S k))).
Proof.
  rewrite certified_unary_chain_name. intros bound.
  destruct (Nat.Even_or_Odd c) as [[k even] | [k odd]].
  - left. exists k. replace c with (2 * k) in * by lia.
    split; [lia|]. split; [reflexivity|apply planar_unary_lookup_edge].
  - right. exists k. replace c with (2 * k + 1) in * by lia.
    split; [lia|]. split; [reflexivity|apply planar_unary_lookup_arrow].
Qed.

Lemma certified_unary_chain_edge_index n c :
  In c (planar_object_names (certified_unary_chain n)) ->
  planar_unary_lookup c = star -> exists k : SimplexVertex n, c = 2 * proj1_sig k.
Proof.
  intros declared edge.
  destruct (certified_unary_chain_declaration n c declared) as
    [[k [bound [name _]]] | [k [_ [_ arrow]]]].
  - exists (exist _ k bound). exact name.
  - congruence.
Qed.
