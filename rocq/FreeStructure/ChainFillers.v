(* A filler retains the common lower rows of its endpoints. Its remaining
   information is the positive top chain, including multiplicities. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu.

Theorem nu_filler_parallel K k (x y : nu K k) (z : nu K (S k)) :
  nu_filler K k x y z -> parallel_below K k (proj1_sig x) (proj1_sig y).
Proof.
  intros [source target] i side test below.
  specialize (source i side test). specialize (target i side test).
  unfold nu_face in source, target. cbn [nu_equal proj1_sig] in source, target.
  unfold row in *. rewrite !face_below in source, target by assumption.
  now rewrite <- source, target.
Qed.

Theorem nu_filler_top_iff K k (x y : nu K k) c :
  (exists z : nu K (S k), nu_filler K k x y z /\ proj1_sig z (S k) false = c) <->
  parallel_below K k (proj1_sig x) (proj1_sig y) /\
  admissible_top K k (proj1_sig x) (proj1_sig y) c.
Proof.
  split.
  - intros (z & filling & top).
    pose proof (nu_filler_parallel K k x y z filling) as parallel.
    split; [exact parallel|].
    apply (filler_top_iff K k _ _ _ (proj2_sig x) (proj2_sig y) parallel).
    exists (proj1_sig z). split; [apply proj2_sig|].
    destruct filling as [source target]. now repeat split.
  - intros [parallel admissible].
    apply (filler_top_iff K k _ _ _ (proj2_sig x) (proj2_sig y) parallel) in admissible.
    destruct admissible as (z & valid & source & target & top).
    exists (exist _ z valid). now repeat split.
Qed.

Theorem nu_fillers_equal_iff_top_permutation K
    (eq_dec : forall a b : dc_basis K, {a = b} + {a <> b})
    k (x y : nu K k) (z z' : nu K (S k)) :
  nu_filler K k x y z -> nu_filler K k x y z' ->
  (nu_equal K (S k) z z' <->
   Permutation (proj1_sig z (S k) false) (proj1_sig z' (S k) false)).
Proof.
  intros [source target] [source' target']. split.
  - intros equal. apply (positive_chain_equiv eq_dec).
    exact (equal (S k) false).
  - intro same. apply (positive_chain_equiv eq_dec) in same.
    apply (filler_eq_from_top K k (proj1_sig x) (proj1_sig y));
      try apply proj2_sig; assumption.
Qed.
