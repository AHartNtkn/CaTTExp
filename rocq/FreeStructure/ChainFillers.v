(* A filler retains the common lower rows of its endpoints. Its remaining
   information is the positive top chain, including multiplicities. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation.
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

Section Parallelism.
Context (K : directed_complex)
  (eq_dec : forall a b : dc_basis K, {a = b} + {a <> b}).

Local Definition same_row (left right : list (dc_basis K)) : bool :=
  forallb (fun a => Nat.eqb (count_occ eq_dec left a) (count_occ eq_dec right a))
    (left ++ right).

Local Lemma same_row_spec left right :
  same_row left right = true <-> chain_eq (positive_chain left) (positive_chain right).
Proof.
  unfold same_row. rewrite positive_chain_equiv with (eq_dec := eq_dec).
  rewrite (Permutation_count_occ eq_dec), forallb_forall.
  split.
  - intros counted a.
    destruct (in_dec eq_dec a (left ++ right)) as [inside | absent].
    + apply Nat.eqb_eq. now apply counted.
    + assert (left_absent : ~ In a left) by (intro H; apply absent, in_or_app; now left).
      assert (right_absent : ~ In a right) by (intro H; apply absent, in_or_app; now right).
      now apply (count_occ_not_In eq_dec) in left_absent, right_absent; rewrite left_absent, right_absent.
  - intros counted a _. now apply Nat.eqb_eq.
Qed.

Definition parallel_below_b k (x y : table K) : bool :=
  forallb (fun i => same_row (x i false) (y i false) &&
                    same_row (x i true) (y i true)) (seq 0 k).

Theorem parallel_below_b_spec k x y :
  parallel_below_b k x y = true <-> parallel_below K k x y.
Proof.
  unfold parallel_below_b, parallel_below. rewrite forallb_forall.
  split.
  - intros checked i side f below.
    assert (inside : In i (seq 0 k)) by (apply in_seq; split; [apply Nat.le_0_l|exact below]).
    specialize (checked i inside). apply andb_true_iff in checked as [lower higher].
    unfold row. destruct side; now apply same_row_spec.
  - intros parallel i inside.
    apply in_seq in inside as [_ below]. apply andb_true_iff.
    split; apply same_row_spec; intro f; now apply parallel.
Qed.
End Parallelism.
