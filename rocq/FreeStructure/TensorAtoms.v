(* The tensor of two basis atoms is the atom on the pair. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisAtoms TensorTables.
Import ListNotations.

Theorem tensor_basis_atom K L (a : dc_basis K) (b : dc_basis L) x y :
  basis_atom K a x -> basis_atom L b y ->
  basis_atom (tensor_complex K L) (a,b) (tensor_table K L x y).
Proof.
  intros [valid_x top_x disjoint_x] [valid_y top_y disjoint_y]. constructor.
  - apply tensor_table_cell; assumption.
  - intro side.
    change (tensor_table K L x y (dc_degree a + dc_degree b) side = [(a,b)]).
    rewrite tensor_table_top by assumption. now rewrite (top_x side), top_y.
  - intros k smaller [p q] negative positive.
    change (k < dc_degree a + dc_degree b) in smaller.
    apply tensor_table_in in negative as (i & j & total & np & nq).
    apply tensor_table_in in positive as (i' & j' & total' & pp & pq).
    assert (left_degree : dc_degree p = i).
    { pose proof (nu_grade _ _ _ valid_x i false) as graded.
      rewrite Forall_forall in graded. now apply graded. }
    assert (right_degree : dc_degree p = i').
    { pose proof (nu_grade _ _ _ valid_x i' true) as graded.
      rewrite Forall_forall in graded. now apply graded. }
    assert (i = i') as <- by lia.
    assert (j = j') as <- by lia.
    destruct (Nat.lt_ge_cases i (dc_degree a)) as [lower | ge].
    + exact (disjoint_x i lower p np pp).
    + assert (other_lower : j < dc_degree b) by lia.
      unfold tensor_side in nq, pq. destruct (Nat.odd i); cbn [xorb] in nq, pq.
      * exact (disjoint_y j other_lower q pq nq).
      * exact (disjoint_y j other_lower q nq pq).
Qed.

Theorem tensor_unital_basis K L : unital_basis K -> unital_basis L ->
  unital_basis (tensor_complex K L).
Proof.
  intros unital_K unital_L [a b].
  destruct (unital_K a) as [x valid_x], (unital_L b) as [y valid_y].
  exists (tensor_table K L x y). now apply tensor_basis_atom.
Qed.

Theorem tensor_product_unital_basis factors :
  Forall unital_basis factors -> unital_basis (tensor_product factors).
Proof.
  induction 1; cbn [tensor_product]; [apply point_unital_basis|now apply tensor_unital_basis].
Qed.
