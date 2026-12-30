From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import TopDegreeFillers TotalPieceTables GlobeTopIncidence.

Local Lemma vertex_top_degree_primitive D V (typed : vertex_globular D V) :
  NoDup (vertex_variables V) -> 0 < vertex_globe_height V ->
  degree_boundary_primitive (vertex_complex D V typed) (vertex_globe_height V).
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  apply globe_top_degree_primitive.
Defined.

Theorem vertex_complexes_top_degree_primitive D vs (typed : Forall (vertex_globular D) vs) :
  Forall (fun V => NoDup (vertex_variables V)) vs -> 0 < vertices_height vs ->
  degree_boundary_primitive (tensor_product (vertex_complexes D vs typed)) (vertices_height vs).
Proof.
  revert typed. induction vs as [|V rest IH]; intros typed distinct positive.
  - exfalso. exact (Nat.lt_irrefl _ positive).
  - change (degree_boundary_primitive
      (tensor_complex (vertex_complex D V (Forall_inv typed))
        (tensor_product (vertex_complexes D rest (Forall_inv_tail typed))))
      (vertex_globe_height V + vertices_height rest)).
    destruct (Nat.eq_dec (vertex_globe_height V) 0) as [zero|nonzero].
    + apply tensor_boundary_primitive_right.
      * apply vertex_complex_degree_bound.
      * apply vertex_complexes_degree_bound.
      * apply IH; [exact (Forall_inv_tail distinct)|].
        change (0 < vertex_globe_height V + vertices_height rest) in positive. lia.
    + apply tensor_boundary_primitive_left.
      * apply vertex_complex_degree_bound.
      * apply vertex_complexes_degree_bound.
      * apply vertex_top_degree_primitive; [exact (Forall_inv distinct)|lia].
Defined.

Theorem piece_complex_top_degree_primitive D T (typed : planar D T) g :
  NoDup (tree_vars T) -> 0 < vertices_height (gap_factors T g) ->
  degree_boundary_primitive (piece_complex D T typed g) (vertices_height (gap_factors T g)).
Proof.
  intros distinct positive. apply vertex_complexes_top_degree_primitive; [|exact positive].
  now apply gap_factor_variables_nodup.
Defined.
