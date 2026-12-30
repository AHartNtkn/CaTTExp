(* The first three arrow parts are the cylinder type and the two
   endpoint comparisons. The fourth part also uses the moved cylinder. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank PostcomposeRank PartialSignatureRank
  ArrowBoundaryRank ArrowEndpointRank ArrowFuel.

Definition arrow_end_part_multiplier g := (4*g+5) * endpoint_multiplier g (2+g).

Local Lemma arrow_endpoint_comparison_rank cost g n I H (side : bool) c p :
  1 <= n -> hom_extent g H -> hom_parts_rank cost n H ->
  term_rank cost (if side then I_1 I else I_0 I) <= n ->
  term_rank cost c <= n -> term_rank cost p <= n ->
  type_rank cost (eqT (ty_of (set_gap (I_at I) (end_hom I side H)))
    (term (at_end I side (Cel H c))) p) <= arrow_end_part_multiplier g*n.
Proof.
  intros positive H_shape H_parts endpoint c_small p_small.
  set (C := Cel H c).
  set (E := endpoint_multiplier g (2+g)).
  set (A := set_gap (I_at I) (end_hom I side H)).
  assert (ranked : bounded_cell cost g n C) by exact (conj H_shape (conj H_parts c_small)).
  destruct (at_end_cell_rank cost g n I side C positive ranked endpoint) as [A_shape [A_parts endpoint_term]].
  unfold C in A_shape, A_parts. rewrite at_end_hom_independent in A_shape, A_parts.
  change (hom_extent g A) in A_shape.
  change (hom_parts_rank cost (E*n) A) in A_parts.
  assert (E_positive : 1 <= E) by (unfold E; apply endpoint_multiplier_positive).
  assert (available : n <= E*n).
  { rewrite <- Nat.mul_1_l at 1. now apply Nat.mul_le_mono_r. }
  pose proof (ranked_hom_type cost g (E*n) A ltac:(lia) A_shape A_parts) as A_rank.
  fold C A. rewrite equality_type_rank.
  unfold arrow_end_part_multiplier. fold E.
  rewrite <- Nat.mul_assoc. replace (4*g+5) with ((4*g+2)+3) by lia.
  rewrite Nat.mul_add_distr_r. fold E in endpoint_term. lia.
Qed.

Lemma arrow_end_parts_rank cost g n Xs Ys A bs p q r i c k0 k1 :
  i < 3 -> 16 <= n ->
  hom_extent g (arr_hom Xs Ys A bs) -> hom_parts_rank cost n (arr_hom Xs Ys A bs) ->
  term_rank cost c <= n -> term_rank cost p <= n -> term_rank cost q <= n ->
  type_rank cost (arr_part Xs Ys A bs p q r i c k0 k1) <= arrow_end_part_multiplier g*n.
Proof.
  intros part enough shape pieces c_small p_small q_small. destruct i as [|[|[|i]]]; [| | |lia].
  - change (type_rank cost (ty_of (arr_hom Xs Ys A bs)) <= arrow_end_part_multiplier g*n).
    eapply Nat.le_trans; [exact (ranked_hom_type cost g n _ ltac:(lia) shape pieces)|].
    apply Nat.mul_le_mono_r. unfold arrow_end_part_multiplier.
    pose proof (endpoint_multiplier_positive g (2+g)). nia.
  - exact (arrow_endpoint_comparison_rank cost g n (the_I (length Xs)) (arr_hom Xs Ys A bs) false c p
      ltac:(lia) shape pieces enough c_small p_small).
  - exact (arrow_endpoint_comparison_rank cost g n (the_I (length Xs)) (arr_hom Xs Ys A bs) true c q
      ltac:(lia) shape pieces enough c_small q_small).
Qed.
