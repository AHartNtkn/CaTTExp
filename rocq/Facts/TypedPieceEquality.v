(* Equality-head SC compares the actual cells interpreting its endpoints. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import ChainCorrespondence GeneratorGapUniqueness
  PlanarMapValues PieceFillers TypedPieceFrames TypedMapPieceFillers TypedValueUniqueness.

Local Lemma nu_equal_on_common_lower_rows K n (x y : nu K n) :
  parallel_below K n (proj1_sig x) (proj1_sig y) ->
  (nu_equal K n x y <->
    chain_eq (positive_chain (proj1_sig x n false)) (positive_chain (proj1_sig y n false))).
Proof.
  intros lower. split.
  - intros equal f. exact (equal n false f).
  - intros top i side f.
    destruct (Nat.lt_trichotomy i n) as [below|[->|above]].
    + now apply lower.
    + destruct side; [|exact (top f)].
      rewrite <- (nu_top _ _ _ (proj2_sig x)), <- (nu_top _ _ _ (proj2_sig y)).
      exact (top f).
    + unfold row. rewrite (nu_truncate _ _ _ (proj2_sig x) i side above),
        (nu_truncate _ _ _ (proj2_sig y) i side above). reflexivity.
Qed.

Local Lemma typed_equality_sc_iff Σ Γ l r B g a b :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l B) -> derivable Σ (j_tm Γ r B) ->
  operation_free l -> operation_free r ->
  value_of (tyat Γ) (seq 0 (length Γ)) l a -> value_of (tyat Γ) (seq 0 (length Γ)) r b ->
  (SC (tyat Γ) (seq 0 (length Γ)) (cell Eq g B l r) <-> Permutation a b).
Proof.
  intros checked typed_l typed_r free_l free_r left right. split.
  - intros [z witness]. inversion witness as [| |D xs h A t u a' b' left' right' same]; subst.
    transitivity a'.
    + exact (typed_operation_free_value_unique Σ Γ l B _ _ _ _ checked typed_l free_l left left').
    + transitivity b'; [exact same|].
      exact (typed_operation_free_value_unique Σ Γ r B _ _ _ _ checked typed_r free_r right' right).
  - intros equal. exists nil. eapply one_eq; eassumption.
Qed.

Theorem typed_positive_equality_SC_iff_piece_equality Σ Γ T
    (ambient : planar (tyat Γ) T) (names : Permutation (tree_vars T) (seq 0 (length Γ)))
    g h B a b l r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l (cell To g B a b)) ->
  derivable Σ (j_tm Γ r (cell To g B a b)) ->
  operation_free l -> operation_free r -> operation_free_ty (cell To g B a b) ->
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells (tyat Γ) T ambient C cut g bound (S (levels B))),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
    value_of D xs l (PieceFillers.kernel_top D T C ambient cut g bound _ x) /\
    value_of D xs r (PieceFillers.kernel_top D T C ambient cut g bound _ y) /\
    (SC D xs (cell Eq h (cell To g B a b) l r) <->
      piece_cell_equal D C typed g bound (S (levels B)) x y).
Proof.
  intros checked typed_l typed_r free_l free_r free_ty.
  destruct (typed_positive_parallel_endpoints_common_piece Σ Γ T ambient names
    g B a b l r checked typed_l typed_r free_l free_r free_ty)
    as (C & cut & bound & x & y & shape & left & right & component & lower).
  exists C, cut, bound, x, y. split; [exact shape|]. split; [exact left|]. split; [exact right|].
  rewrite (typed_equality_sc_iff Σ Γ l r _ h _ _ checked typed_l typed_r free_l free_r left right).
  destruct x as [c x], y as [d y]. cbn [fst] in component. subst d.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  pose proof (PieceFillers.kernel_top_spec _ _ _ ambient cut _ names distinct g bound _ (c,x)) as source.
  pose proof (PieceFillers.kernel_top_spec _ _ _ ambient cut _ names distinct g bound _ (c,y)) as target.
  rewrite <- (related_chain_permutation_iff _
    (PieceFillers.basis_unique _ _ _ ambient cut g c)
    (PieceFillers.generator_unique _ _ _ ambient cut g c) _ _ _ _ source target).
  unfold piece_cell_equal. cbn [fst snd] in lower |- *.
  rewrite (nu_equal_on_common_lower_rows _ _ x y lower), positive_chain_equiv;
    [tauto|apply piece_basis_eq_dec].
Qed.

Theorem typed_map_equality_SC_iff_piece_point_equality Σ Γ T
    (ambient : planar (tyat Γ) T) (names : Permutation (tree_vars T) (seq 0 (length Γ)))
    g ins out h l r :
  let D := tyat Γ in
  let xs := seq 0 (length Γ) in
  let A := maps (map var ins) (var out) in
  g <= length ins ->
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l A) -> derivable Σ (j_tm Γ r A) ->
  operation_free l -> operation_free r ->
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells D T ambient C cut g bound 0),
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    tree_inputs C = ins /\ root C = out /\
    value_of D xs l (piece_point_chain D T C ambient cut g bound x) /\
    value_of D xs r (piece_point_chain D T C ambient cut g bound y) /\
    (SC D xs (cell Eq h A l r) <-> piece_cell_equal D C typed g bound 0 x y).
Proof.
  intros D xs A fits checked typed_l typed_r free_l free_r.
  destruct (typed_parallel_maps_common_piece Σ Γ T ambient names g ins out l r fits
    checked typed_l typed_r free_l free_r) as (C & cut & bound & x & y & inputs & output & left & right).
  exists C, cut, bound, x, y.
  split; [exact inputs|]. split; [exact output|]. split; [exact left|]. split; [exact right|].
  change (SC (tyat Γ) (seq 0 (length Γ)) (cell Eq h A l r) <->
    piece_cell_equal D C (Logic.proj1 (connected_subtree_properties D T C cut) ambient) g bound 0 x y).
  rewrite (typed_equality_sc_iff Σ Γ l r A h _ _ checked typed_l typed_r free_l free_r left right).
  symmetry.
  exact (piece_point_chain_equal D T C ambient cut xs names (seq_NoDup (length Γ) 0) g bound x y).
Qed.
