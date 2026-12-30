(* A typed endpoint has at most one certified interpretation on a fixed piece. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarComplexOrder PlanarPieces.
From CaTTExp.Facts Require Import ChainCorrespondence OperationFreeTyping PieceFillers
  PlanarMapValues Presupposition ResultTypeFormation TypedPieceEquality TypedPieceFrames
  TypedValueUniqueness.

Section Certificate.
Context (Γ : list ty) (T C : tree).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (ambient : planar D T) (cut : connected_subtree C T).
Context (g : nat) (bound : g <= length (tree_inputs C)).
Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T C cut) ambient).
Local Abbreviation cells := (connected_piece_cells D T ambient C cut g bound).
Local Abbreviation top := (PieceFillers.kernel_top D T C ambient cut g bound).
Local Abbreviation lower := (piece_lower_boundary Γ T C ambient cut g bound).
Local Abbreviation equal := (piece_cell_equal D C typed g bound).

Definition certified_piece_value B t (x : cells (levels B)) : Prop :=
  value_of D xs t (top _ x) /\ lower B x.

Local Lemma piece_filler_change_faces k (a b a' b' : cells k) (w : cells (S k)) :
  equal k a a' -> equal k b b' ->
  piece_cell_filler D C typed g bound k a' b' w ->
  piece_cell_filler D C typed g bound k a b w.
Proof.
  intros [comp_a face_a] [comp_b face_b] (comp_l & comp_r & left & right).
  repeat split; try congruence.
  - eapply table_eq_trans; [exact left|now apply table_eq_sym].
  - eapply table_eq_trans; [exact right|now apply table_eq_sym].
Qed.

Theorem certified_piece_value_unique Σ B t (x y : cells (levels B)) :
  definitions_ok Σ -> Permutation (tree_vars T) xs ->
  derivable Σ (j_tm Γ t B) -> operation_free t -> operation_free_ty B ->
  certified_piece_value B t x -> certified_piece_value B t y ->
  equal (levels B) x y.
Proof.
  intros checked names. revert t x y.
  induction B as [|inputs output|kind h B IH a b]; intros t x y derivation free free_B [vx bx] [vy by'].
  - contradiction.
  - apply (Logic.proj2 (piece_point_chain_equal D T C ambient cut xs names (seq_NoDup _ _) g bound x y)).
    exact (typed_operation_free_value_unique Σ Γ t _ _ _ _ _ checked derivation free vx vy).
  - destruct kind; [|contradiction].
    cbn [piece_lower_boundary] in bx, by'.
    destruct bx as (-> & a1 & b1 & va1 & vb1 & ba1 & bb1 & fill_x).
    destruct by' as (_ & a2 & b2 & va2 & vb2 & ba2 & bb2 & fill_y).
    destruct (term_presupposition Σ Γ t _ checked derivation) as [_ formed].
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [da db].
    inversion free_B as [| |? ? ? ? ? free_base free_a free_b]; subst.
    assert (sa : equal (levels B) a1 a2) by (exact (IH a a1 a2 da free_a free_base (conj va1 ba1) (conj va2 ba2))).
    assert (sb : equal (levels B) b1 b2) by (exact (IH b b1 b2 db free_b free_base (conj vb1 bb1) (conj vb2 bb2))).
    pose proof (piece_filler_change_faces _ _ _ _ _ _ sa sb fill_y) as fill_y'.
    destruct (piece_fillers_share_lower_rows D C typed g bound _ a1 b1 x y fill_x fill_y')
      as [same below].
    pose proof (typed_operation_free_value_unique Σ Γ t _ _ _ _ _ checked derivation free vx vy) as top_same.
    destruct x as [c x], y as [d y]. cbn [fst] in same. subst d.
    pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names (seq_NoDup _ _) g bound _ (c,x)) as cx.
    pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names (seq_NoDup _ _) g bound _ (c,y)) as cy.
    split; [reflexivity|].
    apply (Logic.proj2 (nu_equal_on_common_lower_rows _ _ x y below)).
    apply (Logic.proj2 (positive_chain_equiv (piece_basis_eq_dec _ _ _ _) _ _)).
    exact (Logic.proj2 (related_chain_permutation_iff _
      (PieceFillers.basis_unique _ _ _ ambient cut g c)
      (PieceFillers.generator_unique _ _ _ ambient cut g c) _ _ _ _ cx cy) top_same).
Qed.
End Certificate.
