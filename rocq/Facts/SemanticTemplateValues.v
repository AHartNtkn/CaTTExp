(* Select the value of a coherence in its source piece before substitution. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu PlanarPieces PlanarMaps.
From CaTTExp.Facts Require Import PieceFillers PlanarMapValues PlanarImageFunctor SemanticCoherenceDecision
  TypedEqualityTowers TypedPieceFrames.
Import ListNotations.

Section Template.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Local Abbreviation cells cut := (connected_piece_cells D T ambient _ cut).
Local Abbreviation typed cut := (Logic.proj1 (connected_subtree_properties D T _ cut) ambient).
Local Abbreviation top cut := (PieceFillers.kernel_top D T _ ambient cut).
Local Abbreviation identity cut := (TypedEqualityTowers.piece_identity Γ T _ ambient cut).

Definition selected_template_filler g B l r C (cut : connected_subtree C T) bound
    (x y : cells cut g bound (levels B)) (w : cells cut g bound (S (levels B))) : Prop :=
  base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
  value_of D xs l (top cut g bound _ x) /\ value_of D xs r (top cut g bound _ y) /\
  piece_lower_boundary Γ T C ambient cut g bound B x /\
  piece_lower_boundary Γ T C ambient cut g bound B y /\
  piece_cell_filler D C (typed cut) g bound (levels B) x y w /\
  forall w', piece_cell_filler D C (typed cut) g bound (levels B) x y w' ->
    piece_cell_equal D C (typed cut) g bound _ w w'.

Inductive semantic_template_value : ty -> list gcell -> Prop :=
| template_map ins out (f : planar_map D T ins out) :
    (forall h, planar_map_equal D T ins out f h) ->
    semantic_template_value (maps (map var ins) (var out)) (planar_map_chain D T ins out f)
| template_filler g B l r C (cut : connected_subtree C T) bound
    (x y : cells cut g bound (levels B)) (w : cells cut g bound (S (levels B))) :
    selected_template_filler g B l r C cut bound x y w ->
    semantic_template_value (cell To g B l r) (top cut g bound _ w)
| template_object_identity g X :
    In X xs -> D X = star ->
    semantic_template_value (cell Eq g star (var X) (var X)) []
| template_piece_identity h B l r C (cut : connected_subtree C T) g bound n (x y : cells cut g bound n) :
    equality_piece_values Γ T C ambient cut g bound B l r n x y ->
    piece_cell_equal D C (typed cut) g bound n x y ->
    semantic_template_value (cell Eq h B l r) (top cut g bound _ (identity cut g bound n x)).

Theorem semantic_SC_selects_template A :
  semantic_SC Γ T ambient A -> exists z, semantic_template_value A z.
Proof.
  destruct A as [|inputs output|k h B l r].
  - contradiction.
  - intros (ins & out & -> & -> & f & unique). eexists. exact (template_map ins out f unique).
  - destruct k.
    + intros (C & cut & bound & x & y & profile & left & right & lower_l & lower_r & w & filler & unique).
      eexists. eapply (template_filler h B l r C cut bound x y w).
      exact (conj profile (conj left (conj right (conj lower_l (conj lower_r (conj filler unique)))))).
    + destruct B as [|inputs output|k g B a b].
      * intros (X & -> & -> & declared & object). exists []. now apply template_object_identity.
      * intros (C & cut & bound & x & y & profile & left & right & _ & _ & equal).
        cbn [view base_of] in profile. injection profile as -> ->.
        eexists. exact (template_piece_identity h _ l r C cut h bound 0 x y
          (equality_map_values Γ T C ambient cut h bound l r x y left right) equal).
      * destruct k.
        -- intros (C & cut & bound & x & y & profile & left & right & lower_l & lower_r & equal).
           eexists. exact (template_piece_identity h _ l r C cut g bound _ x y
             (equality_directed_values Γ T C ambient cut g bound B a b l r x y profile lower_l lower_r left right) equal).
        -- intros (C & cut & bound & n & x & y & values & equal).
           eexists. exact (template_piece_identity h (cell Eq g B a b) l r C cut h bound n x y values equal).
Qed.

Theorem selected_template_readback A z :
  Permutation (tree_vars T) xs -> semantic_template_value A z -> the_cell D xs A z.
Proof.
  intros names selected.
  assert (distinct : NoDup xs) by apply seq_NoDup.
  destruct selected as
    [ins out f unique
    |g B l r C cut bound [component x] [component' y] w (profile & left & right & lower_l & lower_r & filler & unique)
    |g X declared object
    |h B l r C cut g bound n x y values equal].
  - apply Coherence.one_map. split; [now apply planar_map_chain_sound|].
    intros other formed.
    destruct (planar_map_chain_complete D T ambient xs names distinct ins out other formed) as (h & <-).
    apply (Logic.proj1 (planar_map_chain_equal D T xs names distinct ins out f h)), unique.
  - assert (same : component = component') by (destruct filler as [first [second _]]; cbn in first, second; congruence).
    subst component'.
    assert (at_left := PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound _ (component,x)).
    assert (at_right := PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound _ (component,y)).
    assert (at_w := PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound _ w).
    destruct filler as [same_w [same_y faces]].
    rewrite same_w in at_w.
    assert (fills : piece_cell_filler D C (typed cut) g bound (levels B) (component,x) (component,y) w)
      by (split; [exact same_w|now split]).
    pose proof (Logic.proj1 (connected_piece_unique_filler_iff D T C ambient cut xs names distinct
      g bound component _ x y _ _ at_left at_right (top cut g bound _ w))
      (ex_intro _ w (conj fills (conj at_w unique)))) as [_ one].
    exact (Coherence.one_cell D xs g B l r (tree_inputs C) (root C) _ _ _ profile left right one).
  - eapply Coherence.one_eq; [apply Coherence.value_ob|apply Coherence.value_ob|reflexivity]; assumption.
  - rewrite TypedEqualityTowers.piece_identity_top.
    pose proof (equality_piece_values_raw Γ T C ambient cut g bound B l r n x y values) as raw.
    assert (tops : Permutation (top cut g bound n x) (top cut g bound n y)).
    { destruct equal as [component same].
      destruct x as [c x], y as [d y]. cbn [fst] in component. subst d.
      assert (at_x := PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound _ (c,x)).
      assert (at_y := PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound _ (c,y)).
      eapply (Logic.proj1 (ChainCorrespondence.related_chain_permutation_iff _
        (PieceFillers.basis_unique D T C ambient cut g c)
        (PieceFillers.generator_unique D T C ambient cut g c) _ _ _ _ at_x at_y)).
      eapply (Logic.proj1 (DirectedComplex.positive_chain_equiv
        (PlanarComplexOrder.piece_basis_eq_dec D C (typed cut) g) _ _)).
      intro test. exact (same n false test). }
    destruct B as [|ins out|k i B a b]; [inversion values| |].
    + destruct raw as [left right]. exact (Coherence.one_eq D xs h _ l r _ _ left right tops).
    + destruct k.
      * destruct raw as [left right]. exact (Coherence.one_eq D xs h _ l r _ _ left right tops).
      * destruct B; destruct raw as [left right]; eapply Coherence.one_eq; eauto using Permutation_refl.
Qed.
End Template.
