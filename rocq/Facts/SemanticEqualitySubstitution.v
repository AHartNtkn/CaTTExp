(* Substitution preserves the common cells underlying equality towers. *)
From CaTTExp.Facts Require Import CoherenceDimensions.
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Lia Logic.Eqdep_dec.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu PlanarPieces.
From CaTTExp.Facts Require Import CoherenceEvalRank MapPreservingImageAssignment
  PieceFillers PlanarCellImage PlanarImageFunctor PlanarImageRows PlanarSemanticAction
  Presupposition ResultTypeFormation SemanticValueSubstitution TypedEqualityTowers
  TypedPieceCertificate TypedPieceFrames ValueImageSubstitution.
Import ListNotations.
Local Open Scope nat_scope.

Section EqualitySubstitution.
Context (Σ : list opaque) (Θ Γ : list ty) (s : list tm)
  (checked : definitions_ok Σ) (substitution : derivable Σ (j_sub Γ s Θ))
  (free_s : Forall operation_free s).
Local Abbreviation D := (tyat Θ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Θ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation f := (at_ s).
Context (source : pasting D xs) (rho : nat -> nat) (v : nat -> list gcell)
  (assignment : planar_assignment D E xs ys rho v)
  (arguments : forall c, In c xs -> assigned_value_of E ys (f c) (v c)).
Local Abbreviation generator_assignment := (map_preserving_generators D xs E ys rho v
  (planar_assignment_maps D E xs ys rho v assignment)).
Context (T U S V : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U).
Context (mapped_inputs : tree_inputs V = map rho (tree_inputs S)).
Context (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V)).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation cells' := (connected_piece_cells E U target V cut' g bound').
Local Abbreviation read := (semantic_piece_row D T S ambient cut g bound).
Local Abbreviation read' := (semantic_piece_row E U V target cut' g bound').
Local Abbreviation cert := (certified_piece_value Θ T S ambient cut g bound).
Local Abbreviation cert' := (certified_piece_value Γ U V target cut' g bound').
Local Abbreviation rows_sub := (semantic_piece_rows_substitution Σ Θ Γ s checked substitution free_s
  source rho v assignment arguments T U S V ambient target cut cut' g bound bound').
Local Abbreviation src_values := (equality_piece_values Θ T S ambient cut g bound).
Local Abbreviation dst_values := (equality_piece_values Γ U V target cut' g bound').

Local Ltac align_dimensions :=
  repeat match goal with
  | same : existT _ _ _ = existT _ _ _ |- _ =>
      apply (inj_pair2_eq_dec nat Nat.eq_dec) in same; subst
  end.

Theorem semantic_equality_piece_rows_substitution A l r n (x y : cells n) :
  src_values A l r n x y ->
  derivable Σ (j_tm Θ l A) -> derivable Σ (j_tm Θ r A) ->
  operation_free l -> operation_free r -> operation_free_ty A ->
  forall n' (x' y' : cells' n'),
  dst_values (sub_ty f A) (sub f l) (sub f r) n' x' y' ->
  n' = n /\
  (forall i side, Permutation (read' n' x' i side) (flat_map (image v) (read n x i side))) /\
  (forall i side, Permutation (read' n' y' i side) (flat_map (image v) (read n y i side))).
Proof.
  intros values.
  induction values as [l r x y val_l val_r|B a b l r x y base lower_l lower_r val_l val_r|
    X l r edge S_edge zero object top_edge val_l val_r|
    B a b l r n x y previous IH same val_l val_r];
    intros typed_l typed_r free_l free_r free_A n' x' y' values'.
  - inversion values' as [l' r' u w val_l' val_r'| | |]; subst. align_dimensions.
    split; [reflexivity|]. split.
    + eapply (rows_sub (maps (map var (tree_inputs S)) (var (root S))) l x x'); [exact typed_l|exact free_l|exact free_A|now split|now split].
    + eapply (rows_sub (maps (map var (tree_inputs S)) (var (root S))) r y y');
        [exact typed_r|exact free_r|exact free_A|now split|now split].
  - inversion values' as [|B' a' b' l' r' u w base' lower_l' lower_r' val_l' val_r'| |]; subst. align_dimensions.
    split; [cbn [levels]; now rewrite CoherenceDimensions.sub_levels|]. split.
    + eapply (rows_sub (cell To g B a b) l x x'); [exact typed_l|exact free_l|exact free_A|now split|now split].
    + eapply (rows_sub (cell To g B a b) r y y'); [exact typed_r|exact free_r|exact free_A|now split|now split].
  - subst S g.
    inversion values' as [| |Y l' r' edge' V_edge _ _ top_edge' _ _|B' a' b' l' r' m u w impossible _ _ _]; subst.
    2: inversion impossible.
    align_dimensions.
    assert (same_name : Y = rho X).
    { change ([Y] = [rho X]) in mapped_inputs. now injection mapped_inputs. }
    subst Y.
    assert (var_image : flat_map (image v) [GE X] = [GE (rho X)]).
    { assert (declared : In X xs /\ D X = star).
      { inversion object; subst; try discriminate. now split. }
      destruct declared as [declared star].
      rewrite (variable_value_image D E xs ys rho v X [GE X] source generator_assignment object).
      exact (Logic.proj2 (Logic.proj2 (generator_object_image D xs E ys rho v generator_assignment X declared star))). }
    split; [reflexivity|].
    assert (rows : forall i side,
      Permutation (semantic_piece_row E U (Edge (rho X)) target cut' 0 bound' 0 y' i side)
        (flat_map (image v) (semantic_piece_row D T (Edge X) ambient cut 0 bound 0 edge i side))).
    { intros [|i] side.
      - etransitivity; [apply SemanticValueSubstitution.semantic_top_row_permutation|].
        rewrite top_edge', <- var_image, <- top_edge.
        apply Permutation_flat_map. symmetry. apply SemanticValueSubstitution.semantic_top_row_permutation.
      - rewrite !SemanticValueSubstitution.semantic_row_above_dimension by lia. reflexivity. }
    now split.
  - assert (lower_not_object : sub_ty f B <> star).
    { destruct B; [inversion previous|discriminate|discriminate]. }
    inversion values' as [| |Y l' r' edge' _ _ _ _ _ _|B' a' b' l' r' m u w previous' _ _ _]; subst.
    { exfalso. now apply lower_not_object. }
    align_dimensions.
    destruct (term_presupposition Σ Θ l _ checked typed_l) as [_ formed].
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [typed_a typed_b].
    inversion free_A as [| |? ? ? ? ? free_B free_a free_b]; subst.
    destruct (IH typed_a typed_b free_a free_b free_B m u w previous') as (dimension & left & right).
    subst m. split; [reflexivity|]. split.
    + exact (planar_piece_action_identities D E T U S V ambient target cut cut'
        g bound bound' v n x u left).
    + exact (planar_piece_action_identities D E T U S V ambient target cut cut'
        g bound bound' v n y w right).
Qed.

Theorem semantic_equality_piece_value_substitution A l r n (x y : cells n) :
  src_values A l r n x y ->
  derivable Σ (j_tm Θ l A) -> derivable Σ (j_tm Θ r A) ->
  operation_free l -> operation_free r -> operation_free_ty A ->
  forall n' (x' y' : cells' n'),
  dst_values (sub_ty f A) (sub f l) (sub f r) n' x' y' ->
  exists dimension : n' = n,
    planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x
      (reindex_piece E U V target cut' g bound' n' n dimension x') /\
    planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n y
      (reindex_piece E U V target cut' g bound' n' n dimension y').
Proof.
  intros values typed_l typed_r free_l free_r free_A n' x' y' values'.
  destruct (semantic_equality_piece_rows_substitution A l r n x y values
    typed_l typed_r free_l free_r free_A n' x' y' values') as (dimensions & left & right).
  exists dimensions. split; intros i side; rewrite semantic_piece_row_reindex; auto.
Qed.
End EqualitySubstitution.
