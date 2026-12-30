(* Annotation comparison for a compact source and a target that need not
   be related to it by a typed syntactic substitution. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Logic.Eqdep_dec Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu NuStrictMaps PlanarPieces.
From CaTTExp.Facts Require Import PieceFillers PlanarImageFunctor PlanarImageRows
  SemanticValueSubstitution TypedEqualityTowers TypedPieceFrames.
Import ListNotations.
Local Open Scope nat_scope.

Section Annotation.
Context (Θ Γ : list ty) (v : nat -> list gcell).
Local Abbreviation D := (tyat Θ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Θ)).
Local Abbreviation ys := (seq 0 (length Γ)).

Definition template_value_image (t u : tm) :=
  forall x y, value_of D xs t x -> value_of E ys u y ->
    Permutation y (flat_map (image v) x).

Fixpoint template_annotation_image (A A' : ty) : Prop :=
  match A, A' with
  | star, star => True
  | maps _ _, maps _ _ => True
  | cell k g B a b, cell k' g' B' a' b' =>
      k = k' /\ g = g' /\ template_annotation_image B B' /\
      template_value_image a a' /\ template_value_image b b'
  | _, _ => False
  end.

Lemma template_annotation_image_levels A A' :
  template_annotation_image A A' -> levels A' = levels A.
Proof. revert A'. induction A; intros []; cbn; try tauto. intros (_ & _ & lower & _). now rewrite (IHA _ lower). Qed.

Context (T U S V : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U)
  (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V)).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation cells' := (connected_piece_cells E U target V cut' g bound').
Local Abbreviation read := (semantic_piece_row D T S ambient cut g bound).
Local Abbreviation read' := (semantic_piece_row E U V target cut' g bound').
Local Abbreviation top := (PlanarRowReadout.kernel_top D T S ambient cut g bound).
Local Abbreviation top' := (PlanarRowReadout.kernel_top E U V target cut' g bound').
Local Abbreviation lower := (piece_lower_boundary Θ T S ambient cut g bound).
Local Abbreviation lower' := (piece_lower_boundary Γ U V target cut' g bound').

Theorem template_piece_boundary_rows A A' (x : cells (levels A)) (y : cells' (levels A')) :
  template_annotation_image A A' ->
  lower A x -> lower' A' y ->
  Permutation (top' _ y) (flat_map (image v) (top _ x)) ->
  forall i side, Permutation (read' _ y i side) (flat_map (image v) (read _ x i side)).
Proof.
  revert A' x y.
  induction A as [|inputs output|kind gap B IH l r]; intros A' x y shape faces faces' row i side.
  - contradiction.
  - destruct A'; try contradiction.
    destruct i as [|i].
    + etransitivity; [apply SemanticValueSubstitution.semantic_top_row_permutation|].
      etransitivity; [exact row|].
      apply Permutation_flat_map. symmetry. apply SemanticValueSubstitution.semantic_top_row_permutation.
    + rewrite !SemanticValueSubstitution.semantic_row_above_dimension by (cbn [levels]; lia). reflexivity.
  - destruct A' as [| |kind' gap' B' l' r']; try contradiction.
    destruct shape as (<- & <- & shape & left & right).
    destruct kind; [|contradiction].
    cbn [piece_lower_boundary] in faces, faces'.
    destruct faces as (gap_eq & x0 & x1 & xl & xr & l0 & l1 & filler).
    destruct faces' as (_ & y0 & y1 & yl & yr & l0' & l1' & filler').
    pose proof (template_annotation_image_levels _ _ shape) as levels_match.
    destruct (Nat.lt_trichotomy i (Datatypes.S (levels B))) as [before|[->|after]].
    + assert (before_B : i <= levels B) by lia.
      assert (before_B' : i <= levels B') by now rewrite levels_match.
      etransitivity; [eapply SemanticValueSubstitution.semantic_filler_row; [exact filler'|exact before_B']|].
      etransitivity; [|apply Permutation_flat_map; symmetry;
        eapply SemanticValueSubstitution.semantic_filler_row; [exact filler|exact before_B]].
      destruct side.
      * exact (IH B' x1 y1 shape l1 l1' (right _ _ xr yr) i true).
      * exact (IH B' x0 y0 shape l0 l0' (left _ _ xl yl) i false).
    + replace (Datatypes.S (levels B)) with (Datatypes.S (levels B')) at 1 by now rewrite levels_match.
      etransitivity; [apply SemanticValueSubstitution.semantic_top_row_permutation|].
      etransitivity; [exact row|].
      apply Permutation_flat_map. symmetry. apply SemanticValueSubstitution.semantic_top_row_permutation.
    + rewrite !SemanticValueSubstitution.semantic_row_above_dimension by (cbn [levels]; lia). reflexivity.
Qed.

Local Abbreviation src_values := (equality_piece_values Θ T S ambient cut g bound).
Local Abbreviation dst_values := (equality_piece_values Γ U V target cut' g bound').

Local Ltac align_dimensions :=
  repeat match goal with
  | same : existT _ _ _ = existT _ _ _ |- _ =>
      apply (inj_pair2_eq_dec nat Nat.eq_dec) in same; subst
  end.

Theorem template_equality_rows A l r n (x y : cells n) :
  src_values A l r n x y ->
  forall A' l' r' n' (x' y' : cells' n'),
    dst_values A' l' r' n' x' y' ->
    template_annotation_image A A' ->
    template_value_image l l' -> template_value_image r r' ->
    n' = n /\
    (forall i side, Permutation (read' n' x' i side) (flat_map (image v) (read n x i side))) /\
    (forall i side, Permutation (read' n' y' i side) (flat_map (image v) (read n y i side))).
Proof.
  intros values.
  induction values as [l r x y vl vr|B a b l r x y base lower_l lower_r vl vr|
    X l r edge S_edge zero object top_edge vl vr|
    B a b l r n x y previous IH equal vl vr];
    intros A' l' r' n' x' y' values' image_type image_l image_r.
  - destruct A' as [|ins out|]; try contradiction.
    inversion values' as [t u p q val_p val_q| | |]; subst. align_dimensions.
    split; [reflexivity|]. split.
    + eapply (template_piece_boundary_rows (maps (map var (tree_inputs S)) (var (root S)))
        (maps (map var (tree_inputs V)) (var (root V))) x x');
        [exact I|exact I|exact I|now apply image_l].
    + eapply (template_piece_boundary_rows (maps (map var (tree_inputs S)) (var (root S)))
        (maps (map var (tree_inputs V)) (var (root V))) y y');
        [exact I|exact I|exact I|now apply image_r].
  - destruct A' as [| |k g' B' a' b']; try contradiction.
    cbn in image_type. destruct image_type as (<- & <- & image_B & image_a & image_b).
    inversion values' as [|? ? ? ? ? ? ? ? lp lq vp vq| |]; subst. align_dimensions.
    pose proof (template_annotation_image_levels _ _ image_B) as same_degree.
    split; [now rewrite same_degree|]. split.
    + eapply (template_piece_boundary_rows (cell To g B a b) (cell To g B' a' b') x x');
        [now repeat split|exact lower_l|exact lp|now apply image_l].
    + eapply (template_piece_boundary_rows (cell To g B a b) (cell To g B' a' b') y y');
        [now repeat split|exact lower_r|exact lq|now apply image_r].
  - destruct A' as [| |k g' B' a' b']; try contradiction.
    cbn in image_type. destruct image_type as (<- & <- & image_B & image_a & image_b).
    destruct B'; try contradiction. subst S g.
    inversion values' as [| |Y ? ? edge' V_edge _ target_object top_edge' _ _|
      ? ? ? ? ? ? ? ? impossible _ _ _]; subst.
    2: inversion impossible.
    align_dimensions.
    pose proof (image_a _ _ object target_object) as edge_image.
    split; [reflexivity|].
    assert (rows : forall i side,
      Permutation (semantic_piece_row E U (Edge Y) target cut' 0 bound' 0 y' i side)
        (flat_map (image v) (semantic_piece_row D T (Edge X) ambient cut 0 bound 0 edge i side))).
    { intros [|i] side.
      - etransitivity; [apply SemanticValueSubstitution.semantic_top_row_permutation|].
        rewrite top_edge'. etransitivity; [exact edge_image|].
        rewrite <- top_edge. apply Permutation_flat_map. symmetry.
        apply SemanticValueSubstitution.semantic_top_row_permutation.
      - rewrite !SemanticValueSubstitution.semantic_row_above_dimension by lia. reflexivity. }
    now split.
  - destruct A' as [| |k g' B' a' b']; try contradiction.
    cbn in image_type. destruct image_type as (<- & <- & image_B & image_a & image_b).
    assert (not_star : B' <> star).
    { intro same. subst B'. destruct B; try contradiction. inversion previous. }
    inversion values' as [| |Y ? ? edge' _ _ _ _ _ _|? ? ? ? ? m u w previous' _ _ _]; subst.
    { exfalso. apply not_star. reflexivity. }
    align_dimensions.
    destruct (IH B' a' b' m u w previous' image_B image_a image_b) as (dimension & left & right).
    subst m. split; [reflexivity|]. split.
    + exact (planar_piece_action_identities D E T U S V ambient target cut cut'
        g bound bound' v n x u left).
    + exact (planar_piece_action_identities D E T U S V ambient target cut cut'
        g bound bound' v n y w right).
Qed.

Context (target_names : Permutation (tree_vars U) ys).

Theorem template_transported_piece_agreement A A' (x : cells (levels A))
    (y : cells' (levels A)) (y' : cells' (levels A'))
    (image_type : template_annotation_image A A') :
  lower A x -> lower' A' y' ->
  planar_piece_action D E T U S V ambient target cut cut' g bound bound' v (levels A) x y ->
  Permutation (top' _ y') (top' _ y) ->
  component_equal y
    (reindex_piece E U V target cut' g bound' _ _ (template_annotation_image_levels A A' image_type) y').
Proof.
  intros source_faces target_faces acted same_top.
  apply (semantic_piece_rows_determine_cell E U V target cut' ys target_names (seq_NoDup _ _)).
  intros i side. rewrite semantic_piece_row_reindex.
  etransitivity; [exact (acted i side)|symmetry].
  apply (template_piece_boundary_rows A A' x y' image_type source_faces target_faces).
  etransitivity; [exact same_top|exact (acted (levels A) false)].
Qed.

Theorem template_transported_identity_agreement B B' l r l' r' n (x x_right : cells n)
    (y : cells' n) n' (a b : cells' n') :
  src_values B l r n x x_right ->
  component_equal x x_right ->
  dst_values B' l' r' n' a b ->
  template_annotation_image B B' -> template_value_image l l' -> template_value_image r r' ->
  planar_piece_action D E T U S V ambient target cut cut' g bound bound' v (Datatypes.S n)
    (planar_piece_identity D T S ambient cut g bound n x)
    (planar_piece_identity E U V target cut' g bound' n y) ->
  exists same : n' = n,
    component_equal a b /\
    component_equal (planar_piece_identity E U V target cut' g bound' n y)
      (reindex_piece E U V target cut' g bound' _ _ (f_equal Datatypes.S same)
        (planar_piece_identity E U V target cut' g bound' n' a)).
Proof.
  intros values same_source values' image_type left right acted.
  destruct (template_equality_rows B l r n x x_right values B' l' r' n' a b
    values' image_type left right) as (same & a_rows & b_rows).
  exists same. split.
  - apply (semantic_piece_rows_determine_cell E U V target cut' ys target_names (seq_NoDup _ _)).
    intros i side. etransitivity; [exact (a_rows i side)|].
    etransitivity; [|symmetry; exact (b_rows i side)].
    apply Permutation_flat_map.
    now apply semantic_rows_respect_piece_equal.
  - apply (semantic_piece_rows_determine_cell E U V target cut' ys target_names (seq_NoDup _ _)).
    intros i side. rewrite semantic_piece_row_reindex, planar_piece_identity_row.
    etransitivity; [exact (acted i side)|].
    rewrite planar_piece_identity_row. symmetry. apply a_rows.
Qed.
End Annotation.
