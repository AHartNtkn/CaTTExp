(* Read the represented endpoints of a selected template with their actual rows. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import ContractedSemanticValues PieceFillers PlanarImageRows PlanarMapSubstitution
  PlanarMapValues PlanarSemanticDiagram PlanarStructureMaps SemanticTemplateTransport PlanarUniformAction RepresentedValueRows TypedEqualityTowers TypedPieceFrames.
Import ListNotations.

Section Endpoints.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (names : Permutation (tree_vars T) xs).
Context (S : tree) (cut : connected_subtree S T) (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation top := (PieceFillers.kernel_top D T S ambient cut g bound).
Local Abbreviation read := (semantic_piece_row D T S ambient cut g bound).

Theorem represented_piece_endpoint B t (x : cells (levels B)) :
  base_of (view B) = Some (map var (tree_inputs S), var (root S)) ->
  value_of D xs t (top _ x) -> piece_lower_boundary Γ T S ambient cut g bound B x ->
  exists z (represented : represented_term_value Γ T ambient t B z),
    represented_value_rows Γ T ambient t B z represented (read _ x).
Proof.
  destruct B as [|args out|kind h B l r].
  - discriminate.
  - cbn [view base_of]. intros profile value _.
    injection profile as -> ->.
    destruct (map_represents_piece_point_total D T S ambient cut g bound xs names (seq_NoDup _ _) x)
      as (f & reads & _).
    unfold map_represents_piece_point in reads.
    assert (map_value : value_of D xs t (planar_map_chain D T (tree_inputs S) (root S) f)).
    { rewrite reads. exact value. }
    exists _, (represented_map Γ T ambient t _ _ f map_value).
    apply represented_map_rows. intros [|i] side.
    + simpl point_rows. rewrite reads. symmetry. apply piece_point_row_permutation.
    + simpl point_rows. now rewrite piece_point_positive_row_empty.
  - destruct kind; [|intros _ _ impossible; contradiction].
    intros profile value lower.
    assert (same : h = g) by exact (Logic.proj1 lower).
    subst h. exists _, (represented_directed Γ T ambient t g B l r S cut bound x profile (conj value lower)).
    apply represented_directed_rows. intros. reflexivity.
Qed.

Theorem represented_equal_endpoints B l r n (x y : cells n) :
  equality_piece_values Γ T S ambient cut g bound B l r n x y ->
  (exists z (represented : represented_term_value Γ T ambient l B z),
    represented_value_rows Γ T ambient l B z represented (read n x)) /\
  (exists z (represented : represented_term_value Γ T ambient r B z),
    represented_value_rows Γ T ambient r B z represented (read n y)).
Proof.
  intros equality. destruct equality as
    [l r x y left right|B a b l r x y profile lower_l lower_r left right
    |X l r edge shape gap X_value edge_top left right
    |B a b l r n x y values same left right].
  - split.
    + exact (represented_piece_endpoint (maps (map var (tree_inputs S)) (var (root S))) l x eq_refl left I).
    + exact (represented_piece_endpoint (maps (map var (tree_inputs S)) (var (root S))) r y eq_refl right I).
  - split.
    + exact (represented_piece_endpoint (cell To g B a b) l x profile left lower_l).
    + exact (represented_piece_endpoint (cell To g B a b) r y profile right lower_r).
  - assert (left_identity : equality_piece_values Γ T S ambient cut g bound
      (cell Eq g star (var X) (var X)) l l 0 edge edge)
      by (eapply equality_object_identities; eassumption).
    assert (right_identity : equality_piece_values Γ T S ambient cut g bound
      (cell Eq g star (var X) (var X)) r r 0 edge edge)
      by (eapply equality_object_identities; eassumption).
    split.
    + exists [], (represented_equality Γ T ambient l g star (var X) (var X) S cut bound _ _ _ left_identity).
      apply represented_equality_rows. intros. reflexivity.
    + exists [], (represented_equality Γ T ambient r g star (var X) (var X) S cut bound _ _ _ right_identity).
      apply represented_equality_rows. intros. reflexivity.
  - pose proof (equality_cell_identities Γ T S ambient cut g bound B a b l l n x y values same left left) as left_identity.
    pose proof (equality_cell_identities Γ T S ambient cut g bound B a b r r n x y values same right right) as right_identity.
    split.
    + exists [], (represented_equality Γ T ambient l g B a b S cut bound _ _ _ left_identity).
      apply represented_equality_rows. intros. reflexivity.
    + exists [], (represented_equality Γ T ambient r g B a b S cut bound _ _ _ right_identity).
      apply represented_equality_right_rows. intros. reflexivity.
Qed.
End Endpoints.

Section Selected.
Context (Γ : list ty) (E : look) (T U : tree) (ambient : planar (tyat Γ) T) (target : planar E U).
Context (ys : list nat) (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys) (rho : nat -> nat).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Local Abbreviation target_distinct := (Permutation_NoDup (Permutation_sym names') distinct').
Context (F : planar_structure_map D E T U ambient target target_distinct rho).
Local Abbreviation transport := (semantic_template_transport Γ E T U ambient target ys names' distinct' rho F).
Local Abbreviation read := (semantic_piece_row D T).
Local Abbreviation rows := (nat -> bool -> list gcell).

Inductive selected_transport_endpoints :
    forall A z w, transport A z w -> tm -> tm -> ty -> rows -> rows -> Prop :=
| selected_object_endpoints g X cut cut' declared object acted :
    selected_transport_endpoints _ _ _
      (transport_template_object_identity Γ E T U ambient target ys names' distinct' rho F g X cut cut'
        declared object acted) (var X) (var X) star (point_rows [GE X]) (point_rows [GE X])
| selected_filler_endpoints B l r g S V cut cut' bound bound' left right x y chosen profile acted :
    selected_transport_endpoints _ _ _
      (transport_template_filler Γ E T U ambient target ys names' distinct' rho F B l r g S V cut cut' bound bound'
        left right x y chosen profile acted) l r B
      (read S ambient cut g bound _ left) (read S ambient cut g bound _ right)
| selected_identity_endpoints h B l r g S V cut cut' bound bound' n x right y values equal profile acted :
    selected_transport_endpoints _ _ _
      (transport_template_piece_identity Γ E T U ambient target ys names' distinct' rho F h B l r g S V cut cut'
        bound bound' n x right y values equal profile acted) l r B
      (read S ambient cut g bound n x) (read S ambient cut g bound n right).

Theorem selected_transport_endpoints_exist A z w (selected : transport A z w) k h B l r :
  A = cell k h B l r ->
  exists left right, selected_transport_endpoints A z w selected l r B left right.
Proof.
  destruct selected; intro shape; try discriminate; inversion shape; subst.
  - do 2 eexists. apply selected_filler_endpoints.
  - do 2 eexists. apply selected_object_endpoints.
  - do 2 eexists. apply selected_identity_endpoints.
Qed.

Theorem selected_transport_endpoints_represented A z w (selected : transport A z w) l r B left right :
  Permutation (tree_vars T) xs ->
  selected_transport_endpoints A z w selected l r B left right ->
  (exists a (represented : represented_term_value Γ T ambient l B a),
    represented_value_rows Γ T ambient l B a represented left) /\
  (exists b (represented : represented_term_value Γ T ambient r B b),
    represented_value_rows Γ T ambient r B b represented right).
Proof.
  intros names selected_rows.
  destruct selected_rows as [g X cut cut' declared object acted|
    B l r g S V cut cut' bound bound' left right x y chosen profile acted|
    h B l r g S V cut cut' bound bound' n x right y values equal profile acted].
  - split; (exists [GE X], (represented_object Γ T ambient X declared object);
      apply represented_object_rows; reflexivity).
  - destruct chosen as (base & read_l & read_r & lower_l & lower_r & _).
    split.
    + exact (represented_piece_endpoint Γ T ambient names S cut g bound B l left base read_l lower_l).
    + exact (represented_piece_endpoint Γ T ambient names S cut g bound B r right base read_r lower_r).
  - exact (represented_equal_endpoints Γ T ambient names S cut g bound B l r n x right values).
Qed.
End Selected.
