(* Typed full representatives of one term have the same rows. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import ContractedSemanticValues ContractionReflexivityTyping
  PieceFillers PlanarImageFunctor PlanarImageRows PlanarMapValues PlanarSemanticDiagram
  Presupposition ResultTypeFormation RepresentedValueRows SemanticTemplateBoundary TypedEqualityTowers
  TypedPieceCertificate TypedValueUniqueness.
Import ListNotations.

Section Agreement.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Local Abbreviation table := (nat -> bool -> list gcell).
Local Definition rows_equal (a b : table) : Prop := (forall i side, Permutation (a i side) (b i side)).

Context (Σ : list opaque) (names : Permutation (tree_vars T) xs) (checked : definitions_ok Σ).
Local Abbreviation distinct := (seq_NoDup (length Γ) 0).
Local Abbreviation v := (planar_identity_assignment D).

Local Lemma identity_piece_rows C cut g bound n (x : connected_piece_cells D T ambient C cut g bound n) :
  rows_equal (semantic_piece_row D T C ambient cut g bound n x)
    (fun i side => flat_map (image v) (semantic_piece_row D T C ambient cut g bound n x i side)).
Proof. exact (planar_piece_action_identity D T C ambient cut xs names distinct g bound n x). Qed.

Local Lemma typed_identity_image t B :
  derivable Σ (j_tm Γ t B) -> operation_free t -> operation_free_ty B ->
  template_value_image Γ Γ v t t.
Proof.
  intros typed free free_B a b value_a value_b.
  destruct (typed_operation_free_represented_value Γ T ambient Σ t B checked names typed free free_B)
    as (raw & represented).
  assert (a_raw : Permutation a raw).
  { eapply typed_operation_free_value_unique; try eassumption.
    exact (represented_term_kernel_value Γ T ambient _ _ _ represented). }
  assert (b_raw : Permutation b raw).
  { eapply typed_operation_free_value_unique; try eassumption.
    exact (represented_term_kernel_value Γ T ambient _ _ _ represented). }
  transitivity raw; [exact b_raw|].
  transitivity (flat_map (image v) raw); [|apply Permutation_flat_map; now symmetry].
  clear -represented names.
  destruct represented as [X inside object|t ins out f value|t g B l r C cut bound x profile value|
    t g B l r C cut bound n x y same].
  - cbn [flat_map image]. rewrite (Logic.proj1 (planar_identity_on_declarations D xs) X inside object).
    reflexivity.
  - destruct (planar_map_chain_sound D T ambient xs names ins out f) as (G & -> & piece_G).
    cbn [flat_map]. rewrite (Logic.proj1 (identity_image_piece D xs v
      (planar_identity_on_declarations D xs)) _ _ _ (Logic.proj1 piece_G)). reflexivity.
  - change (Permutation (semantic_piece_row D T C ambient cut g bound (levels (cell To g B l r)) x (levels (cell To g B l r)) false)
      (flat_map (image v) (semantic_piece_row D T C ambient cut g bound (levels (cell To g B l r)) x (levels (cell To g B l r)) false))).
    apply identity_piece_rows.
  - reflexivity.
Qed.

Local Lemma identity_annotation B :
  derivable Σ (j_ty Γ B) -> operation_free_ty B -> template_annotation_image Γ Γ v B B.
Proof.
  induction B as [|ins out|k g B IH l r]; intros formed free; try exact I.
  destruct (reflexivity_cell_premises Σ Γ k g B l r formed) as (formed_B & left & right & _).
  inversion free as [| |? ? ? ? ? free_B free_l free_r]; subst.
  repeat split; try exact (IH formed_B free_B); eapply typed_identity_image; eassumption.
Qed.

Local Lemma equality_carrier_rows C cut g bound h B l r t u n
    (x y : connected_piece_cells D T ambient C cut g bound n) :
  equality_piece_values Γ T C ambient cut g bound (cell Eq h B l r) t u n x y ->
  rows_equal (semantic_piece_row D T C ambient cut g bound n x)
    (semantic_piece_row D T C ambient cut g bound n y).
Proof.
  remember (cell Eq h B l r) as A eqn:shape. intros values.
  destruct values as [| | |? ? ? ? ? ? x y prior same left right]; try discriminate.
  - intros i side. reflexivity.
  - intros i side.
    change (Permutation (semantic_piece_row D T C ambient cut g bound _
      (planar_piece_identity D T C ambient cut g bound _ x) i side)
      (semantic_piece_row D T C ambient cut g bound _
      (planar_piece_identity D T C ambient cut g bound _ y) i side)).
    rewrite !planar_piece_identity_row. now apply semantic_rows_respect_piece_equal.
Qed.

Local Definition endpoint_rows t B (rows : table) : Prop :=
  match B with
  | star => exists X, t = var X /\ In X xs /\ D X = star /\ rows_equal (point_rows [GE X]) rows
  | maps inputs output => exists ins out (f : planar_map D T ins out),
      inputs = map var ins /\ output = var out /\
      value_of D xs t (planar_map_chain D T ins out f) /\
      rows_equal (point_rows (planar_map_chain D T ins out f)) rows
  | cell To g A l r =>
      exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
        (x : connected_piece_cells D T ambient C cut g bound (levels (cell To g A l r))),
        certified_piece_value Γ T C ambient cut g bound (cell To g A l r) t x /\
        rows_equal (semantic_piece_row D T C ambient cut g bound _ x) rows
  | cell Eq g A l r =>
      exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
        n (x y : connected_piece_cells D T ambient C cut g bound n),
        equality_piece_values Γ T C ambient cut g bound (cell Eq g A l r) t t n x y /\
        rows_equal (semantic_piece_row D T C ambient cut g bound n x) rows
  end.

Local Lemma represented_endpoint_rows t B raw
    (r : represented_term_value Γ T ambient t B raw) rows :
  represented_value_rows Γ T ambient t B raw r rows -> endpoint_rows t B rows.
Proof.
  intros reads; destruct reads as [X known object rows read
    |t ins out f value rows read
    |t g B l r C cut bound x profile cert rows read
    |t g B l r C cut bound n x y values rows read
    |t g B l r C cut bound n x y values rows read].
  - exists X. now repeat split.
  - exists ins, out, f. now repeat split.
  - exists C, cut, bound, x. exact (conj cert read).
  - exists C, cut, bound, n, x, y. exact (conj values read).
  - exists C, cut, bound, n, x, y. split; [exact values|].
    intros i side. etransitivity; [eapply equality_carrier_rows; exact values|apply read].
Qed.

Local Lemma endpoint_rows_agree t B rows rows' :
  endpoint_rows t B rows -> endpoint_rows t B rows' ->
  derivable Σ (j_tm Γ t B) -> operation_free t -> operation_free_ty B -> rows_equal rows rows'.
Proof.
  destruct B as [|ins out|[|] g B l r]; intros lhs rhs typed free free_B i side.
  - destruct lhs as (X & -> & _ & _ & read), rhs as (Y & same & _ & _ & read').
    injection same as <-. etransitivity; [symmetry; apply read|apply read'].
  - destruct lhs as (inputs & output & f & _ & _ & value & read).
    destruct rhs as (inputs' & output' & f' & _ & _ & value' & read').
    etransitivity; [symmetry; apply read|]. etransitivity; [|apply read'].
    destruct i; [|reflexivity]. cbn [point_rows].
    eapply typed_operation_free_value_unique; eassumption.
  - destruct lhs as (C & cut & bound & x & cert & read).
    destruct rhs as (C' & cut' & bound' & x' & cert' & read').
    pose proof (Logic.proj2 (term_presupposition Σ Γ t _ checked typed)) as formed.
    pose proof (template_piece_boundary_rows Γ Γ v T T C C' ambient ambient cut cut'
      g bound bound' _ _ x x' (identity_annotation _ formed free_B)
      (Logic.proj2 cert) (Logic.proj2 cert')
      (typed_identity_image t _ typed free free_B _ _ (Logic.proj1 cert) (Logic.proj1 cert')) i side)
      as agrees.
    etransitivity; [symmetry; apply read|]. etransitivity; [|apply read'].
    etransitivity; [apply identity_piece_rows|now symmetry].
  - destruct lhs as (C & cut & bound & n & x & y & values & read).
    destruct rhs as (C' & cut' & bound' & n' & x' & y' & values' & read').
    pose proof (Logic.proj2 (term_presupposition Σ Γ t _ checked typed)) as formed.
    destruct (template_equality_rows Γ Γ v T T C C' ambient ambient cut cut'
      g bound bound' _ t t n x y values _ t t n' x' y' values'
      (identity_annotation _ formed free_B) (typed_identity_image t _ typed free free_B)
      (typed_identity_image t _ typed free free_B)) as (_ & agrees & _).
    etransitivity; [symmetry; apply read|]. etransitivity; [|apply read'].
    etransitivity; [apply identity_piece_rows|now symmetry].
Qed.

Theorem typed_represented_value_rows_agree t B raw raw'
    (first : represented_term_value Γ T ambient t B raw)
    (second : represented_term_value Γ T ambient t B raw') rows rows' :
  derivable Σ (j_tm Γ t B) -> operation_free t -> operation_free_ty B ->
  represented_value_rows Γ T ambient t B raw first rows ->
  represented_value_rows Γ T ambient t B raw' second rows' ->
  forall i side, Permutation (rows i side) (rows' i side).
Proof.
  intros typed free free_B read read'.
  apply (endpoint_rows_agree t B rows rows'); try assumption;
    eapply represented_endpoint_rows; eassumption.
Qed.
End Agreement.
