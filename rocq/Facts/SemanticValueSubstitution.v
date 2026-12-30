(* A typed substitution transports the full rows of represented values. *)
From CaTTExp.Facts Require Import CoherenceDimensions.
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces PlanarMaps
  PlanarComplexOrder.
From CaTTExp.FreeStructure Require Export PieceReindex.
From CaTTExp.Facts Require Import CoherenceEvalRank CompleteSubstitution ContractionValueAlignment
  ContractionValueExistence PlanarCellImage MapPreservingImageAssignment PieceFillers PlanarImageFunctor
  PlanarImageRows PlanarMapValues PlanarSemanticAction
  Presupposition ResultTypeFormation TypedAssignedValues TypedPieceCertificate
  TypedPieceFrames TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.
Local Open Scope nat_scope.

Section Rows.
Context (D : look) (T S : tree) (ambient : planar D T) (cut : connected_subtree S T).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation K := (piece_complex D S typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation read := (semantic_piece_row D T S ambient cut g bound).
Local Abbreviation top := (PlanarRowReadout.kernel_top D T S ambient cut g bound).

Local Lemma semantic_top_row_permutation n (x : cells n) side :
  Permutation (read n x n side) (top n x).
Proof.
  destruct side; [|reflexivity].
  unfold semantic_piece_row, PlanarRowReadout.kernel_top, PlanarRowReadout.piece_basis_chain.
  apply Permutation_map.
  apply (Logic.proj1 (positive_chain_equiv (piece_basis_eq_dec D S typed g) _ _)).
  intro test. symmetry. exact (nu_top K n _ (proj2_sig (snd x)) test).
Qed.

Local Lemma semantic_row_above_dimension n (x : cells n) i side :
  n < i -> read n x i side = [].
Proof.
  intros above. unfold semantic_piece_row.
  now rewrite (nu_truncate K n _ (proj2_sig (snd x)) i side above).
Qed.

Local Lemma semantic_filler_row k (x y : cells k) (z : cells (Datatypes.S k)) i side :
  piece_cell_filler D S typed g bound k x y z -> i <= k ->
  Permutation (read (Datatypes.S k) z i side) (read k (if side then y else x) i side).
Proof.
  intros (source_component & target_component & source_face & target_face) below.
  assert (read_face : read k (planar_piece_face D T S ambient cut g bound (Datatypes.S k) k side z) i side =
    read (Datatypes.S k) z i side).
  { rewrite planar_piece_face_row.
    destruct (Nat.compare_spec i k) as [->|less|greater]; [reflexivity|reflexivity|lia]. }
  rewrite <- read_face. apply semantic_rows_respect_piece_equal.
  destruct side; now split.
Qed.

Lemma semantic_piece_row_reindex n m same (x : cells n) i side :
  read m (reindex_piece D T S ambient cut g bound n m same x) i side = read n x i side.
Proof. destruct same. reflexivity. Qed.
End Rows.

Section TypedSubstitution.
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

Lemma typed_value_image_permutation t A a b :
  derivable Σ (j_tm Θ t A) -> operation_free t ->
  value_of D xs t a -> value_of E ys (sub f t) b ->
  Permutation b (flat_map (image v) a).
Proof.
  intros typed free left right.
  destruct (typed_operation_free_assigned_value Σ Θ t A checked source typed free)
    as (u & located & _).
  destruct (assigned_value_image_substitution_closed D E xs ys rho v f t u
    source generator_assignment arguments located) as (w & copied & images).
  assert (typed_image : derivable Σ (j_tm Γ (sub f t) (sub_ty f A)))
    by exact (substitute_complete_term Σ checked Θ Γ s t A substitution typed).
  assert (free_image : operation_free (sub f t)).
  { apply ContractionValueExistence.operation_free_term_substitution; [|exact free].
    exact (ContractionValueAlignment.operation_free_declared_arguments s free_s). }
  transitivity w.
  - exact (typed_operation_free_value_unique Σ Γ (sub f t) (sub_ty f A) E ys b w
      checked typed_image free_image right (assigned_value_is_value _ _ _ _ copied)).
  - transitivity (flat_map (image v) u); [symmetry; exact images|].
    apply Permutation_flat_map.
    exact (typed_operation_free_value_unique Σ Θ t A D xs u a checked typed free
      (assigned_value_is_value _ _ _ _ located) left).
Qed.

Theorem semantic_object_value_substitution X :
  In X xs -> D X = star -> assigned_value_of E ys (sub f (var X)) [GE (rho X)].
Proof.
  intros declared object.
  change (assigned_value_of E ys (f X) [GE (rho X)]).
  rewrite <- (Logic.proj2 (Logic.proj2
    (generator_object_image D xs E ys rho v generator_assignment X declared object))).
  now apply arguments.
Qed.

Theorem semantic_map_value_substitution T U ins out
    (x : planar_map D T ins out) (y : planar_map E U (map rho ins) (rho out)) t :
  derivable Σ (j_tm Θ t (maps (map var ins) (var out))) -> operation_free t ->
  value_of D xs t (planar_map_chain D T ins out x) ->
  value_of E ys (sub f t) (planar_map_chain E U (map rho ins) (rho out) y) ->
  planar_map_action D E T U rho v ins out x y.
Proof.
  intros typed free src dst. unfold planar_map_action.
  pose proof (typed_value_image_permutation _ _ _ _ typed free src dst) as perm.
  unfold planar_map_chain in perm |- *. symmetry. now apply Permutation_length_1_inv in perm.
Qed.

Theorem semantic_map_value_substitution_total T U
    (ambient : planar D T) (target : planar E U)
    (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys)
    ins out (x : planar_map D T ins out) t :
  derivable Σ (j_tm Θ t (maps (map var ins) (var out))) -> operation_free t ->
  value_of D xs t (planar_map_chain D T ins out x) ->
  exists y : planar_map E U (map rho ins) (rho out),
    planar_map_action D E T U rho v ins out x y /\
    value_of E ys (sub f t) (planar_map_chain E U (map rho ins) (rho out) y).
Proof.
  intros typed free src.
  destruct (certified_map_action_functional D E T U ambient target xs ys names names' (seq_NoDup _ _)
    rho v assignment ins out x) as (y & acted & _).
  assert (target_pasting : pasting E ys) by (exists U; now split).
  assert (typed_image : derivable Σ (j_tm Γ (sub f t) (sub_ty f (maps (map var ins) (var out)))))
    by exact (substitute_complete_term Σ checked Θ Γ s t _ substitution typed).
  assert (free_image : operation_free (sub f t)).
  { apply ContractionValueExistence.operation_free_term_substitution; [|exact free].
    exact (ContractionValueAlignment.operation_free_declared_arguments s free_s). }
  destruct (typed_operation_free_assigned_value Σ Γ _ _ checked target_pasting typed_image free_image)
    as (z & value & _).
  pose proof (typed_value_image_permutation _ _ _ _ typed free src
    (assigned_value_is_value _ _ _ _ value)) as same.
  change (planar_map_chain E U (map rho ins) (rho out) y =
    flat_map (image v) (planar_map_chain D T ins out x)) in acted.
  rewrite <- acted in same. unfold planar_map_chain in same.
  symmetry in same. apply Permutation_length_1_inv in same.
  exists y. split; [exact acted|]. unfold planar_map_chain.
  rewrite <- same. now apply assigned_value_is_value.
Qed.

Section Pieces.
Context (T U S V : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U).
Context (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V)).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation cells' := (connected_piece_cells E U target V cut' g bound').
Local Abbreviation read := (semantic_piece_row D T S ambient cut g bound).
Local Abbreviation read' := (semantic_piece_row E U V target cut' g bound').
Local Abbreviation cert := (certified_piece_value Θ T S ambient cut g bound).
Local Abbreviation cert' := (certified_piece_value Γ U V target cut' g bound').

Theorem semantic_piece_rows_substitution A t (x : cells (levels A)) (y : cells' (levels (sub_ty f A))) :
  derivable Σ (j_tm Θ t A) -> operation_free t -> operation_free_ty A ->
  cert A t x -> cert' (sub_ty f A) (sub f t) y ->
  forall i side, Permutation (read' _ y i side) (flat_map (image v) (read _ x i side)).
Proof.
  revert t x y.
  induction A as [|ins out|k h B IH a b]; intros t x y typed free free_A [source_top lower] [target_top lower'] i side.
  - contradiction.
  - destruct i as [|i].
    + etransitivity; [apply semantic_top_row_permutation|].
      etransitivity; [exact (typed_value_image_permutation _ _ _ _ typed free source_top target_top)|].
      apply Permutation_flat_map. symmetry. apply semantic_top_row_permutation.
    + rewrite !semantic_row_above_dimension by (cbn [levels sub_ty tr_ty]; lia). reflexivity.
  - destruct k; [|contradiction].
    cbn [piece_lower_boundary] in lower, lower'.
    destruct lower as (gap & x0 & x1 & a_src & b_src & xlow0 & xlow1 & xfill).
    destruct lower' as (_ & y0 & y1 & a_dst & b_dst & ylow0 & ylow1 & yfill).
    pose proof (CoherenceDimensions.sub_levels f B) as dimensions.
    destruct (Nat.lt_trichotomy i (Datatypes.S (levels B))) as [below|[->|above]].
    + destruct (term_presupposition Σ Θ t _ checked typed) as [_ formed].
      destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [typed_a typed_b].
      inversion free_A as [| |? ? ? ? ? free_B free_a free_b]; subst.
      assert (source_below : i <= levels B) by lia.
      assert (target_below : i <= levels (sub_ty f B)) by now rewrite dimensions.
      etransitivity; [eapply semantic_filler_row; [exact yfill|exact target_below]|].
      etransitivity; [|apply Permutation_flat_map; symmetry; eapply semantic_filler_row; [exact xfill|exact source_below]].
      destruct side.
      * exact (IH b x1 y1 typed_b free_b free_B (conj b_src xlow1) (conj b_dst ylow1) i true).
      * exact (IH a x0 y0 typed_a free_a free_B (conj a_src xlow0) (conj a_dst ylow0) i false).
    + replace (Datatypes.S (levels B)) with (levels (sub_ty f (cell To h B a b))) at 1
        by (cbn [sub_ty tr_ty levels]; now rewrite dimensions).
      etransitivity; [apply semantic_top_row_permutation|].
      etransitivity; [exact (typed_value_image_permutation _ _ _ _ typed free source_top target_top)|].
      apply Permutation_flat_map. symmetry. apply semantic_top_row_permutation.
    + rewrite !semantic_row_above_dimension by (cbn [sub_ty tr_ty levels]; lia). reflexivity.
Qed.

Theorem semantic_piece_value_substitution A t (x : cells (levels A)) (y : cells' (levels (sub_ty f A))) :
  derivable Σ (j_tm Θ t A) -> operation_free t -> operation_free_ty A ->
  cert A t x -> cert' (sub_ty f A) (sub f t) y ->
  planar_piece_action D E T U S V ambient target cut cut' g bound bound' v (levels A) x
    (reindex_piece E U V target cut' g bound' _ _ (CoherenceDimensions.sub_levels f A) y).
Proof.
  intros typed free free_ty src dst i side.
  rewrite semantic_piece_row_reindex.
  exact (semantic_piece_rows_substitution A t x y typed free free_ty src dst i side).
Qed.
End Pieces.
End TypedSubstitution.
