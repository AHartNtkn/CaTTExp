(* The geometric side condition and its reflection by the kernel checker. *)
From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Checker Require Import CoherenceChoices.
From CaTTExp.FreeStructure Require Import ChainFillers DirectedComplex Nu PlanarComplexOrder PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import ChainCorrespondence CoherenceDecision ContractionReflexivityTyping OperationFreeTyping PieceFillers
  PlanarMapValues ResultTypeFormation TypedEqualityTowers TypedMapPieceFillers
  TypedPieceEquality TypedPieceFrames.
Import ListNotations.

Section SemanticCoherence.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).

Definition semantic_piece_boundary g B l r
    (P : forall C (typed : planar D C) (bound : g <= length (tree_inputs C)),
      piece_cells D C typed g bound (levels B) ->
      piece_cells D C typed g bound (levels B) -> Prop) : Prop :=
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells D T ambient C cut g bound (levels B)),
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
    value_of D xs l (PieceFillers.kernel_top D T C ambient cut g bound _ x) /\
    value_of D xs r (PieceFillers.kernel_top D T C ambient cut g bound _ y) /\
    piece_lower_boundary Γ T C ambient cut g bound B x /\
    piece_lower_boundary Γ T C ambient cut g bound B y /\
    P C typed bound x y.

Definition unique_piece_filler C (typed : planar D C) g bound k
    (x y : piece_cells D C typed g bound k) : Prop :=
  exists w : piece_cells D C typed g bound (S k),
    piece_cell_filler D C typed g bound k x y w /\
    forall w', piece_cell_filler D C typed g bound k x y w' ->
      piece_cell_equal D C typed g bound (S k) w w'.

(* Compare the interpreted identity cells, with their lower boundary
   and component supplied by the equality tower. *)
Definition semantic_equality_tower g B l r : Prop :=
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    n (x y : connected_piece_cells D T ambient C cut g bound n),
    equality_piece_values Γ T C ambient cut g bound B l r n x y /\
    piece_cell_equal D C (Logic.proj1 (connected_subtree_properties D T C cut) ambient)
      g bound n x y.

Definition semantic_SC (A : ty) : Prop :=
  match A with
  | star => False
  | maps inputs target =>
      exists ins out, inputs = map var ins /\ target = var out /\ PlanarMaps.unique_planar_map D T ins out
  | cell To g B l r =>
      semantic_piece_boundary g B l r
        (fun C typed bound x y => unique_piece_filler C typed g bound (levels B) x y)
  | cell Eq g B l r =>
      match B with
      | star => exists x, l = var x /\ r = var x /\ In x xs /\ D x = star
      | cell Eq _ _ _ _ => semantic_equality_tower g B l r
      | maps _ _ =>
          semantic_piece_boundary g B l r
            (fun C typed bound x y => piece_cell_equal D C typed g bound (levels B) x y)
      | cell To h _ _ _ =>
          semantic_piece_boundary h B l r
            (fun C typed bound x y => piece_cell_equal D C typed h bound (levels B) x y)
      end
  end.

Context (Σ : list opaque) (checked : definitions_ok Σ).
Context (names : Permutation (tree_vars T) xs).
Local Lemma semantic_pasting : pasting D xs.
Proof. now exists T. Qed.
Local Lemma semantic_distinct : NoDup xs.
Proof. apply seq_NoDup. Qed.

Local Lemma semantic_object_equality g l r :
  derivable Σ (j_tm Γ l star) -> derivable Σ (j_tm Γ r star) ->
  operation_free l -> operation_free r ->
  (SC D xs (cell Eq g star l r) <->
    exists x, l = var x /\ r = var x /\ In x xs /\ D x = star).
Proof.
  intros typed_l typed_r free_l free_r.
  destruct (typed_object_SC_iff_equal_names Σ Γ g l r typed_l typed_r free_l free_r)
    as (x & y & -> & -> & left & right & comparison).
  rewrite comparison. split.
  - intros <-. destruct (typed_variable_lookup Σ Γ x star typed_l) as (bound & object).
    exists x. repeat split; [apply in_seq; lia|exact object].
  - intros (z & left_name & right_name & _). now congruence.
Qed.

Local Lemma semantic_directed_boundary g B l r :
  derivable Σ (j_tm Γ l B) -> derivable Σ (j_tm Γ r B) ->
  operation_free l -> operation_free r ->
  semantic_piece_boundary g B l r
    (fun C typed bound x y => unique_piece_filler C typed g bound (levels B) x y) ->
  SC D xs (cell To g B l r).
Proof.
  intros typed_l typed_r free_l free_r (C & cut & bound & x & y & shape & left & right & _ & _ & unique).
  pose proof unique as (w & [same_l [same_r filler]] & _).
  assert (component : fst x = fst y) by congruence.
  pose proof (nu_filler_parallel _ _ (snd x) (snd y) (snd w) filler) as parallel.
  exact (Logic.proj2 (typed_SC_iff_unique_piece_filler Σ Γ T C ambient cut names g bound B l r x y
    checked typed_l typed_r free_l free_r shape left right component parallel) unique).
Qed.

Local Lemma semantic_equal_boundary g h B l r :
  semantic_piece_boundary g B l r
    (fun C typed bound x y => piece_cell_equal D C typed g bound (levels B) x y) ->
  SC D xs (cell Eq h B l r).
Proof.
  intros (C & cut & bound & [c x] & [d y] & shape & left & right & _ & _ & component & rows).
  cbn [fst] in component. subst d.
  pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names semantic_distinct g bound _ (c, x)) as source.
  pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names semantic_distinct g bound _ (c, y)) as target.
  exists []. eapply one_eq; [exact left|exact right|].
  apply (Logic.proj1 (related_chain_permutation_iff _
    (PieceFillers.basis_unique _ _ _ ambient cut g c) (PieceFillers.generator_unique _ _ _ ambient cut g c) _ _ _ _ source target)).
  apply (Logic.proj1 (positive_chain_equiv (piece_basis_eq_dec _ _ _ _) _ _)).
  exact (rows (levels B) false).
Qed.

(* For representatives with the certified top chains, in the same
   component and with equal lower rows, the kernel comparison reduces
   to equality of the piece cells. *)
Theorem typed_equality_SC_on_represented_piece C (cut : connected_subtree C T)
    g (bound : g <= length (tree_inputs C)) h B l r
    (x y : connected_piece_cells D T ambient C cut g bound (levels B)) :
  let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
  derivable Σ (j_tm Γ l B) -> derivable Σ (j_tm Γ r B) ->
  operation_free l -> operation_free r ->
  value_of D xs l (PieceFillers.kernel_top D T C ambient cut g bound _ x) ->
  value_of D xs r (PieceFillers.kernel_top D T C ambient cut g bound _ y) ->
  fst x = fst y ->
  parallel_below (piece_complex D C typed g) (levels B)
    (proj1_sig (snd x)) (proj1_sig (snd y)) ->
  (SC D xs (cell Eq h B l r) <-> piece_cell_equal D C typed g bound (levels B) x y).
Proof.
  intros typed typed_l typed_r free_l free_r left right component parallel.
  rewrite (TypedPieceEquality.typed_equality_sc_iff Σ Γ l r B h _ _
    checked typed_l typed_r free_l free_r left right).
  destruct x as [c x], y as [d y]. cbn [fst] in component. subst d.
  pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names semantic_distinct g bound _ (c, x)) as source.
  pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names semantic_distinct g bound _ (c, y)) as target.
  rewrite <- (related_chain_permutation_iff _
    (PieceFillers.basis_unique _ _ _ ambient cut g c)
    (PieceFillers.generator_unique _ _ _ ambient cut g c) _ _ _ _ source target).
  unfold piece_cell_equal, typed. cbn [fst snd] in parallel |- *.
  rewrite (TypedPieceEquality.nu_equal_on_common_lower_rows _ _ x y parallel),
    positive_chain_equiv; [tauto|apply piece_basis_eq_dec].
Qed.

Theorem kernel_SC_iff_semantic_SC A :
  derivable Σ (j_ty Γ A) -> operation_free_ty A ->
  (SC D xs A <-> semantic_SC A).
Proof.
  destruct A as [|inputs output|k g B l r]; intros formed free.
  - split; [intros (z & impossible); inversion impossible|contradiction].
  - destruct (operation_free_map_variables Σ Γ inputs output formed free) as (ins & out & -> & -> & _).
    rewrite (planar_map_sc_iff D T ambient xs names semantic_distinct).
    cbn [semantic_SC]. split.
    + intro unique. now exists ins, out.
    + intros (ins' & out' & source & target & unique).
      apply PlanarMapSubstitution.map_var_names_injective in source. now injection target as <-; subst ins'.
  - destruct (reflexivity_cell_premises Σ Γ k g B l r formed)
      as (formed_B & typed_l & typed_r & directed_B & gap).
    inversion free as [| |? ? ? ? ? free_B free_l free_r]; subst.
    destruct k, B as [|inputs output|kind h B a b].
    + destruct gap as [impossible _]. discriminate.
    + destruct (operation_free_map_variables Σ Γ inputs output formed_B free_B)
        as (ins & out & -> & -> & _).
      rewrite length_map in gap. cbn [semantic_SC]. split.
      * intro accepted.
        destruct (typed_map_SC_iff_connected_unique_filler Σ Γ T ambient names g ins out l r
          gap checked typed_l typed_r free_l free_r)
          as (C & cut & bound & x & y & <- & <- & left & right & comparison).
        exists C, cut, bound, x, y. split; [reflexivity|].
        split; [exact left|]. split; [exact right|].
        split; [exact I|]. split; [exact I|]. now apply comparison.
      * now apply semantic_directed_boundary.
    + specialize (directed_B eq_refl). destruct directed_B as [-> _]. subst h.
      cbn [semantic_SC]. split.
      * intro accepted.
        destruct (typed_positive_parallel_endpoints_certified_piece Σ Γ T ambient names
          g B a b l r checked typed_l typed_r free_l free_r free_B)
          as (C & cut & bound & x & y & shape & left & right & lower_l & lower_r & component & rows).
        exists C, cut, bound, x, y. split; [exact shape|].
        split; [exact left|]. split; [exact right|].
        split; [exact lower_l|]. split; [exact lower_r|].
        exact (Logic.proj1 (typed_SC_iff_unique_piece_filler Σ Γ T C ambient cut names
          g bound (cell To g B a b) l r x y checked typed_l typed_r free_l free_r shape left right component rows) accepted).
      * now apply semantic_directed_boundary.
    + now apply semantic_object_equality.
    + destruct (operation_free_map_variables Σ Γ inputs output formed_B free_B)
        as (ins & out & -> & -> & _).
      rewrite length_map in gap. cbn [semantic_SC]. split.
      * intro accepted.
        destruct (typed_map_equality_SC_iff_piece_point_equality Σ Γ T ambient names
          g ins out g l r gap checked typed_l typed_r free_l free_r)
          as (C & cut & bound & x & y & <- & <- & left & right & comparison).
        exists C, cut, bound, x, y. split; [reflexivity|].
        split; [exact left|]. split; [exact right|].
        split; [exact I|]. split; [exact I|]. now apply comparison.
      * now apply semantic_equal_boundary.
    + destruct kind.
      * subst h. cbn [semantic_SC]. split.
        -- intro accepted.
           destruct (typed_positive_parallel_endpoints_certified_piece Σ Γ T ambient names
             g B a b l r checked typed_l typed_r free_l free_r free_B)
             as (C & cut & bound & x & y & shape & left & right & lower_l & lower_r & component & rows).
           exists C, cut, bound, x, y. split; [exact shape|].
           split; [exact left|]. split; [exact right|].
           split; [exact lower_l|]. split; [exact lower_r|].
           exact (Logic.proj1 (typed_equality_SC_on_represented_piece C cut g bound g (cell To g B a b) l r x y
             typed_l typed_r free_l free_r left right component rows) accepted).
        -- now apply semantic_equal_boundary.
      * cbn [semantic_SC]. split.
        -- intro accepted.
           destruct (typed_equality_tower_piece_values Σ Γ T ambient names checked
             (cell Eq h B a b) ltac:(discriminate) g l r formed free)
             as (C & cut & bound & n & x & y & values & comparison).
           exists C, cut, bound, n, x, y. split; [exact values|].
           now apply comparison.
        -- intros (C & cut & bound & n & x & y & values & _).
           inversion values; subst; exists []; eapply one_eq; try eassumption; reflexivity.
Qed.

Theorem semantic_sc_b_spec A :
  derivable Σ (j_ty Γ A) -> operation_free_ty A ->
  (raw_sc_b D xs A = true <-> semantic_SC A).
Proof.
  intros formed free. rewrite raw_sc_b_spec by assumption || apply semantic_distinct || apply semantic_pasting.
  now apply kernel_SC_iff_semantic_SC.
Qed.
End SemanticCoherence.


Theorem semantic_SC_presentation_independent Σ Γ T U
    (ambient_T : planar (tyat Γ) T) (ambient_U : planar (tyat Γ) U) A :
  definitions_ok Σ ->
  Permutation (tree_vars T) (seq 0 (length Γ)) ->
  Permutation (tree_vars U) (seq 0 (length Γ)) ->
  derivable Σ (j_ty Γ A) -> operation_free_ty A ->
  (semantic_SC Γ T ambient_T A <-> semantic_SC Γ U ambient_U A).
Proof.
  intros checked names_T names_U formed free.
  rewrite <- (kernel_SC_iff_semantic_SC Γ T ambient_T Σ checked names_T A formed free).
  exact (kernel_SC_iff_semantic_SC Γ U ambient_U Σ checked names_U A formed free).
Qed.
