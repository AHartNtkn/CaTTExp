(* Geometric side conditions on the full rows of recursive endpoint values. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Checker Require Import CoherenceChoices.
From CaTTExp.FreeStructure Require Import PlanarPieces.
From CaTTExp.Facts Require Import RepresentedValueRowFacts.
From CaTTExp.Facts Require Import CoherenceDecision CoherenceDomain ContractedSemanticValues
  ContractionReflexivityTyping NestedGeometricSCDefinitions NestedSemanticValues
  PieceFillers PlanarImageFunctor PlanarImageRows PlanarSemanticDiagram
  RepresentedValueRowAgreement RepresentedValueRows SelectedTemplateEndpointRows
  SemanticCoherenceDecision.
Import ListNotations.

Section Reflection.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Local Abbreviation nested_endpoint := (nested_endpoint Γ T ambient).
Local Abbreviation nested_piece_boundary := (nested_piece_boundary Γ T ambient).
Local Abbreviation nested_geometric_SC := (nested_geometric_SC Γ T ambient).

Context (Σ : list opaque) (names : Permutation (tree_vars T) xs) (checked : definitions_ok Σ).
Local Abbreviation distinct := (seq_NoDup (length Γ) 0).

Local Lemma nested_endpoint_representation t A rows :
  derivable Σ (j_tm Γ t A) -> operation_free t -> nested_endpoint t rows ->
  exists raw (represented : represented_term_value Γ T ambient t A raw),
    represented_value_rows Γ T ambient t A raw represented rows.
Proof.
  intros typed free (z & C & result & evaluated & same).
  destruct (typed_nested_semantic_full_readout Σ Γ T ambient t A z C result checked typed free evaluated) as (raw & represented & _ & reads & _).
  exists raw, represented. exact (represented_value_rows_trans Γ T ambient t A raw represented result rows reads same).
Qed.

Local Lemma nested_endpoint_of_representation t A raw
    (represented : represented_term_value Γ T ambient t A raw) rows :
  derivable Σ (j_tm Γ t A) -> operation_free t -> operation_free_ty A ->
  represented_value_rows Γ T ambient t A raw represented rows -> nested_endpoint t rows.
Proof.
  intros typed free free_A reads.
  destruct (typed_term_has_nested_semantic_value Σ Γ T ambient t A checked names typed free) as (z & C & result & evaluated).
  destruct (typed_nested_semantic_full_readout Σ Γ T ambient t A z C result checked typed free evaluated) as (raw' & represented' & _ & reads' & _).
  exists z, C, result. split; [exact evaluated|].
  exact (typed_represented_value_rows_agree Γ T ambient Σ names checked t A raw' raw
    represented' represented result rows typed free free_A reads' reads).
Qed.

Local Lemma represented_boundary_is_nested g B l r P :
  derivable Σ (j_tm Γ l B) -> derivable Σ (j_tm Γ r B) ->
  operation_free l -> operation_free r -> operation_free_ty B ->
  semantic_piece_boundary Γ T ambient g B l r P -> nested_piece_boundary g B l r P.
Proof.
  intros typed_l typed_r free_l free_r free_B
    (C & cut & bound & x & y & profile & raw_l & raw_r & lower_l & lower_r & compare).
  destruct (represented_piece_endpoint Γ T ambient names C cut g bound B l x profile raw_l lower_l)
    as (a & left & rows_l).
  destruct (represented_piece_endpoint Γ T ambient names C cut g bound B r y profile raw_r lower_r)
    as (b & right & rows_r).
  exists C, cut, bound, x, y. split; [exact profile|]. split; [|split; [|exact compare]];
    eapply nested_endpoint_of_representation; eassumption.
Qed.

Local Lemma nested_piece_endpoint_raw C cut g bound t B
    (x : connected_piece_cells D T ambient C cut g bound (levels B)) :
  (match B with maps _ _ | cell To _ _ _ _ => True | _ => False end) ->
  derivable Σ (j_tm Γ t B) -> operation_free t ->
  nested_endpoint t (semantic_piece_row D T C ambient cut g bound _ x) ->
  exists raw, value_of D xs t raw /\
    Permutation (PlanarRowReadout.kernel_top D T C ambient cut g bound _ x) raw.
Proof.
  intros allowed typed free evaluated.
  destruct (nested_endpoint_representation t B _ typed free evaluated) as (raw & rep & reads).
  exists raw. split; [exact (represented_term_kernel_value Γ T ambient _ _ _ rep)|].
  change (Permutation (semantic_piece_row D T C ambient cut g bound (levels B) x (levels B) false) raw).
  set (rows := semantic_piece_row D T C ambient cut g bound _ x) in reads |- *.
  clearbody rows. clear x typed free evaluated.
  destruct reads as [|? ? ? f ? rows same|? ? ? ? ? W connected bound' y ? ? rows same| |]; try contradiction.
  - symmetry. apply (same 0 false).
  - symmetry. apply (same _ false).
Qed.

Local Lemma nested_object_value t X :
  derivable Σ (j_tm Γ t star) -> operation_free t -> nested_endpoint t (point_rows [GE X]) -> value_of D xs t [GE X].
Proof.
  intros typed free evaluated.
  destruct (nested_endpoint_representation t star _ typed free evaluated) as (raw & rep & reads).
  inversion reads as [Y declared object ? same| | | |]; subst.
  specialize (same 0 false). change (Permutation [GE Y] [GE X]) in same.
  apply Permutation_length_1_inv in same. injection same as ->. exact (represented_term_kernel_value Γ T ambient _ _ _ rep).
Qed.

Local Lemma nested_identity_value t h B l r rows :
  derivable Σ (j_tm Γ t (cell Eq h B l r)) -> operation_free t -> nested_endpoint t rows -> value_of D xs t [].
Proof.
  intros typed free evaluated.
  destruct (nested_endpoint_representation t _ _ typed free evaluated) as (raw & rep & _).
  inversion rep; subst. eapply represented_term_kernel_value; eassumption.
Qed.

Local Lemma nested_boundary_equality g h B l r :
  (match B with maps _ _ | cell To _ _ _ _ => True | _ => False end) ->
  derivable Σ (j_tm Γ l B) -> derivable Σ (j_tm Γ r B) ->
  operation_free l -> operation_free r ->
  nested_piece_boundary g B l r
    (fun C typed bound x y => piece_cell_equal D C typed g bound (levels B) x y) ->
  SC D xs (cell Eq h B l r).
Proof.
  intros allowed typed_l typed_r free_l free_r (C & cut & bound & x & y & profile & left & right & equal).
  destruct (nested_piece_endpoint_raw C cut g bound l B x allowed typed_l free_l left) as (a & va & pa).
  destruct (nested_piece_endpoint_raw C cut g bound r B y allowed typed_r free_r right) as (b & vb & pb).
  exists []. eapply one_eq; try eassumption.
  transitivity (PlanarRowReadout.kernel_top D T C ambient cut g bound _ x); [now symmetry|].
  etransitivity; [|exact pb]. apply semantic_rows_respect_piece_equal, equal.
Qed.

Local Lemma nested_boundary_filler g B l r :
  (match B with maps _ _ | cell To _ _ _ _ => True | _ => False end) ->
  derivable Σ (j_tm Γ l B) -> derivable Σ (j_tm Γ r B) ->
  operation_free l -> operation_free r ->
  nested_piece_boundary g B l r
    (fun C typed bound x y => unique_piece_filler Γ C typed g bound (levels B) x y) ->
  SC D xs (cell To g B l r).
Proof.
  intros allowed typed_l typed_r free_l free_r (C & cut & bound & x & y & shape & left & right & w & filler & unique).
  destruct (nested_piece_endpoint_raw C cut g bound l B x allowed typed_l free_l left) as (a & va & pa).
  destruct (nested_piece_endpoint_raw C cut g bound r B y allowed typed_r free_r right) as (b & vb & pb).
  destruct x as [c x], y as [d y]. assert (same : c = d) by (destruct filler as [component_l [component_r _]];
    cbn [fst] in component_l, component_r; congruence).
  subst d.
  pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound (levels B) (c,x)) as cx.
  pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound (levels B) (c,y)) as cy.
  pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound (Datatypes.S (levels B)) w)
    as cw.
  rewrite (Logic.proj1 filler) in cw.
  destruct (Logic.proj1 (connected_piece_unique_filler_iff D T C ambient cut xs names distinct g bound
      c (levels B) x y _ _ cx cy (PlanarRowReadout.kernel_top D T C ambient cut g bound _ w))
    ltac:(exists w; now split; [|split])) as [_ exact_on_top].
  exists (PlanarRowReadout.kernel_top D T C ambient cut g bound _ w).
  eapply one_cell; try eassumption.
  eapply exactly_one_cell_permute_endpoints; eassumption.
Qed.

Local Lemma semantic_SC_is_nested A :
  derivable Σ (j_ty Γ A) -> operation_free_ty A ->
  semantic_SC Γ T ambient A -> nested_geometric_SC A.
Proof.
  destruct A as [|ins out|k g B l r]; intros typed free accepted; try exact accepted.
  destruct (reflexivity_cell_premises Σ Γ k g B l r typed) as (_ & typed_l & typed_r & _).
  inversion free as [| |? ? ? ? ? free_B free_l free_r]; subst.
  destruct k; [eapply represented_boundary_is_nested; eassumption|].
  destruct B as [|ins out|[|] h B a b]; cbn [semantic_SC nested_geometric_SC] in accepted |- *.
  - destruct accepted as (X & -> & -> & declared & object).
    exists X. split; eapply nested_endpoint_of_representation; try eassumption.
    all: exact (represented_object_rows Γ T ambient X declared object (point_rows [GE X]) ltac:(reflexivity)).
  - eapply represented_boundary_is_nested; eassumption.
  - eapply represented_boundary_is_nested; eassumption.
  - destruct accepted as (C & cut & bound & n & x & y & values & eq).
    destruct (represented_equal_endpoints Γ T ambient names C cut g bound _ _ _ _ _ _ values)
      as ((a' & left & read_l) & (b' & right & read_r)).
    exists C, cut, bound, n, x, y. split; [|split; [|exact eq]];
      eapply nested_endpoint_of_representation; eassumption.
Qed.

Local Lemma nested_geometric_SC_is_kernel A :
  derivable Σ (j_ty Γ A) -> operation_free_ty A -> nested_geometric_SC A -> SC D xs A.
Proof.
  destruct A as [|ins out|k g B l r]; intros typed free accepted.
  - contradiction.
  - apply (Logic.proj2 (kernel_SC_iff_semantic_SC Γ T ambient Σ checked names _ typed free)). exact accepted.
  - destruct (reflexivity_cell_premises Σ Γ k g B l r typed) as (_ & typed_l & typed_r & directed & gap).
    inversion free as [| |? ? ? ? ? free_B free_l free_r]; subst.
    destruct k, B as [|ins out|[|] h B a b]; cbn [nested_geometric_SC] in accepted.
    + destruct gap as [impossible _]. discriminate.
    + eapply nested_boundary_filler; [exact I|exact typed_l|exact typed_r|exact free_l|exact free_r|exact accepted].
    + eapply nested_boundary_filler; [exact I|exact typed_l|exact typed_r|exact free_l|exact free_r|exact accepted].
    + destruct (directed eq_refl) as [impossible _]. discriminate.
    + destruct accepted as (X & left & right).
      exists []. eapply one_eq with (a := [GE X]) (b := [GE X]);
        try reflexivity; eapply nested_object_value; eassumption.
    + eapply nested_boundary_equality; [exact I|exact typed_l|exact typed_r|exact free_l|exact free_r|exact accepted].
    + eapply nested_boundary_equality; [exact I|exact typed_l|exact typed_r|exact free_l|exact free_r|exact accepted].
    + destruct accepted as (C & cut & bound & n & x & y & left & right & equal).
      exists []. eapply one_eq with (a := []) (b := []);
        try reflexivity; eapply nested_identity_value; eassumption.
Qed.

Theorem nested_geometric_sc_b_spec A :
  derivable Σ (j_ty Γ A) -> operation_free_ty A ->
  (raw_sc_b D xs A = true <-> nested_geometric_SC A).
Proof.
  intros formed free.
  assert (pasted : pasting D xs) by now exists T.
  rewrite raw_sc_b_spec by assumption || exact distinct.
  split; [|now apply nested_geometric_SC_is_kernel].
  intro accepted.
  apply semantic_SC_is_nested; [exact formed|exact free|].
  now apply (Logic.proj1 (kernel_SC_iff_semantic_SC Γ T ambient Σ checked names A formed free)).
Qed.
End Reflection.
