(* The context through the ordinary annotation of the sliced filler (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityTelescopeFormation FibrationUnaryWhiskering FullStarCoreBoundaries
  FullStarCoreFillerAnnotation FullStarCoreFillerBaseTyping FullStarCoreFillerComparison FullStarCoreFillerGenerators
  FullStarCoreProduct FullStarCoreProductTyping ProductProjectionTyping Presupposition ResultTypeFormation.
Import ListNotations.

Local Strategy 1 [pre_lift_cell post_lift_cell].

Theorem full_star_core_filler_context_formed Σ Γ C X p v s G d od :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT X C)) ->
  let H := gen (full_star_core_arrows C X p (Fam v s G)) in
  let Q := gen (full_star_core_fillers C X p v s G) in
  let M := H 0 in let a := H 2 in let b := H 4 in let qH := H 1 in
  let aC := thenm M X C a p in let bC := thenm M X C b p in
  let g := full_star_core_arrow s M C aC bC qH (H 3) (H 5) in
  derivable Σ (j_tm Γ M star) -> derivable Σ (j_tm Γ (Q 0) star) ->
  derivable Σ (j_tm Γ d (arrv Cocart s M X a b)) ->
  derivable Σ (j_tm Γ od (eqT (arrv Cocart s M C aC bC)
    (post_lift_cell Cocart s M X C a b d p) (core_unary_based s M C aC bC g qH (H 3)))) ->
  let W := Q 0 in let h := Q 2 in let r := Q 4 in
  let ha := thenm W M X h a in let hb := thenm W M X h b in
  let u := pre_lift_cell Cocart s W M X h a b d in
  let E := eqT (arrv Cocart s W X ha hb) u r in
  let posted := followed E C p in
  let comparison := full_star_core_filler_comparison s W M X C h a b p (Q 1) qH (H 3) (H 5) (Q 3) d od r (Q 5) in
  let anchor := full_star_core_anchor W M C X h a p (Q 1) qH (H 3) (Q 3) in
  let O := eqT (ty_of (hom_of posted)) (term posted)
    (based (hom_of posted) (wk 1 comparison) (wk 1 (Q 1)) (wk 1 anchor)) in
  derivable Σ (j_ty Γ E) /\ derivable Σ (j_ctx (O :: E :: Γ)).
Proof.
  intros checked Ct Xt pt H Q M a b qH aC bC g Ht Wt dt odt W h r ha hb u E posted comparison anchor O.
  destruct (full_star_core_arrows_base_generators Σ Γ C X p v s G Ht)
    as (qHt & atype & btype & oat & obt).
  destruct (full_star_core_filler_generators_typed Σ Γ C X p v s G Wt)
    as (qt & ht & oht & rt).
  pose proof (full_star_core_filler_core_kappa_typed Σ Γ C X p v s G Wt) as kt.
  pose proof (pre_lift_cell_typed Σ Γ Cocart s W M X h a b d checked Wt Ht Xt ht atype btype dt) as ut.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Xt ht atype) as hat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Xt ht btype) as hbt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as base_type.
  pose proof (full_star_core_filler_comparison_typed Σ Γ s W M X C h a b p
    (Q 1) qH (H 3) (H 5) (Q 3) d od r (Q 5)
    checked Wt Ht Xt Ct ht atype btype pt qt qHt oat obt oht dt odt rt kt) as wt.
  pose proof (full_star_core_anchor_typed Σ Γ W M C X h a p (Q 1) qH (H 3) (Q 3)
    Wt Ht Ct Xt ht atype pt qt qHt oat oht) as ot.
  split.
  - exact (equality_type_formation_at_last_gap _ _ _ _ _ base_type ut rt).
  - exact (core_filler_annotation_context_formed Σ Γ s W X C p ha hb u r comparison (Q 1) anchor
      checked Wt Xt Ct pt hat hbt ut rt wt qt ot).
Qed.
