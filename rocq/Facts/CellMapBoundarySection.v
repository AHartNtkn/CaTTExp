(* The map boundaries of a unary cell model in its generic lift frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsolutePositiveSectionComparison ConeSubstitution
  LiftRenaming AbsoluteParallelTyping AbsolutePositiveDiagonalComparison ContractionReflexivityTyping
  DiagonalIdentitySquare MorphismTelescopeFormation OrdinaryMorphismFormation OrdinaryOpenMorphism
  PasteSubstitution PlanarPostcompositionTyping Presupposition RecordedSignatureSyntax RenamingSound
  ResultTypeFormation RuleWidths SourceSubstitution TypedRenaming VerticalDegeneracyFrame.
Import ListNotations.
Local Abbreviation v := var.

Definition cell_map_slot (first : bool) := if first then 6 else 5.

Definition cell_map_boundary_motive C U x first :=
  eqm (wk 8 U) (wk 8 C)
    (thenm (wk 8 U) (v 7) (wk 8 C) (v 3) (v (cell_map_slot first))) (wk 8 x).

Definition cell_open_map_boundary g C U a b z (first : bool) :=
  let P := cell_sg g 1 C in let s := [z;b;a;U] in
  let x := if first then a else b in
  ordinary_open_morphism_section P s (cell_map_boundary_motive C U x first) (unit_l U C x).

Definition cell_lift_map_boundary g C U a b z (first : bool) :=
  let P := cell_sg g 1 C in let s := [z;b;a;U] in
  let x := if first then a else b in
  con (ordinary_motive (eMor P s)) (cell_map_boundary_motive C U x first) (unit_l U C x)
    (lifts P s (sg_mor P)++gens P).

Lemma cell_map_boundary_motive_instance C U x first s :
  length s = 8 ->
  (cell_map_boundary_motive C U x first)[^s] =
  eqm U C (thenm U (at_ s 7) C (at_ s 3) (at_ s (cell_map_slot first))) x.
Proof.
  intro width. unfold cell_map_boundary_motive.
  rewrite subst_eqm, subst_thenm, <- width.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma cell_map_boundary_frame_typed Sigma Gamma g C U a b z (first : bool) :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma C star) -> derivable Sigma (j_tm Gamma U star) ->
  let x := if first then a else b in
  derivable Sigma (j_tm Gamma x (maps [U] C)) ->
  let P := cell_sg g 1 C in let s := [z;b;a;U] in let F := morphism_frame P s in
  derivable Sigma (j_ctx (F++Gamma)) ->
  derivable Sigma (j_ty (F++Gamma) (cell_map_boundary_motive C U x first)).
Proof.
  intros checked Ct Ut x xt P s F frame.
  set (D := F++Gamma).
  assert (width : length F = 8) by reflexivity.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame Ct) as Ct'.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame Ut) as Ut'.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame xt) as xt'.
  rewrite width in Ct',Ut',xt'. fold D in Ct',Ut',xt'.
  assert (Vt : derivable Sigma (j_tm D (v 7) star))
    by exact (variable_derivable Sigma D 7 star frame eq_refl).
  assert (ht : derivable Sigma (j_tm D (v 3) (maps [wk 8 U] (v 7)))).
  { assert (lookup : nth_error D 3 = Some (maps [wk 4 U] (v 3))).
    { unfold D. rewrite nth_error_app1 by lia.
      exact (AbsolutePositiveSectionComparison.cell_tail_frame_lookup g 1 C s eq_refl). }
    pose proof (variable_derivable Sigma D 3 (maps [wk 4 U] (v 3)) frame lookup) as bound.
    change (derivable Sigma (j_tm D (v 3) (maps [wk 4 (wk 4 U)] (v 7)))) in bound.
    now rewrite wk_add in bound. }
  assert (target : derivable Sigma (j_tm D (v (cell_map_slot first)) (maps [v 7] (wk 8 C)))).
  { destruct first.
    - pose proof (variable_derivable Sigma D 6 (absolute_parallel_first_ty g 0 C) frame eq_refl) as bound.
      change (derivable Sigma (j_tm D (v 6) (wk_ty 7 (absolute_parallel_first_ty g 0 C)))) in bound.
      rewrite absolute_parallel_first_level in bound.
      change (derivable Sigma (j_tm D (v 6) (maps [v 7] (wk 7 (wk 1 C))))) in bound.
      now rewrite wk_add in bound.
    - pose proof (variable_derivable Sigma D 5 (absolute_parallel_second_ty g 0 C) frame eq_refl) as bound.
      change (derivable Sigma (j_tm D (v 5) (wk_ty 6 (absolute_parallel_second_ty g 0 C)))) in bound.
      rewrite absolute_parallel_second_level,wk_ty_plus,absolute_parallel_first_level in bound.
      change (derivable Sigma (j_tm D (v 5) (maps [v 7] (wk 7 (wk 1 C))))) in bound.
      now rewrite wk_add in bound. }
  assert (image : derivable Sigma (j_tm D
    (thenm (wk 8 U) (v 7) (wk 8 C) (v 3) (v (cell_map_slot first))) (maps [wk 8 U] (wk 8 C)))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  unfold cell_map_boundary_motive,eqm. apply EqualityTelescopeFormation.equality_type_formation_at_last_gap;
    try assumption.
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked image)).
Qed.

Theorem cell_map_boundary_section_typed Sigma Gamma g C U a b z (first : bool) :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) -> derivable Sigma (j_tm Gamma U star) ->
  let x := if first then a else b in
  derivable Sigma (j_tm Gamma x (maps [U] C)) ->
  let P := cell_sg g 1 C in let s := [z;b;a;U] in let F := morphism_frame P s in
  derivable Sigma (j_args Gamma s (sg_ctx (entries P))) ->
  let M := cell_map_boundary_motive C U x first in
  let o := cell_open_map_boundary g C U a b z first in
  let e := unit_l U C x in let point := morphism_point P s in
  let m := con (ordinary_motive (eMor P s)) M e point in
  derivable Sigma (j_tm (F++Gamma) o M) /\
  derivable Sigma (j_tm Gamma (conb (ordinary_motive (eMor P s)) M e)
    (eqq U C (thenm U U C (id_ob U) x) x m e)) /\
  derivable Sigma (j_tm Gamma (cell_lift_map_boundary g C U a b z first)
    (eqm U C (thenm U (gen P 0) C (lft P s 0) (gen P (if first then 1 else 2))) x)).
Proof.
  intros checked gap Ct Ut x xt P s F model M o e point m.
  destruct (AbsolutePositiveSectionComparison.absolute_cell_frame Sigma Gamma g 1 C s
    checked gap Ct model) as (contract & frame & pointt & instt).
  cbv zeta in contract,frame,pointt,instt. fold P F point in contract,frame,pointt.
  pose proof (cell_map_boundary_frame_typed Sigma Gamma g C U a b z first
    checked Ct Ut xt frame) as Mt. cbv zeta in Mt. fold F x M in Mt.
  assert (maps : of_maps M) by exact I.
  assert (base : base_type M = ([wk 8 U],wk 8 C)) by reflexivity.
  assert (Mnat : displayed_natural P M no_families)
    by now apply (VerticalDegeneracyFrame.fixed_source_degeneracy_natural g 0 C U).
  assert (point_M : M[^point] = eqm U C (thenm U U C (id_ob U) x) x).
  { unfold M. rewrite cell_map_boundary_motive_instance by reflexivity.
    assert (apex : at_ point 3 = id_ob U).
    { unfold point,morphism_point. change (dir_of P) with Last.
      pose proof (AbsolutePositiveSectionComparison.absolute_cell_identity_carrier g 1 C s eq_refl) as id.
      fold P in id. change (last s (var 0)) with U in id.
      rewrite AbsolutePositiveDiagonalComparison.at_prefix_component by (rewrite one_mor_length; change (3 < 4); lia).
      now rewrite AbsolutePositiveDelta.nth_parallel_last. }
    rewrite apex. destruct first; reflexivity. }
  assert (seed : derivable Sigma (j_tm Gamma e (M[^point]))).
  { rewrite point_M. now apply DiagonalIdentitySquare.unit_l_typed. }
  destruct (ordinary_morphism_contraction_rules Sigma Gamma P s M e contract Mt Mnat seed) as [beta evalu].
  assert (source_ctx : derivable Sigma (j_ctx (sg_ctx (entries P)++Gamma)))
    by exact (morphism_frame_context Sigma Gamma P s frame).
  assert (fragment : operation_entries (entries P))
    by apply AbsolutePositiveSectionComparison.absolute_cell_operation_entries.
  split.
  - unfold o,cell_open_map_boundary. fold P s M e x.
    apply (ordinary_open_morphism_section_typed Sigma Gamma Last (entries P) s M e); try assumption.
    change (Sg Last (entries P)) with P. fold F. change (length F) with 8.
    now apply (VerticalDegeneracyFrame.open_source_degeneracy_natural g 0 C U).
  - split.
    + fold point m in beta. now rewrite point_M in beta.
    + set (h := lifts P s (sg_mor P)).
      assert (hw : length h = 4) by (unfold h; rewrite LiftRenaming.lifts_length; reflexivity).
      assert (gw : length (gens P) = 4) by (unfold gens; rewrite length_map,length_rev,length_seq; reflexivity).
      fold P h in instt. specialize (evalu (h++gens P) instt).
      unfold M in evalu. rewrite cell_map_boundary_motive_instance in evalu by now rewrite length_app,hw,gw.
      assert (hlookup : at_ (h++gens P) 3 = lft P s 0).
      { rewrite AbsolutePositiveDiagonalComparison.at_prefix_component by lia.
        rewrite AbsolutePositiveDelta.nth_parallel_last by lia.
        unfold h. apply AbsolutePositiveDiagonalComparison.diagonal_lifts_apex. cbn. lia. }
      assert (tlookup : forall i, i < 4 -> at_ (h++gens P) (4+i) = gen P (3-i)).
      { intros i bound. rewrite <- hw at 1.
        rewrite AbsolutePositiveDiagonalComparison.at_shifted_suffix,AbsoluteParallelTyping.nth_gens by exact bound.
        reflexivity. }
      pose proof (tlookup 3 ltac:(lia)) as at7. cbn [Nat.add Nat.sub] in at7.
      rewrite hlookup,at7 in evalu.
      unfold cell_lift_map_boundary. fold P s h x.
      destruct first.
      * pose proof (tlookup 2 ltac:(lia)) as at6. cbn [Nat.add Nat.sub] in at6.
        unfold cell_map_slot in evalu. now rewrite at6 in evalu.
      * pose proof (tlookup 1 ltac:(lia)) as at5. cbn [Nat.add Nat.sub] in at5.
        unfold cell_map_slot in evalu. now rewrite at5 in evalu.
Qed.
