(* The natural total projection of a right lift agrees with its canonical span. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConePartsSubstitution JudgmentPresentations ContractionReflexivityTyping EqualityTelescopeFormation
  FullStarCommaCoordinateUnit LaxCommaCellComponent PullbackMorphismFormation MorphismTelescopeFormation MorphismContractionComputation OrdinaryMorphismFormation PasteSubstitution
  CompleteSubstitution SubstitutionJudgment TermFormation
  PlacesAmbientSyntax Presupposition ProductProjectionTyping RenamingSound ResultTypeFormation RuleWidths
  SelfPullDataSubstitution SourceSubstitution.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightCanonicalCoordinate ChiRightConeTopChange
  ChiRightFirstArrowReadout ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiRightCoordinate ChiRightRestrictionTotalCoordinate ChiRightTotalCanonicalFrame
  ChiSourceChange LastMapNaturality LastMorphismFrameComputation LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Opaque thenm glue postc pre.
Section Projection.
Context (variance : sign) (side : side) (E X p T u a ell W h z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u a ell).
Local Abbreviation args := [r;k;m;z;h;W].
Local Abbreviation frame := (morphism_frame R args).
Local Abbreviation w := (wk 12).
Local Abbreviation map_motive := (LastMapNaturalitySyntax.natural_map_type R args E (v 3)).
Local Abbreviation center := (unit_l W E z).
Local Abbreviation natural := (right_total_beta variance side E X p T u a ell W h z m k r).
Local Abbreviation canonical := (right_first_arrow_total_beta variance side E X p T u a ell W h z m k r).
Local Abbreviation canonical_frame := (total_canonical_in_frame E T W h z).
Local Definition action := morphism_contraction_in_frame R args map_motive center.
Local Definition motive :=
  eqq (w W) (w E) (thenm (w W) (v 11) (w E) (v 5) (v 9)) (w z) action canonical_frame.
Local Definition point :=
  PullbackConeComparison.square_chain W E (thenm W W E (id_ob W) z) z
    (natural_last_map_identity R args E (v 3)) center
    (FullStarCommaCoordinateUnit.identity_coordinate T E W h z)
    (natural_last_map_identity_computation R args E (v 3))
    (FullStarCommaCoordinateUnit.identity_coordinate_comparison T E W h z).
Local Definition lifted := lifts R args 6 ++ gens R.
Definition right_canonical_total_coordinate := con (ordinary_motive (eMor R args)) motive point lifted.
Definition right_canonical_total_coordinate_type :=
  eqq W E (thenm W (gen R 0) E (lft R args 0) (gen R 2)) z natural canonical.

Local Lemma motive_instance b5 b4 b3 b2 b1 b0 a5 a4 a3 a2 a1 a0 :
  let witness := [b5;b4;b3;b2;b1;b0;a5;a4;a3;a2;a1;a0] in
  let part := FullStarCommaCoordinateUnit.map_part T E W h z 2 in
  let inputs := [b1;b0;a1;a0] in
  motive[^witness] = eqq W E (thenm W a0 E b0 a2) z
    (con (ordinary_motive (eMor R args)) map_motive center witness)
    (span (mH W E) (carried_ part inputs) (thenm W a0 E b0 a2) z b2 (drop_ part inputs)).
Proof.
  cbv zeta.
  unfold motive, total_canonical_in_frame, action.
  rewrite subst_eqq, !subst_thenm, SelfPullDataSubstitution.subst_span, subst_mH, subst_thenm.
  rewrite instantiate_morphism_contraction_in_frame.
  2: { destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u a ell) as (size & mors).
       now rewrite size, mors. }
  rewrite (carried_substitution _ _ _ (FullStarCommaCoordinateUnit.coordinate_part_substitution _ _ _ _ _ _ 2 ltac:(lia))).
  rewrite (drop_substitution _ _ _ (FullStarCommaCoordinateUnit.coordinate_part_substitution _ _ _ _ _ _ 2 ltac:(lia))).
  cbn [sub_args map]. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma motive_on_lifts : motive[^lifted] = right_canonical_total_coordinate_type.
Proof.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u a ell) as (size & _).
  assert (generated : gens R = [gen R 5;gen R 4;gen R 3;gen R 2;gen R 1;gen R 0]).
  { unfold gens. now rewrite size. }
  unfold lifted, lifts. cbn [seq rev map app]. rewrite generated.
  rewrite motive_instance.
  unfold right_canonical_total_coordinate_type, right_total_beta, natural_last_map. cbv zeta.
  rewrite generated.
  unfold right_first_arrow_total_beta, LaxCommaTransport.part.
  destruct variance, side; reflexivity.
Qed.

Local Lemma motive_on_point :
  motive[^morphism_point R args] =
  eqq W E (thenm W W E (id_ob W) z) z
    (natural_last_map_identity R args E (v 3))
    (FullStarCommaCoordinateUnit.identity_coordinate T E W h z).
Proof.
  unfold morphism_point.
  match goal with |- _ = ?rhs => change (motive[^ one_mor Last (entries R) args ++ args] = rhs) end.
  set (Q := Lsg variance side T E u).
  set (supplied := [m;z;h;W]).
  assert (one_prefix : exists b5 b4,
    one_mor Last (entries R) args = b5 :: b4 :: one_mor Last (entries Q) supplied).
  { unfold Q, supplied. rewrite right_cone_shape.
    cbn [ChiConeStructures.extend_right_cone entries one_mor fold_left seq mor_size skipn entry_size].
    do 2 eexists. reflexivity. }
  assert (cone_ones : exists b3,
    one_mor Last (entries Q) supplied = [b3;
      carried_one (FullStarCommaCoordinateUnit.map_part T E W h z 2);
      carried_one (FullStarCommaCoordinateUnit.map_part T E W h z 1);id_ob W]).
  { unfold Q, supplied. rewrite ChiSourceChange.left_chi_shape.
    set (prefix := LaxCommaCellComponent.prefix T E).
    set (high := one_comp Last prefix (LaxCommaCellComponent.third_entry variance side T E u) 0
      [m;z;h;W] (one_mor Last prefix [z;h;W])).
    change (exists b3, high :: one_mor Last prefix [z;h;W] =
      [b3;carried_one (FullStarCommaCoordinateUnit.map_part T E W h z 2);
        carried_one (FullStarCommaCoordinateUnit.map_part T E W h z 1);id_ob W]).
    exists high.
    rewrite <- cone_ones_is_identity by (apply LaxCommaCellComponent.prefix_shape || reflexivity).
    reflexivity. }
  destruct one_prefix as (b5 & b4 & tail_shape).
  destruct cone_ones as (b3 & one_shape).
  assert (ones := eq_trans tail_shape (f_equal (fun rest => b5 :: b4 :: rest) one_shape)).
  unfold supplied in *.
  rewrite ones. cbn [app].
  rewrite motive_instance.
  unfold natural_last_map_identity, natural_last_map, FullStarCommaCoordinateUnit.identity_coordinate,
    FullStarCommaCoordinateUnit.second_part, FullStarCommaCoordinateUnit.center_args.
  cbv zeta. change (dir_of R) with Last. now rewrite ones.
Qed.

Theorem right_canonical_total_coordinate_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ E star) ->
  signature_over Σ Γ Last (entries R) -> derivable Σ (j_args Γ args (sg_ctx (entries R))) ->
  derivable Σ (j_tm Γ right_canonical_total_coordinate right_canonical_total_coordinate_type).
Proof.
  intros registry Tt Et signed fields.
  destruct (read_right_cone Σ Γ variance side E X p T u a ell W h z m k r fields) as (left & _).
  destruct (read_left_cone Σ Γ variance side E T u W h z m left) as (Wt & ht & zt & _).
  pose proof (Forall_inv (Forall_inv_tail (Logic.proj1 (signature_over_iff _ _ _ _) signed))) as rel_ctx.
  pose proof (ChiRightCoordinate.coordinate_frame_typed variance side E X p T u a ell Σ Γ rel_ctx) as rel_h.
  pose proof (ChiRightRestrictionTotalCoordinate.total_frame_typed variance side E X p T u a ell Σ Γ rel_ctx) as rel_z.
  destruct (right_cone_carrier_shape variance side E X p T u a ell) as (shape & _).
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u a ell) as (size & mors).
  pose proof (LastRelativeMapNaturality.last_relative_map_frame_typed (firstn 5 (entries R)) Σ Γ args registry) as data.
  cbv zeta in data. rewrite shape, size, mors in data.
  destruct (data (right_cone_operations variance side E X p T u a ell) signed fields)
    as (contract & actual & _ & carrier_t & k_t & relative).
  pose proof (relative T (v 4) rel_h) as h_t.
  pose proof (relative E (v 3) rel_z) as z_t.
  pose proof (term_context _ _ _ _ carrier_t) as frame_t.
  assert (width : length frame = 12) by (rewrite morphism_frame_width, size, mors; reflexivity).
  pose proof (fun value A typed => weaken_typed_term_aligned Σ Γ frame value A registry frame_t typed) as weaken.
  rewrite width in weaken.
  pose proof (total_canonical_in_frame_typed variance side E X p T u a ell W h z m k r Σ Γ registry frame_t
    (weaken _ _ Wt) (weaken _ _ Tt) (weaken _ _ Et) (weaken _ _ ht) (weaken _ _ zt) carrier_t k_t h_t z_t) as canonical_t.
  assert (W0t : derivable Σ (j_tm Γ (LastMapNaturalitySyntax.first_structure R args) star)).
  { unfold LastMapNaturalitySyntax.first_structure. now rewrite size. }
  assert (z0t : derivable Σ (j_tm Γ ((v 3)[!args]) (mapT (LastMapNaturalitySyntax.first_structure R args) E))).
  { unfold LastMapNaturalitySyntax.first_structure. now rewrite size. }
  pose proof (ChiRightCanonicalCoordinate.first_identity variance side E X p T u a ell W h z m k r) as identity.
  pose proof (LastMapNaturality.natural_last_map_rules_typed Σ Γ R args E (v 3) registry
    ltac:(rewrite size; lia) ltac:(rewrite mors; lia) contract ltac:(now rewrite size) identity W0t Et z0t) as rules.
  cbv zeta in rules. unfold LastMapNaturalitySyntax.natural_width, LastMapNaturalitySyntax.first_structure in rules.
  rewrite size, mors in rules.
  destruct (rules carrier_t k_t z_t) as [beta _].
  pose proof (morphism_contraction_in_frame_typed Σ Γ R args map_motive center registry contract frame_t beta) as action_t.
  assert (formed : derivable Σ (j_ty (frame ++ Γ) motive)).
  { unfold motive. apply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ registry canonical_t)).
    - exact action_t.
    - exact canonical_t. }
  assert (guard : displayed_natural R motive no_families).
  { apply displayed_maps; [exact I| |].
    - change (Forall (over_ctx (total entry_size (dummies (sg_mor R) ++ entries R))) [w W]).
      rewrite total_entry_size_app, morphism_dummies_width, mors.
      change (total entry_size (entries R)) with (sg_size R). rewrite size.
      constructor; [now exists W|constructor].
    - apply cov_fixed, fixed_over. rewrite app_nil_r, total_entry_size_app, morphism_dummies_width, mors.
      change (total entry_size (entries R)) with (sg_size R). rewrite size. now exists E. }
  pose proof (natural_last_map_identity_computation_typed Σ Γ R args E (v 3) registry
    ltac:(rewrite size; lia) ltac:(rewrite mors; lia) contract ltac:(now rewrite size) identity W0t Et z0t) as computed.
  cbv zeta in computed. unfold LastMapNaturalitySyntax.natural_width, LastMapNaturalitySyntax.first_structure in computed.
  rewrite size, mors in computed.
  specialize (computed carrier_t k_t z_t).
  assert (unit : derivable Σ (j_tm Γ (FullStarCommaCoordinateUnit.identity_coordinate_comparison T E W h z)
    (FullStarCommaCoordinateUnit.identity_coordinate_type T E W h z))).
  { pose proof (derivable_registry_extension [] Σ _ FullStarCommaCoordinateUnit.identity_template) as template.
    assert (input : derivable Σ (j_sub Γ [z;h;W;E;T] FullStarCommaCoordinateUnit.parameters)).
    { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
      unfold FullStarCommaCoordinateUnit.parameters.
      repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ Wt). }
    pose proof (substitute_complete_term Σ registry _ _ _ _ _ input template) as instantiated.
    unfold FullStarCommaCoordinateUnit.identity_coordinate_type in instantiated |- *.
    rewrite FullStarCommaCoordinateUnit.identity_comparison_substitution, subst_eqq, subst_thenm, subst_identity,
      subst_unit_l, FullStarCommaCoordinateUnit.identity_coordinate_substitution in instantiated.
    exact instantiated. }
  change (derivable Σ (j_tm Γ (natural_last_map_identity_computation R args E (v 3))
    (eqq W E (thenm W W E (id_ob W) z) z (natural_last_map_identity R args E (v 3)) center))) in computed.
  pose proof (thenm_typed Σ Γ W W E (id_ob W) z Wt Wt Et (object_identity_typed Σ Γ W Wt) zt) as id_z.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry computed)) as comp_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ comp_type) as (_ & id_action_t & unit_t & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry unit)) as unit_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ unit_type) as (_ & _ & point_span_t & _).
  assert (at_point : derivable Σ (j_tm Γ point (motive[^morphism_point R args]))).
  { rewrite motive_on_point.
    exact (PullbackConeComparison.square_chain_typed Σ Γ W E (thenm W W E (id_ob W) z) z
      _ _ _ _ _ Wt Et id_z zt id_action_t unit_t point_span_t computed unit). }
  destruct (ordinary_morphism_contraction_rules Σ Γ R args motive point contract formed guard at_point) as [_ finish].
  unfold right_canonical_total_coordinate.
  rewrite <- motive_on_lifts. exact (finish lifted actual).
Qed.
End Projection.
