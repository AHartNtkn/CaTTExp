(* Compare dependent-product evaluation with restriction through the
   pullback of the section object, retaining its triangle over the family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.Equations Core.Subst Core.PointMorphisms
  Core.ExtensionSections Core.DependentProductPullback.
From CaTTExp Require Core.SectionConeReconstruction Core.CommaPullbackOtherInverse
  Core.CommaPullbackFamilyRoundTrips Core.CommaRoundTripProjection Core.GroupoidPullback
  Core.SectionPrecompositionAssociativity Core.SectionEvaluationPrecompose
  Core.PullbackTestChangeMap Core.SectionActionFromTestTriangle Core.SectionActionTestFamily
  Core.SectionActionPullbackCone Core.PullbackRoundTripProjection Core.SectionMapProjection.
From CaTTExp Require Import Core.SectionEvaluationInsertRoundTrip Core.SectionEvaluationTriangleChange
  Core.SectionCompositeProjectionReadings.
Import ListNotations.
Module Rec := SectionConeReconstruction.
Module Other := CommaPullbackOtherInverse.
Module Round := CommaRoundTripProjection.
Module Usual := CommaPullbackFamilyRoundTrips.
Module Assoc := SectionPrecompositionAssociativity.
Module Restrict := SectionEvaluationPrecompose.
Module T := PullbackTestChangeMap.
Module Action := SectionActionTestFamily.
Module Cone := SectionActionPullbackCone.
Module Chosen := SectionActionFromTestTriangle.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := dependent_product_evaluation_context.
Local Abbreviation S0 := (v 0).
Local Abbreviation R := (v 1).
Local Abbreviation M := (v 3).
Local Abbreviation X := (v 5).
Local Abbreviation x := (v 6).
Local Definition J := extension_sections_object.
Local Definition wJ := extension_sections_projection.
Local Definition span Y w := subs [R; S0; v 2; Y; w; v 7; v 8].
Local Definition source_span := span X x.
Local Definition spanJ := span J wJ.
Local Definition Xp := DependentProductPullback.P.
Local Definition Xc := DependentProductPullback.C.
Local Definition D := section_evaluation_domain.
Local Definition Q := pull st R S0 (v 2) J wJ.
Local Definition m := mp M R (v 4).
Local Definition xR := DependentProductPullback.p.
Local Definition xC := DependentProductPullback.c.
Local Definition on_Q := mp Q R (p_up st R S0 (v 2) J wJ).
Local Definition on_D := mp D R section_evaluation_domain_projection.
Local Definition eval := mp D M section_evaluation.
Local Definition to_comma := mp Q D (subst_tm GroupoidPullback.pullback_to_comma spanJ).
Local Definition to_pullback := mp D Q (subst_tm GroupoidPullback.comma_to_pullback spanJ).
Local Definition q := DependentProductPullback.q.
Local Definition a := mp Xc D (subst_tm Rec.section_action_map DependentProductPullback.old_args).
Local Definition q_display :=
  eqn Xp R (tm xR) (tm (cmp q xC)) (subst_tm (pf (PullbackRoundTripProjection.q_beta false)) source_span).
Local Definition q_usual :=
  eqn Xp R (tm xR) (tm (cmp q xC)) (subst_tm GroupoidPullback.pullback_to_comma_left source_span).
Local Definition a_triangle :=
  eqn Xc R (tm xC) (tm (cmp a on_D)) (subst_tm (pf Rec.beta) DependentProductPullback.old_args).
Local Definition evaluation := eqn D R (tm (cmp eval m)) (tm on_D) section_evaluation_over_domain.
Local Definition qJ_label :=
  eqn Q R (tm on_Q) (tm (cmp to_comma on_D)) (subst_tm (pf (Round.q_beta false)) spanJ).
Local Definition iJ_label :=
  eqn D R (tm on_D) (tm (cmp to_pullback on_Q)) (subst_tm (pf Other.left_change) spanJ).
Local Definition round := subst_tm Round.comma_round_trip spanJ.
Local Definition round_family := subst_tm (Round.comma_round_trip_at_projection false) spanJ.
Local Definition a_cone := projT1 Cone.section_action_pullback_cone_ok.
Local Definition a_cone_ok := projT2 Cone.section_action_pullback_cone_ok.
(* Read the source projection in the form carried by the section action. *)
Local Definition q_reverse_args := Usual.reverse_args Usual.q_carried Usual.q_standard Usual.q_carried_law.
Local Lemma q_reverse_args_ok : ok_sub K bare_kernel GroupoidPullback.groupoid_span_context
  q_reverse_args SectionMapProjection.inverse_context.
Proof.
  apply ok_snoc; [|exact Usual.q_carried_law_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)); vm_compute; reflexivity.
Qed.
Local Definition q_reading := subst_tm (subst_tm SectionMapProjection.inverse_comparison q_reverse_args) source_span.
Local Lemma q_reading_ok :
  ok_tm K bare_kernel G q_reading (eqv (eq_ty q_usual) (pf q_usual) (pf q_display)).
Proof.
  assert (args : ok_sub K bare_kernel G source_span GroupoidPullback.groupoid_span_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 70)
      (check_premises_sound K bare_kernel 70)); vm_compute; reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _
    (tm_subst K bare_kernel _ _ _ q_reverse_args_ok eq_refl _ _ SectionMapProjection.inverse_comparison_ok)).
Qed.
Local Definition nested :=
  Restrict.pre_triangle a m eval evaluation a_triangle.
Local Definition eX := mp Xp M dependent_product_evaluation.
Local Definition read_args :=
  subs [Xp; Xc; M; R; tm q; tm (cmp a eval); tm m; tm xR; tm xC; pf nested; pf nested;
    pf q_usual; pf q_display; refl_ cell (eq_ty nested) (pf nested); q_reading].
Local Lemma read_args_ok : ok_sub K bare_kernel G read_args section_evaluation_triangle_change_context.
Proof.
  apply ok_snoc; [|exact q_reading_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)); vm_compute; reflexivity.
Qed.
Local Definition e_display := Restrict.pre_triangle q m (cmp a eval) nested q_display.
Local Definition e_usual :=
  eqn Xp R (tm (cmp eX m)) (tm xR)
    dependent_product_evaluation_over.
Local Definition read := subst_tm section_evaluation_triangle_change read_args.
Local Lemma read_ok : ok_tm K bare_kernel G read (eqv (eq_ty e_usual) (pf e_usual) (pf e_display)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ read_args_ok eq_refl _ _ section_evaluation_triangle_change_ok).
Qed.

(* The round trip at the section object uses its displayed comma legs. *)
Local Definition insert_prefix :=
  subs [Xp; Xc; D; Q; M; R; tm q; tm a; tm to_pullback; tm to_comma; tm eval; tm m;
    tm xR; tm xC; tm on_D; tm on_Q; pf q_display; pf a_triangle; pf iJ_label; pf qJ_label; pf evaluation].
Local Definition insert_args := sub_extend (sub_extend insert_prefix round) round_family.
Local Lemma spanJ_ok : ok_sub K bare_kernel G spanJ GroupoidPullback.groupoid_span_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 70)
    (check_premises_sound K bare_kernel 70)); vm_compute; reflexivity.
Qed.
Local Lemma insert_args_ok : ok_sub K bare_kernel G insert_args section_evaluation_insert_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ spanJ_ok eq_refl _ _
    (Round.comma_round_trip_at_projection_ok false))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ spanJ_ok eq_refl _ _ Round.comma_round_trip_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 85)
    (check_premises_sound K bare_kernel 85)); vm_compute; reflexivity.
Qed.
Local Definition moved := mp Xp Q (tm (cmp (cmp q a) to_pullback)).
Local Definition move_label :=
  Assoc.section_composite_triangle (cmp q a) to_pullback on_Q
    (Assoc.section_composite_triangle q a on_D q_display a_triangle) iJ_label.
Local Definition evQ := cmp to_comma eval.
Local Definition evQ_triangle := Restrict.pre_triangle to_comma m eval evaluation qJ_label.
Local Definition intermediate := Restrict.pre_triangle moved m evQ evQ_triangle move_label.
Local Definition move := subst_tm section_evaluation_insert_path insert_args.
Local Definition move_family := subst_tm section_evaluation_insert_triangle insert_args.
Local Lemma move_ok : ok_tm K bare_kernel G move (eqv (hom Xp M) (tm eX) (tm (cmp moved evQ))).
Proof.
  exact (tm_subst K bare_kernel _ _ _ insert_args_ok eq_refl _ _ section_evaluation_insert_path_ok).
Qed.
Local Lemma move_family_ok :
  ok_tm K bare_kernel G move_family
    (eqv (eq_ty e_display) (pf e_display)
      (pf (thn cell (post_ cell (eqn Xp M (tm eX) (tm (cmp moved evQ)) move) m) intermediate))).
Proof.
  exact (tm_subst K bare_kernel _ _ _ insert_args_ok eq_refl _ _ section_evaluation_insert_triangle_ok).
Qed.

(* Compare the determined comma action with the ordinary test change. *)
Local Definition convert_args :=
  subs [v 0; v 1; v 2; v 3; v 4; v 5; v 6; J; wJ; v 9; v 10; v 7; v 8].
Local Lemma convert_args_ok : ok_sub K bare_kernel G convert_args Chosen.section_action_from_triangle_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Definition standard_change :=
  subst_tm T.pullback_test_change (subs [R; S0; v 2; v 5; v 6; J; wJ; v 9; v 10]).
Local Definition displayed_change_label :=
  eqn Xp R (tm xR) (comp Xp Q standard_change R (tm on_Q))
    (subst_tm (pf Action.back) convert_args).
Local Definition mapped := subst_tm (Action.section_action_test_path a_cone) convert_args.
Local Definition mapped_path := eqn Xp Q (tm moved) standard_change mapped.
Local Lemma mapped_ok : ok_tm K bare_kernel G mapped (eq_ty mapped_path).
Proof.
  exact (tm_subst K bare_kernel _ _ _ convert_args_ok eq_refl _ _ (Action.section_action_test_path_ok _ a_cone_ok)).
Qed.

Local Definition start := assoc cell (cmp q a) to_pullback on_Q.
Local Definition target_leg := pre_ cell (cmp q a) (turn cell iJ_label).
Local Definition section_assoc := assoc cell q a on_D.
Local Definition section_leg := pre_ cell q (turn cell a_triangle).
Local Definition source_leg := turn cell q_display.
Local Definition path_args :=
  subs [Xp; R; lhs start; rhs start; rhs target_leg; rhs section_assoc; rhs section_leg; rhs source_leg;
    pf start; pf target_leg; pf section_assoc; pf section_leg; pf source_leg; rhs displayed_change_label; pf displayed_change_label].
Local Lemma path_args_ok : ok_sub K bare_kernel G path_args SectionCompositeProjectionReadings.Triple.context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 90)
    (check_premises_sound K bare_kernel 90)). vm_compute. reflexivity.
Qed.
Local Definition shown := path cell start [target_leg; section_assoc; section_leg; source_leg; displayed_change_label].
Local Definition needed := thn cell (turn cell move_label) displayed_change_label.
Local Definition path_normalization := subst_tm SectionCompositeProjectionReadings.Triple.proof path_args.
Local Lemma normalize_ok : ok_tm K bare_kernel G path_normalization (eqv (eq_ty shown) (pf shown) (pf needed)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ path_args_ok eq_refl _ _ SectionCompositeProjectionReadings.Triple.proof_ok).
Qed.
Local Definition reassociate := subst_tm SectionCompositeProjectionReadings.Triple.reassociate path_args.
Local Definition displayed_projection := thn cell (path cell start [target_leg; section_assoc; section_leg; source_leg]) displayed_change_label.
Local Lemma reassociate_ok : ok_tm K bare_kernel G reassociate (eqv (eq_ty displayed_projection)
    (pf displayed_projection) (pf shown)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ path_args_ok eq_refl _ _ SectionCompositeProjectionReadings.Triple.reassociate_ok).
Qed.
Local Definition computed_projection := post_ cell mapped_path on_Q.
Local Lemma displayed_ok :
  ok_tm K bare_kernel G (subst_tm (Action.section_action_test_family a_cone) convert_args)
    (eqv (eq_ty displayed_projection) (pf computed_projection) (pf displayed_projection)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ convert_args_ok eq_refl _ _
    (Action.section_action_test_family_ok _ a_cone_ok)).
Qed.
Local Definition normalize_prefix :=
  subs [Xp; R; lhs computed_projection; rhs computed_projection; pf computed_projection;
    pf displayed_projection; pf shown; pf needed].
Local Definition projection :=
  let H := eqv (ob 0 1) (v 2) (v 3) in
  subst_tm (coh_ cell (ctx_of [star; star; ob 0 1; ob 0 1; H; H; H; H;
    eqv H (v 4) (v 5); eqv H (v 5) (v 6); eqv H (v 6) (v 7)]) (eqv H (v 4) (v 7)) (ids 11))
    (sub_extend (sub_extend (sub_extend normalize_prefix
      (subst_tm (Action.section_action_test_family a_cone) convert_args)) reassociate) path_normalization).
Local Lemma compared_endpoints (D : Ctx K) B a b :
  ok_ty K bare_kernel D (eqv B a b) -> (ok_tm K bare_kernel D a B * ok_tm K bare_kernel D b B)%type.
Proof. inversion 1; subst; auto. Qed.
Local Lemma projection_ok :
  ok_tm K bare_kernel G projection (eqv (eq_ty needed) (pf computed_projection) (pf needed)).
Proof.
  pose (H := eqv (ob 0 1) (v 2) (v 3)).
  pose (E := ctx_of [star; star; ob 0 1; ob 0 1; H; H; H; H;
    eqv H (v 4) (v 5); eqv H (v 5) (v 6); eqv H (v 6) (v 7)]).
  pose (algebra := coh_ cell E (eqv H (v 4) (v 7)) (ids 11)).
  assert (alg : ok_tm K bare_kernel E algebra (eqv H (v 4) (v 7))).
  { refine (snd (checks_sound K bare_kernel 70 _ _ _ _)). vm_compute. reflexivity. }
  assert (wf : ok_ctx K bare_kernel G).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 75)
      (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity. }
  assert (read_type : ok_ty K bare_kernel G (eqv (eq_ty displayed_projection) (pf computed_projection) (pf displayed_projection))).
  { exact (typed_type K bare_kernel G _ _ wf displayed_ok). }
  pose proof (compared_endpoints _ _ _ _ read_type) as projections.
  pose proof (compared_endpoints _ _ _ _ (typed_type K bare_kernel G _ _ wf normalize_ok)) as readings.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend (sub_extend normalize_prefix
      (subst_tm (Action.section_action_test_family a_cone) convert_args)) reassociate) path_normalization) E).
  { apply ok_snoc; [|exact normalize_ok].
    apply ok_snoc; [|exact reassociate_ok].
    apply ok_snoc; [|exact displayed_ok].
    apply ok_snoc; [|exact (snd readings)].
    apply ok_snoc; [|exact (fst readings)].
    apply ok_snoc; [|exact (snd projections)].
    apply ok_snoc; [|exact (fst projections)].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
      (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ alg).
Qed.

Print Assumptions read_ok.
Print Assumptions move_ok.
Print Assumptions move_family_ok.
Print Assumptions mapped_ok.
Print Assumptions projection_ok.
