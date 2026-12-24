(* Restricting the test of the ordinary dependent product preserves its
   evaluation map. The comparison is computed from the displayed test
   triangles and the ordinary pullback map between the test domains. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.Subst Core.Equations Core.CarrierData
  Core.ExtensionSections Core.DependentProductPullback Core.Structures Core.PointMorphisms.
From CaTTExp Require Core.SectionExtensionAction Core.SectionConeReconstruction
  Core.GroupoidPullback Core.CommaPullbackOtherInverse.
From CaTTExp Require Import Core.SectionActionFromTestTriangle Core.PullbackTestChangeMap Core.PullbackTestCompositionPath Core.PullbackTestChangeComposition Core.PullbackTestComposeCone Core.SectionEvaluationRestrictionPath.
Import ListNotations.
Module Rec := SectionConeReconstruction.
Module Pull := GroupoidPullback.
Module Inverse := CommaPullbackOtherInverse.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation S0 := (v 0).
Local Abbreviation R := (v 1).
Local Abbreviation M := (v 3).
Local Abbreviation W := (v 5).
Local Abbreviation V := (v 7).
Local Definition u := mp R S0 (v 2).
Local Definition w := mp W S0 (v 6).
Local Definition t := mp V S0 (v 8).
Local Definition g := mp W V (v 9).
Local Definition J := extension_sections_object.
Local Definition j := mp J S0 extension_sections_projection.
Local Definition h := mp V J (v 11).
Local Definition over_g := eqn W S0 (tm w) (tm (cmp g t)) (v 10).
Local Definition over_h := eqn V S0 (tm t) (tm (cmp h j)) (v 12).
Local Definition over_composite := pullback_test_composite_label g h j over_g over_h.

Definition dependent_product_test_naturality_context : Ctx K :=
  ctx_of [star; star; ob 1 0; star; ob 3 1; star; ob 5 0; star; ob 7 0; ob 5 7;
    eq_ty over_g; hom V J; eq_ty over_h; datum_c st S0; datum_r st cell S0 13].
Local Abbreviation G := dependent_product_test_naturality_context.
Local Definition P := pull st R S0 (tm u) W (tm w).
Local Definition P' := pull st R S0 (tm u) V (tm t).
Local Definition Q := pull st R S0 (tm u) J (tm j).
Local Definition C := ext_head st true R S0 (tm u) W (tm w).
Local Definition C' := ext_head st true R S0 (tm u) V (tm t).
Local Definition D := section_evaluation_domain.
Local Definition span X p := subs [R; S0; tm u; X; p; v 13; v 14].
Local Definition p := mp P C (subst_tm Pull.pullback_to_comma (span W (tm w))).
Local Definition p' := mp P' C' (subst_tm Pull.pullback_to_comma (span V (tm t))).
Local Definition i := mp D Q (subst_tm Pull.comma_to_pullback (span J (tm j))).
Local Definition q := mp Q D (subst_tm Pull.pullback_to_comma (span J (tm j))).
Local Definition e := mp D M section_evaluation.
Local Definition params X w h d := subs (Row 0 5 ++ [X; w; h; d]).
Local Definition a := mp C D
  (subst_tm Rec.section_action_map (params W (tm w) (tm (cmp g h)) (pf over_composite))).
Local Definition a' := mp C' D
  (subst_tm Rec.section_action_map (params V (tm t) (tm h) (pf over_h))).

Local Definition change X w Y y f d :=
  subst_tm pullback_test_change (subs [R; S0; tm u; X; w; Y; y; f; d]).
Definition dependent_product_test_change :=
  change W (tm w) V (tm t) (tm g) (pf over_g).
Local Definition f := mp P P' dependent_product_test_change.
Local Definition f' := change V (tm t) J (tm j) (tm h) (pf over_h).
Local Definition f_total := change W (tm w) J (tm j) (tm (cmp g h)) (pf over_composite).

Local Definition action_args X x f d :=
  subs (Row 0 5 ++ [X; x; J; tm j; f; d; v 13; v 14]).
Local Definition total_args := action_args W (tm w) (tm (cmp g h)) (pf over_composite).
Local Definition target_args := action_args V (tm t) (tm h) (pf over_h).
Local Definition composition_args :=
  subs [R; S0; tm u; W; tm w; V; tm t; tm g; pf over_g; J; tm j; tm h; pf over_h].

Local Lemma total_args_ok : ok_sub K bare_kernel G total_args section_action_from_triangle_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma target_args_ok : ok_sub K bare_kernel G target_args section_action_from_triangle_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma composition_args_ok : ok_sub K bare_kernel G composition_args pullback_test_composition_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma inverse_args_ok : ok_sub K bare_kernel G (span J (tm j)) Pull.groupoid_span_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.

Local Definition restriction_prefix :=
  subs [P; P'; Q; C; C'; D; M; tm p; tm p'; tm a; tm a'; tm i; tm q; tm e; tm f; f_total; f'].
Local Lemma restriction_prefix_ok :
  ok_sub K bare_kernel G restriction_prefix (Brep.take 17 section_evaluation_restriction_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
Qed.
Local Definition evaluate X x f d :=
  subst_tm dependent_product_evaluation (subs (Row 0 5 ++ [X; x; v 13; v 14; f; d])).
Definition dependent_product_test_naturality_type :=
  eqv (hom P M) (evaluate W (tm w) (tm (cmp g h)) (pf over_composite))
    (comp P P' (tm f) M (evaluate V (tm t) (tm h) (pf over_h))).

Theorem dependent_product_test_naturality_ok :
  { p : Tm K & ok_tm K bare_kernel G p dependent_product_test_naturality_type }.
Proof.
  destruct section_action_from_triangle_ok as [action d_action].
  pose (args := sub_extend (sub_extend (sub_extend (sub_extend restriction_prefix
    (subst_tm Inverse.comma_pullback_round_trip (span J (tm j)))) (subst_tm action total_args))
    (subst_tm action target_args)) (subst_tm pullback_test_composite_path composition_args)).
  assert (typed : ok_sub K bare_kernel G args section_evaluation_restriction_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ composition_args_ok eq_refl _ _ pullback_test_composite_path_ok)].
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ target_args_ok eq_refl _ _ d_action)].
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ total_args_ok eq_refl _ _ d_action)].
    apply ok_snoc; [exact restriction_prefix_ok|].
    exact (tm_subst K bare_kernel _ _ _ inverse_args_ok eq_refl _ _ Inverse.comma_pullback_round_trip_ok). }
  exists (subst_tm section_evaluation_restriction_path args).
  exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ section_evaluation_restriction_path_ok).
Qed.
Print Assumptions dependent_product_test_naturality_ok.
