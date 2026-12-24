(* Test-domain naturality of dependent-product evaluation with its
   specified triangle over the family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.Equations Core.Subst Core.PointMorphisms
  Core.ExtensionSections Core.DependentProductPullback.
From CaTTExp Require Import Core.DependentProductTestNaturality
  Core.SectionEvaluationCompareTestMaps Core.SectionEvaluationCompleteTestComparison.
From CaTTExp Require Core.SectionPrecompositionAssociativity Core.SectionEvaluationPrecompose
  Core.PullbackTestFamilyReadings Core.PullbackTestChangeMap Core.PullbackTestCompositionFamily
  Core.PullbackTestCompositionPath Core.SectionMapProjection Core.SectionCompositeProjectionReadings
  Core.DependentProductEvaluationRestriction.
Import ListNotations.
Module N := DependentProductTestNaturality.
Module T := PullbackTestChangeMap.
Module Path := PullbackTestCompositionPath.
Module PF := PullbackTestCompositionFamily.
Module Assoc := SectionPrecompositionAssociativity.
Module Restrict := SectionEvaluationPrecompose.
Module Evaluation := DependentProductEvaluationRestriction.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := dependent_product_test_naturality_context.
Local Abbreviation S0 := (v 0).
Local Abbreviation R := (v 1).
Local Abbreviation M := (v 3).
Local Abbreviation P := N.P.
Local Abbreviation Q := N.Q.
Local Abbreviation U := N.P'.
Local Abbreviation J := N.J.
Local Abbreviation wJ := (tm N.j).
Local Definition m := mp M R (v 4).
Local Definition on_P := mp P R (p_up st R S0 (v 2) (v 5) (v 6)).
Local Definition on_U := mp U R (p_up st R S0 (v 2) (v 7) (v 8)).
Local Definition on_Q := mp Q R (p_up st R S0 (v 2) J wJ).
(* Apply the same evaluation calculation at the two test domains. *)
Local Definition evaluation_args (source : bool) :=
  let X := if source then v 5 else v 7 in
  let x := if source then v 6 else v 8 in
  let h := if source then tm (cmp N.g N.h) else tm N.h in
  let label := if source then pf N.over_composite else pf N.over_h in
  subs [v 0; v 1; v 2; v 3; v 4; X; x; v 13; v 14; h; label].
Local Lemma evaluation_args_ok source :
  ok_sub K bare_kernel G (evaluation_args source) dependent_product_evaluation_context.
Proof.
  destruct source; apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)); vm_compute; reflexivity.
Qed.
Local Definition test_term t source := subst_tm t (evaluation_args source).
Local Definition test_path (a : @eq_ K) source :=
  let at_test t := test_term t source in
  eqn (at_test (from a)) (at_test (to a)) (at_test (lhs a)) (at_test (rhs a)) (at_test (pf a)).
Local Definition test_map (m : @map_ K) source :=
  mp (test_term (dom m) source) (test_term (cod_ m) source) (test_term (tm m) source).
Local Definition evQ := test_map Evaluation.evQ true.
Local Definition evQ_triangle := test_path Evaluation.evQ_triangle true.
Local Definition moved := test_map Evaluation.moved.
Local Definition eX := test_map Evaluation.eX.
Local Definition move_label := test_path Evaluation.move_label.
Local Definition displayed_change_label := test_path Evaluation.displayed_change_label.
Local Definition e_display := test_path Evaluation.e_display.
Local Definition e_usual := test_path Evaluation.e_usual.
Local Definition intermediate := test_path Evaluation.intermediate.
Local Definition read := test_term Evaluation.read.
Local Lemma read_ok source :
  ok_tm K bare_kernel G (read source)
    (eqv (eq_ty (e_usual source)) (pf (e_usual source)) (pf (e_display source))).
Proof.
  exact (tm_subst K bare_kernel _ _ _ (evaluation_args_ok source) eq_refl _ _ Evaluation.read_ok).
Qed.
Local Definition mapped := test_term Evaluation.mapped.
Local Lemma mapped_ok source :
  ok_tm K bare_kernel G (mapped source)
    (eq_ty (test_path Evaluation.mapped_path source)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ (evaluation_args_ok source) eq_refl _ _ Evaluation.mapped_ok).
Qed.
Local Definition projection := test_term Evaluation.projection.
Local Lemma projection_ok source :
  ok_tm K bare_kernel G (projection source)
    (eqv (eq_ty (test_path Evaluation.needed source))
      (pf (test_path Evaluation.computed_projection source)) (pf (test_path Evaluation.needed source))).
Proof.
  exact (tm_subst K bare_kernel _ _ _ (evaluation_args_ok source) eq_refl _ _ Evaluation.projection_ok).
Qed.
Local Definition move := test_term Evaluation.move.
Local Lemma move_ok source :
  ok_tm K bare_kernel G (move source)
    (eqv (hom (dom (eX source)) M) (tm (eX source))
      (tm (cmp (moved source) (test_map Evaluation.evQ source)))).
Proof.
  exact (tm_subst K bare_kernel _ _ _ (evaluation_args_ok source) eq_refl _ _ Evaluation.move_ok).
Qed.
Local Definition move_family := test_term Evaluation.move_family.
Local Lemma move_family_ok source :
  ok_tm K bare_kernel G (move_family source)
    (eqv (eq_ty (e_display source)) (pf (e_display source))
      (pf (thn cell (post_ cell (eqn (dom (eX source)) M (tm (eX source))
        (tm (cmp (moved source) (test_map Evaluation.evQ source))) (move source)) m) (intermediate source)))).
Proof.
  exact (tm_subst K bare_kernel _ _ _ (evaluation_args_ok source) eq_refl _ _ Evaluation.move_family_ok).
Qed.


(* The ordinary change-of-test projection has two readings. *)
Local Definition f_args := subs [R; S0; tm N.u; v 5; v 6; v 7; v 8; v 9; v 10].
Local Definition f_display := eqn P R (tm on_P) (tm (cmp N.f on_U))
  (subst_tm PullbackTestFamilyReadings.pullback_test_family_displayed f_args).
Local Definition f_usual := eqn P R (tm on_P) (tm (cmp N.f on_U))
  (subst_tm T.pullback_test_change_family f_args).
Local Definition f_reading := subst_tm PullbackTestFamilyReadings.pullback_test_family_agreement f_args.
Local Lemma f_reading_ok : ok_tm K bare_kernel G f_reading (eqv (eq_ty f_usual) (pf f_usual) (pf f_display)).
Proof.
  assert (args : ok_sub K bare_kernel G f_args T.pullback_test_change_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 70)
      (check_premises_sound K bare_kernel 70)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ PullbackTestFamilyReadings.pullback_test_family_agreement_ok).
Qed.
Local Definition reading_prefix (a b : @eq_ K) :=
  subs [from a; to a; lhs a; rhs a; pf a; pf b].
Local Definition turn_reading (a b : @eq_ K) witness :=
  subst_tm SectionMapProjection.inverse_comparison (sub_extend (reading_prefix a b) witness).
Local Lemma turn_reading_ok a b witness :
  ok_sub K bare_kernel G (reading_prefix a b) (Brep.take 6 SectionMapProjection.inverse_context) ->
  ok_tm K bare_kernel G witness (eqv (eq_ty a) (pf a) (pf b)) ->
  ok_tm K bare_kernel G (turn_reading a b witness) (eqv (eq_ty a) (pf b) (pf a)).
Proof.
  intros entries law.
  assert (args : ok_sub K bare_kernel G (sub_extend (reading_prefix a b) witness)
    SectionMapProjection.inverse_context).
  { apply ok_snoc; [exact entries|exact law]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ SectionMapProjection.inverse_comparison_ok).
Qed.
Local Lemma context_ok : ok_ctx K bare_kernel G.
Proof.
  apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)); vm_compute; reflexivity.
Qed.
Local Lemma reading_prefix_ok a b witness :
  ok_sub K bare_kernel G (subs [from a; to a; lhs a; rhs a]) (Brep.take 4 SectionMapProjection.inverse_context) ->
  ok_tm K bare_kernel G witness (eqv (eq_ty a) (pf a) (pf b)) ->
  ok_sub K bare_kernel G (reading_prefix a b) (Brep.take 6 SectionMapProjection.inverse_context).
Proof.
  intros boundary law.
  pose proof (Evaluation.compared_endpoints _ _ _ _ (typed_type K bare_kernel G _ _ context_ok law)) as paths.
  apply ok_snoc; [|exact (snd paths)].
  apply ok_snoc; [exact boundary|exact (fst paths)].
Qed.
Local Definition f_reverse := turn_reading f_usual f_display f_reading.
Local Definition read_target := turn_reading (e_usual false) (e_display false) (read false).
Local Lemma f_reverse_ok :
  ok_tm K bare_kernel G f_reverse (eqv (eq_ty f_usual) (pf f_display) (pf f_usual)).
Proof.
  apply turn_reading_ok; [|exact f_reading_ok].
  eapply reading_prefix_ok; [|exact f_reading_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)); vm_compute; reflexivity.
Qed.
Local Lemma read_target_ok :
  ok_tm K bare_kernel G read_target (eqv (eq_ty (e_usual false)) (pf (e_display false)) (pf (e_usual false))).
Proof.
  apply turn_reading_ok; [|exact (read_ok false)].
  eapply reading_prefix_ok; [|exact (read_ok false)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)); vm_compute; reflexivity.
Qed.
Local Definition f' := mp U Q N.f'.
Local Definition change := mp P Q N.f_total.
Local Definition composed := eqn P Q (tm (cmp N.f f')) (tm change)
  (subst_tm Path.pullback_test_composite_path N.composition_args).
Local Definition composed_over := post_ cell composed on_Q.
Local Definition c0 := assoc cell N.f f' on_Q.
Local Definition c1 := pre_ cell N.f (turn cell (displayed_change_label false)).
Local Definition c2 := turn cell f_display.
Local Definition composed_front := path cell c0 [c1; c2].
Local Definition label_comp := Assoc.section_composite_triangle N.f f' on_Q f_display (displayed_change_label false).
Local Definition composed_displayed :=
  thn cell composed_front (thn cell (Equations.same cell on_P) (displayed_change_label true)).
Local Definition composed_needed := thn cell (turn cell label_comp) (displayed_change_label true).
Local Definition composed_normalize :=
  subst_tm SectionCompositeProjectionReadings.Double.proof
    (subs [P; R; lhs c0; rhs c0; rhs c1; rhs c2; rhs (displayed_change_label true);
      pf c0; pf c1; pf c2; pf (displayed_change_label true)]).
Local Lemma composed_normalize_ok :
  ok_tm K bare_kernel G composed_normalize
    (eqv (eq_ty composed_displayed) (pf composed_displayed) (pf composed_needed)).
Proof. refine (snd (checks_sound K bare_kernel 90 _ _ _ _)); vm_compute; reflexivity. Qed.
Local Definition composed_family := subst_tm PF.pullback_test_composite_family N.composition_args.
Local Lemma composed_family_ok :
  ok_tm K bare_kernel G composed_family
    (eqv (eq_ty composed_over) (pf composed_over) (pf composed_displayed)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ N.composition_args_ok eq_refl _ _ PF.pullback_test_composite_family_ok).
Qed.
Local Definition composed_law :=
  let H := eqv (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 6)]
    H (v 4) (v 6) [P; R; lhs composed_over; rhs composed_over; pf composed_over; pf composed_displayed;
      pf composed_needed; composed_family; composed_normalize].
Local Lemma composed_law_ok :
  ok_tm K bare_kernel G composed_law (eqv (eq_ty composed_over) (pf composed_over) (pf composed_needed)).
Proof.
  pose (E := ctx_of (let H := eqv (ob 0 1) (v 2) (v 3) in
    [star; star; ob 0 1; ob 0 1; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 6)])).
  pose (H := eqv (ob 0 1) (v 2) (v 3)).
  assert (chain : ok_tm K bare_kernel E (coh_ cell E (eqv H (v 4) (v 6)) (ids 9)) (eqv H (v 4) (v 6))).
  { refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. }
  pose proof (typed_type K bare_kernel G _ _ context_ok composed_family_ok) as tp.
  pose proof (Evaluation.compared_endpoints _ _ _ _ tp) as sides.
  pose proof (Evaluation.compared_endpoints _ _ _ _
    (typed_type K bare_kernel G _ _ context_ok composed_normalize_ok)) as readings.
  assert (args : ok_sub K bare_kernel G
    (subs [P; R; lhs composed_over; rhs composed_over; pf composed_over; pf composed_displayed;
      pf composed_needed; composed_family; composed_normalize]) E).
  { apply ok_snoc; [|exact composed_normalize_ok]. apply ok_snoc; [|exact composed_family_ok].
    apply ok_snoc; [|exact (snd readings)].
    apply ok_snoc; [|exact (snd sides)]. apply ok_snoc; [|exact (fst sides)].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
      (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ chain).
Qed.

(* Compare both readings through evaluation on the section pullback. *)
Local Definition middle_prefix :=
  subs [P; U; Q; M; R; tm (moved true); tm change; tm N.f; tm (moved false); tm f'; tm evQ; tm m;
    tm on_P; tm on_U; tm on_Q; pf (move_label true); pf (displayed_change_label true); pf f_display;
    pf (move_label false); pf (displayed_change_label false); pf evQ_triangle].
Local Lemma middle_prefix_ok :
  ok_sub K bare_kernel G middle_prefix (Brep.take 21 section_evaluation_compare_tests_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 90)
    (check_premises_sound K bare_kernel 90)). vm_compute. reflexivity.
Qed.
Local Definition middle_args :=
  sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend middle_prefix
    (mapped true)) (pf composed)) (mapped false)) (projection true)) composed_law) (projection false).
Local Lemma middle_args_ok :
  ok_sub K bare_kernel G middle_args section_evaluation_compare_tests_context.
Proof.
  apply ok_snoc; [|exact (projection_ok false)]. apply ok_snoc; [|exact composed_law_ok].
  apply ok_snoc; [|exact (projection_ok true)]. apply ok_snoc; [|exact (mapped_ok false)].
  apply ok_snoc.
  2: { exact (tm_subst K bare_kernel _ _ _ N.composition_args_ok eq_refl _ _ Path.pullback_test_composite_path_ok). }
  apply ok_snoc; [exact middle_prefix_ok|exact (mapped_ok true)].
Qed.
Local Definition middle := subst_tm section_evaluation_compare_tests middle_args.
Local Definition middle_family := subst_tm section_evaluation_compare_tests_triangle middle_args.
Local Definition final_prefix :=
  subs [P; U; M; R; tm N.f; tm m; tm on_P; tm on_U; tm (eX true);
    tm (cmp (moved true) evQ); tm (cmp (moved false) evQ); tm (eX false); pf f_display; pf f_usual;
    pf (e_display true); pf (intermediate true); pf (intermediate false); pf (e_display false);
    pf (e_usual true); pf (e_usual false)].
Local Lemma final_prefix_ok :
  ok_sub K bare_kernel G final_prefix (Brep.take 20 section_evaluation_complete_test_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 90)
    (check_premises_sound K bare_kernel 90)). vm_compute. reflexivity.
Qed.
Local Definition final_args :=
  sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend
    final_prefix (move true)) middle) (move false)) (move_family true)) middle_family)
    (move_family false)) (read true)) read_target) f_reverse.
Local Lemma final_args_ok : ok_sub K bare_kernel G final_args section_evaluation_complete_test_context.
Proof.
  apply ok_snoc; [|exact f_reverse_ok].
  apply ok_snoc; [|exact read_target_ok].
  apply ok_snoc; [|exact (read_ok true)]. apply ok_snoc; [|exact (move_family_ok false)].
  apply ok_snoc.
  2: { exact (tm_subst K bare_kernel _ _ _ middle_args_ok eq_refl _ _ section_evaluation_compare_tests_triangle_ok). }
  apply ok_snoc; [|exact (move_family_ok true)]. apply ok_snoc; [|exact (move_ok false)].
  apply ok_snoc.
  2: { exact (tm_subst K bare_kernel _ _ _ middle_args_ok eq_refl _ _ section_evaluation_compare_tests_ok). }
  apply ok_snoc; [exact final_prefix_ok|exact (move_ok true)].
Qed.

Definition dependent_product_test_family_path :=
  subst_tm section_evaluation_complete_test_comparison final_args.
Theorem dependent_product_test_family_path_ok :
  ok_tm K bare_kernel G dependent_product_test_family_path dependent_product_test_naturality_type.
Proof.
  exact (tm_subst K bare_kernel _ _ _ final_args_ok eq_refl _ _ section_evaluation_complete_test_comparison_ok).
Qed.
Local Definition restricted :=
  Restrict.pre_triangle N.f m (eX false) (e_usual false) f_usual.
Local Definition compared := eqn P M (tm (eX true)) (tm (cmp N.f (eX false))) dependent_product_test_family_path.
Definition dependent_product_test_family_type :=
  eqv (eq_ty (e_usual true)) (pf (e_usual true))
    (pf (thn cell (post_ cell compared m) restricted)).
Definition dependent_product_test_family :=
  subst_tm section_evaluation_complete_test_triangle final_args.
Theorem dependent_product_test_family_ok :
  ok_tm K bare_kernel G dependent_product_test_family dependent_product_test_family_type.
Proof.
  exact (tm_subst K bare_kernel _ _ _ final_args_ok eq_refl _ _ section_evaluation_complete_test_triangle_ok).
Qed.
Print Assumptions dependent_product_test_family_path_ok.
Print Assumptions dependent_product_test_family_ok.
