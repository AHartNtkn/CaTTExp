(* Evaluating a transposed section over the ordinary pullback recovers
   the prescribed evaluation and its triangle over the family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.Structures
  Core.StructureNames Core.Desc Core.DependentProductPullback Core.SectionLiftEvaluationBeta
  Core.PullbackRoundTripProjection Core.PointMorphisms Core.ExtensionSections Core.GroupoidPullback.
From CaTTExp Require Core.SectionEvaluationPrecompose Core.SectionConeReconstruction Core.ExtensionSectionMaps Core.SectionExtensionAction.
From CaTTExp Require Core.CommaPullbackFamilyRoundTrips Core.SectionPrecompositionRoundTrip
  Core.SectionEvaluationComparisonReverse Core.SectionEvaluationComparisonCompose.
Import ListNotations.
Module Product := DependentProductPullback.
Module Pre := SectionEvaluationPrecompose.
Module RoundTrip := SectionPrecompositionRoundTrip.
Module Reverse := SectionEvaluationComparisonReverse.
Module Compose := SectionEvaluationComparisonCompose.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation L := dependent_product_lifting_context.
Local Abbreviation C := Product.C.
Local Abbreviation P := Product.P.
Local Abbreviation M := (v 3).
Local Abbreviation R := (v 1).
Local Abbreviation m := Product.m_map.
Local Abbreviation q := Product.q.
Local Abbreviation z := Product.z.

Local Definition e := Product.given_evaluation.
Local Definition t := eqn C R (tm (cmp (cmp z e) m)) (tm Product.c) Product.triangle.
Local Definition s := Product.given_triangle.
Local Definition lift_args := Product.lift_args.
Local Definition evaluate_args := sub_extend (sub_extend (ids 9) dependent_product_lift)
  dependent_product_lift_over.
Local Definition computed_evaluation := mp P M (subst_tm dependent_product_evaluation evaluate_args).
Local Definition computed_triangle :=
  eqn P R (tm (cmp computed_evaluation m)) (tm Product.p)
    (subst_tm dependent_product_evaluation_over evaluate_args).
Local Definition nested := cmp q (cmp z e).
Local Definition nested_triangle := Pre.pre_triangle q m (cmp z e) t Product.q_triangle.
Local Definition via_beta := subst_tm section_lift_evaluation_round_trip lift_args.
Local Definition via_beta_triangle := subst_tm section_lift_evaluation_over_family lift_args.
Local Definition beta_path :=
  eqn C M (tm (cmp z e)) (tm (mp C M (subst_tm (tm Product.new_evaluation) evaluate_args))) via_beta.
Local Definition pre_path := pre_ cell q beta_path.
Local Definition pre_args := subs [P; C; M; R; tm q; tm m; tm Product.p; tm Product.c; pf Product.q_triangle;
  lhs beta_path; rhs beta_path; pf t; subst_tm (pf Product.new_triangle) evaluate_args; via_beta;
  via_beta_triangle].
Local Definition pre_comparison := subst_tm Pre.section_evaluation_precompose pre_args.
Local Definition reverse_args := subs [P; M; R; tm m; lhs pre_path; rhs pre_path; pf pre_path;
  tm Product.p; pf nested_triangle; pf computed_triangle; pre_comparison].
Local Definition first := turn cell pre_path.
Local Definition first_comparison := subst_tm Reverse.section_evaluation_comparison_reverse reverse_args.

Local Definition theta :=
  eqn P P (tm (cmp q z)) (tm (id_ P)) (subst_tm pullback_round_trip Product.comparison_args).
Local Definition theta_over := subst_tm (CommaPullbackFamilyRoundTrips.comma_pullback_family_round_trip false) Product.comparison_args.
Local Definition restriction_args :=
  subs [P; C; M; R; tm q; tm z; tm e; tm m; tm Product.p; tm Product.c;
    pf Product.q_triangle; pf Product.z_triangle; pf s; pf theta; theta_over].
Local Definition second := eqn P M (tm nested) (tm e)
  (subst_tm RoundTrip.section_precomposition_round_trip restriction_args).
Local Definition second_comparison := subst_tm RoundTrip.section_precomposition_round_trip_triangle restriction_args.
Local Definition join_args := subs [P; M; R; tm m; tm computed_evaluation; tm nested; tm e; pf first; pf second;
  tm Product.p; pf computed_triangle; pf nested_triangle; pf s; first_comparison; second_comparison].

Definition dependent_product_evaluation_round_trip := pf (thn cell first second).
Definition dependent_product_evaluation_round_trip_triangle :=
  subst_tm Compose.section_evaluation_comparison_compose join_args.

Local Lemma lift_args_ok : ok_sub K bare_kernel L lift_args extension_sections_signature.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma comparison_args_ok :
  ok_sub K bare_kernel L Product.comparison_args GroupoidPullback.groupoid_span_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma evaluate_args_ok : ok_sub K bare_kernel L evaluate_args dependent_product_evaluation_context.
Proof.
  apply ok_snoc; [|exact (snd dependent_product_lift_ok)].
  apply ok_snoc; [|exact (fst dependent_product_lift_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Definition section_args :=
  subs (Row 0 7 ++ [dependent_product_lift; dependent_product_lift_over]).
Local Lemma section_args_ok : ok_sub K bare_kernel L section_args ExtensionSectionMaps.section_map_context.
Proof.
  apply ok_snoc; [|exact (snd dependent_product_lift_ok)].
  apply ok_snoc; [|exact (fst dependent_product_lift_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma section_evaluation_ok :
  let G := ExtensionSectionMaps.section_map_context in
  let eval := SectionConeReconstruction.section_action_evaluation in
  let C := SectionExtensionAction.source in
  let c := SectionExtensionAction.first in
  (ok_tm K bare_kernel G eval (hom C M) *
   ok_tm K bare_kernel G SectionConeReconstruction.section_action_triangle
     (eqv (hom C R) (comp C M eval R (v 4)) c))%type.
Proof. split; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Local Lemma pre_args_ok : ok_sub K bare_kernel L pre_args Pre.section_evaluation_precompose_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ lift_args_ok eq_refl _ _ section_lift_evaluation_over_family_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ lift_args_ok eq_refl _ _ section_lift_evaluation_round_trip_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ section_args_ok eq_refl _ _ (snd section_evaluation_ok))].
  apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ section_args_ok eq_refl _ _ (fst section_evaluation_ok))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma restriction_args_ok :
  ok_sub K bare_kernel L restriction_args RoundTrip.section_precomposition_round_trip_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ comparison_args_ok eq_refl _ _
      (CommaPullbackFamilyRoundTrips.comma_pullback_family_round_trip_ok false))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ comparison_args_ok eq_refl _ _
      pullback_round_trip_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Local Lemma reversed_restriction_path_ok (reverse : bool) :
  let a := if reverse then turn cell Pre.moved else Pre.moved in
  ok_tm K bare_kernel Pre.section_evaluation_precompose_context (pf a) (eq_ty a).
Proof. destruct reverse; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Lemma reverse_args_ok :
  ok_sub K bare_kernel L reverse_args Reverse.section_evaluation_comparison_reverse_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ pre_args_ok eq_refl _ _ Pre.section_evaluation_precompose_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ evaluate_args_ok eq_refl _ _ (snd dependent_product_evaluation_ok))].
  do 2 (apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity]).
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ pre_args_ok eq_refl _ _ (reversed_restriction_path_ok false))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Local Lemma join_args_ok : ok_sub K bare_kernel L join_args Compose.section_evaluation_comparison_compose_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _
    RoundTrip.section_precomposition_round_trip_triangle_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ reverse_args_ok eq_refl _ _
    Reverse.section_evaluation_comparison_reverse_ok)].
  do 2 (apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity]).
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ evaluate_args_ok eq_refl _ _ (snd dependent_product_evaluation_ok))].
  apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _
    RoundTrip.section_precomposition_round_trip_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ pre_args_ok eq_refl _ _
    (reversed_restriction_path_ok true))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Theorem dependent_product_evaluation_round_trip_triangle_ok :
  ok_tm K bare_kernel L dependent_product_evaluation_round_trip_triangle
    (eqv (eq_ty computed_triangle) (pf computed_triangle)
      (pf (thn cell (post_ cell (thn cell first second) m) s))).
Proof. exact (tm_subst K bare_kernel _ _ _ join_args_ok eq_refl _ _ Compose.section_evaluation_comparison_compose_ok). Qed.
Print Assumptions dependent_product_evaluation_round_trip_triangle_ok.

Local Definition path_context :=
  let H := ob (K := K) 0 1 in
  ctx_of [star; star; H; H; H; eqv H (v 2) (v 3); eqv H (v 3) (v 4)].
Local Definition path_join :=
  pf (thn cell (eqn (v 0) (v 1) (v 2) (v 3) (v 5)) (eqn (v 0) (v 1) (v 3) (v 4) (v 6))).
Local Lemma path_join_ok : ok_tm K bare_kernel path_context path_join (eqv (ob 0 1) (v 2) (v 4)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem dependent_product_evaluation_round_trip_ok :
  ok_tm K bare_kernel L dependent_product_evaluation_round_trip
    (eqv (hom P M) (tm computed_evaluation) (tm e)).
Proof.
  assert (args : ok_sub K bare_kernel L
    (subs [P; M; tm computed_evaluation; tm nested; tm e; pf first; pf second]) path_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _
      RoundTrip.section_precomposition_round_trip_ok)].
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ pre_args_ok eq_refl _ _
      (reversed_restriction_path_ok true))].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ path_join_ok).
Qed.
Print Assumptions dependent_product_evaluation_round_trip_ok.
