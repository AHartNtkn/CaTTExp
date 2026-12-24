(* Transposing the evaluation of a section over the pullback recovers
   the given section and its specified triangle over the test map. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.Structures
  Core.StructureNames Core.Desc Core.DependentProductPullback Core.PointMorphisms
  Core.ExtensionSections Core.SectionConeReconstruction Core.SectionMapProjection
  Core.CommaRoundTripProjection Core.GroupoidPullback Core.ProjectedPathJoin.
From CaTTExp Require Core.CommaPullbackFamilyRoundTrips Core.SectionPrecompositionRoundTrip
  Core.SectionConeFromComparison.
Import ListNotations.
Module Product := DependentProductPullback.
Module RoundTrip := SectionPrecompositionRoundTrip.
Module Lift := SectionConeFromComparison.
Module Rec := SectionConeReconstruction.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := dependent_product_evaluation_context.
Local Abbreviation C := Product.C.
Local Abbreviation P := Product.P.
Local Abbreviation M := (v 3).
Local Abbreviation R := (v 1).
Local Abbreviation B := (v 0).
Local Abbreviation W := (v 5).
Local Abbreviation J := extension_sections_object.
Local Abbreviation m := Product.m_map.
Local Abbreviation z := Product.z.
Local Abbreviation q := Product.q.

Local Definition h := mp W J (v 9).
Local Definition j := mp J B extension_sections_projection.
Local Definition test_triangle := eqn W B (v 6) (tm (cmp h j)) (v 10).
Local Definition e := Product.new_evaluation.
Local Definition d := Product.new_triangle.
Local Definition evaluated := mp P M dependent_product_evaluation.
Local Definition eval_args := sub_extend (sub_extend (ids 9) dependent_product_evaluation)
  dependent_product_evaluation_over.
Local Definition computed := mp W J (subst_tm dependent_product_lift eval_args).
Local Definition computed_triangle := eqn W B (v 6) (tm (cmp computed j))
  (subst_tm dependent_product_lift_over eval_args).
Local Definition nested := cmp z evaluated.
Local Definition nested_triangle :=
  eqn C R (tm (cmp nested m)) (tm Product.c) (subst_tm Product.triangle eval_args).

Local Definition theta :=
  eqn C C (tm (cmp z q)) (tm (id_ C)) (subst_tm comma_round_trip Product.comparison_args).
Local Definition theta_over := subst_tm (CommaPullbackFamilyRoundTrips.comma_pullback_family_round_trip true) Product.comparison_args.
Local Definition restriction_args :=
  subs [C; P; M; R; tm z; tm q; tm e; tm m; tm Product.c; tm Product.p;
    pf Product.z_triangle; pf Product.q_triangle; pf d; pf theta; theta_over].
Local Definition evaluation_path := subst_tm RoundTrip.section_precomposition_round_trip restriction_args.
Local Definition evaluation_over := subst_tm RoundTrip.section_precomposition_round_trip_triangle restriction_args.
Local Definition cone_args :=
  subs (Row 0 7 ++ [tm nested; pf nested_triangle; tm e; evaluation_path; pf d; evaluation_over]).
Local Definition recovered_args := subs (Row 0 7 ++ [tm e; pf d]).
Local Definition recovered := mp W J (subst_tm extension_sections_lift recovered_args).
Local Definition recovered_triangle := eqn W B (v 6) (tm (cmp recovered j))
  (subst_tm extension_sections_lift_over_base recovered_args).
Local Definition first := eqn W J (tm computed) (tm recovered)
  (subst_tm Lift.section_cone_from_comparison cone_args).
Local Definition second := turn cell (eqn W J (tm h) (tm recovered)
  (subst_tm section_reconstruction_path Product.old_args)).
Local Definition first_over := subst_tm Lift.section_cone_from_comparison_over cone_args.
Local Definition second_over := subst_tm (section_map_projection true) Product.old_args.
Local Definition join_args :=
  subs [W; J; B; tm j; tm computed; tm recovered; tm h; pf first; pf second;
    v 6; pf (turn cell computed_triangle); pf recovered_triangle; pf test_triangle; first_over; second_over].

Definition dependent_product_lift_round_trip := pf (thn cell first second).
Definition dependent_product_lift_round_trip_triangle := subst_tm projected_path_join join_args.

Local Lemma comparison_args_ok :
  ok_sub K bare_kernel G Product.comparison_args groupoid_span_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma restriction_args_ok :
  ok_sub K bare_kernel G restriction_args RoundTrip.section_precomposition_round_trip_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ comparison_args_ok eq_refl _ _
      (CommaPullbackFamilyRoundTrips.comma_pullback_family_round_trip_ok true))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ comparison_args_ok eq_refl _ _
      comma_round_trip_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma cone_args_ok : ok_sub K bare_kernel G cone_args Lift.section_cone_from_comparison_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _
    RoundTrip.section_precomposition_round_trip_triangle_ok)].
  apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _
    RoundTrip.section_precomposition_round_trip_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma old_args_ok : ok_sub K bare_kernel G Product.old_args ExtensionSectionMaps.section_map_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Local Definition reversed_context :=
  let H := ob (K := K) 0 1 in ctx_of [star; star; H; H; eqv H (v 2) (v 3)].
Local Definition reversed := pf (turn cell (eqn (v 0) (v 1) (v 2) (v 3) (v 4))).
Local Lemma reversed_ok : ok_tm K bare_kernel reversed_context reversed (eqv (ob 0 1) (v 3) (v 2)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Lemma second_ok : ok_tm K bare_kernel G (pf second) (eq_ty second).
Proof.
  assert (args : ok_sub K bare_kernel G
    (subs [W; J; tm h; tm recovered; subst_tm section_reconstruction_path Product.old_args]) reversed_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ old_args_ok eq_refl _ _ section_reconstruction_path_ok)].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ reversed_ok).
Qed.

Local Lemma join_args_ok : ok_sub K bare_kernel G join_args projected_path_join_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ old_args_ok eq_refl _ _ (section_map_projection_ok true))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ Lift.section_cone_from_comparison_over_ok)].
  do 4 (apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity]).
  apply ok_snoc; [|exact second_ok].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ Lift.section_cone_from_comparison_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Theorem dependent_product_lift_round_trip_triangle_ok :
  let projected := post_ cell (thn cell first second) j in
  ok_tm K bare_kernel G dependent_product_lift_round_trip_triangle
    (eqv (eq_ty projected) (pf projected) (pf (thn cell (turn cell computed_triangle) test_triangle))).
Proof. exact (tm_subst K bare_kernel _ _ _ join_args_ok eq_refl _ _ projected_path_join_ok). Qed.
Print Assumptions dependent_product_lift_round_trip_triangle_ok.

Local Definition path_context :=
  let H := ob (K := K) 0 1 in
  ctx_of [star; star; H; H; H; eqv H (v 2) (v 3); eqv H (v 3) (v 4)].
Local Definition path_join :=
  pf (thn cell (eqn (v 0) (v 1) (v 2) (v 3) (v 5)) (eqn (v 0) (v 1) (v 3) (v 4) (v 6))).
Local Lemma path_join_ok : ok_tm K bare_kernel path_context path_join (eqv (ob 0 1) (v 2) (v 4)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem dependent_product_lift_round_trip_ok :
  ok_tm K bare_kernel G dependent_product_lift_round_trip (eqv (hom W J) (tm computed) (tm h)).
Proof.
  assert (args : ok_sub K bare_kernel G
    (subs [W; J; tm computed; tm recovered; tm h; pf first; pf second]) path_context).
  { apply ok_snoc; [|exact second_ok].
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ Lift.section_cone_from_comparison_ok)].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ path_join_ok).
Qed.
Print Assumptions dependent_product_lift_round_trip_ok.
