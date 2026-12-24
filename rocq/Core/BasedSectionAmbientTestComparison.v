(* Apply the ordinary test-triangle comparison to the based section
   object's pullback square. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations
  Core.BasedSectionAmbientEvaluation Core.SectionMapPostcomposition Core.DependentProductPullback.
From CaTTExp Require Core.BasedSectionObject.
From CaTTExp Require Core.BasedSectionTestTriangles.
Import ListNotations.
Module Base := BasedSectionObject.
Module Ambient := BasedSectionAmbientEvaluation.
Module Triangle := BasedSectionTestTriangles.
Local Abbreviation K := (head Empty_set).
Local Abbreviation G := Base.based_section_context.
Local Abbreviation cell := (@rule Empty_set).

Local Definition args :=
  subs [Ambient.D; Ambient.X; Ambient.Y; Ambient.B; Ambient.S0; tm Ambient.source; tm Ambient.base;
    tm Ambient.f; tm Ambient.g; tm Ambient.pX; tm Ambient.pY; tm Ambient.b;
    pf Ambient.f_over; pf Ambient.g_over; pf Ambient.d].
Local Lemma square_ok : ok_tm K bare_kernel G (pf Ambient.d) (eq_ty Ambient.d).
Proof.
  apply (infer_sound K bare_kernel (check_premises K bare_kernel 70)
    (check_premises_sound K bare_kernel 70)); vm_compute; reflexivity.
Qed.
Local Lemma args_ok : ok_sub K bare_kernel G args Triangle.based_section_test_triangle_context.
Proof.
  apply ok_snoc; [|exact square_ok].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ Base.test_args_ok eq_refl _ _
    (snd dependent_product_lift_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ Base.post_args_ok eq_refl _ _
    (snd section_map_postcomposition_ok))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 70)
    (check_premises_sound K bare_kernel 70)); vm_compute; reflexivity.
Qed.
Definition based_section_composite_test_triangle :=
  subst_tm (pf Triangle.left_triangle) args.
Definition based_section_base_test_triangle :=
  subst_tm (pf Triangle.right_triangle) args.
Definition based_section_ambient_test_comparison :=
  subst_tm Triangle.based_section_test_triangle args.
Definition based_section_ambient_test_comparison_type :=
  let w := based_section_ambient_projection in
  let p := Ambient.pY in
  let left := eqn Ambient.D Ambient.S0 w (tm (cmp (cmp Ambient.source Ambient.f) p))
    based_section_composite_test_triangle in
  let right := eqn Ambient.D Ambient.S0 w (tm (cmp (cmp Ambient.base Ambient.g) p))
    based_section_base_test_triangle in
  eqv (eq_ty right) (pf (thn cell left (post_ cell Ambient.d p))) (pf right).
Theorem based_section_ambient_test_comparison_ok :
  ok_tm K bare_kernel G based_section_ambient_test_comparison based_section_ambient_test_comparison_type.
Proof.
  exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ Triangle.based_section_test_triangle_ok).
Qed.
Print Assumptions based_section_ambient_test_comparison_ok.
