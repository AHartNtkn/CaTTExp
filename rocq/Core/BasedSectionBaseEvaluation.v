(* Evaluate the two composites around the based section square in the
   base sections, retaining the comparison over the fixed family base. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.StructureNames Core.Desc
  Core.BasedSectionAmbientEvaluation Core.DependentProductPullback Core.DependentProductEvaluationComparison.
From CaTTExp Require Core.BasedSectionObject.
From CaTTExp Require Import Core.BasedSectionAmbientTestComparison.
Import ListNotations.
Module Base := BasedSectionObject.
Module Ambient := BasedSectionAmbientEvaluation.
Module Labels := BasedSectionAmbientTestComparison.
Module Triangle := Labels.Triangle.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation G := Base.based_section_context.
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation F := based_section_ambient_domain.
Local Abbreviation B_R := Base.BR.
Local Abbreviation r := Base.r.

Local Definition common := [Ambient.S0; Ambient.R; Base.u; B_R; tm r; Ambient.D;
  based_section_ambient_projection; v 7; v 8].
Local Definition left := cmp Ambient.source Ambient.f.
Local Definition right := cmp Ambient.base Ambient.g.
Local Definition prefix := subs (common ++ [tm left; based_section_composite_test_triangle;
  tm right; pf Ambient.d; based_section_base_test_triangle]).
Local Definition args := sub_extend prefix based_section_ambient_test_comparison.
Local Lemma args_ok : ok_sub K bare_kernel G args dependent_product_evaluation_comparison_context.
Proof.
  assert (wf : ok_ctx K bare_kernel G).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 70)
      (check_premises_sound K bare_kernel 70)); vm_compute; reflexivity. }
  pose proof (good_ends G wf Ambient.d Labels.square_ok) as ends.
  apply ok_snoc; [|exact based_section_ambient_test_comparison_ok].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ Labels.args_ok eq_refl _ _ Triangle.right_triangle_ok)].
  apply ok_snoc; [|exact Labels.square_ok].
  apply ok_snoc; [|exact (snd (snd ends))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ Labels.args_ok eq_refl _ _ Triangle.left_triangle_ok)].
  apply ok_snoc; [|exact (snd (fst ends))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 85)
    (check_premises_sound K bare_kernel 85)); vm_compute; reflexivity.
Qed.
Local Definition evaluate w law := subst_tm dependent_product_evaluation (subs (common ++ [tm w; law])).
Local Definition projection := p_up (@structure Empty_set) Ambient.R Ambient.S0 Base.u Ambient.D
  based_section_ambient_projection.
Local Definition triangle w law :=
  eqn F Ambient.R (comp F B_R (evaluate w law) Ambient.R (tm r)) projection
    (subst_tm dependent_product_evaluation_over (subs (common ++ [tm w; law]))).
Definition based_section_base_evaluation_before := evaluate left based_section_composite_test_triangle.
Definition based_section_base_evaluation_after := evaluate right based_section_base_test_triangle.
Definition based_section_base_evaluation_comparison :=
  subst_tm dependent_product_evaluation_comparison args.
Definition based_section_base_evaluation_comparison_over :=
  subst_tm dependent_product_evaluation_comparison_over args.
Local Definition comparison := eqn F B_R based_section_base_evaluation_before
  based_section_base_evaluation_after based_section_base_evaluation_comparison.
Local Definition before := triangle left based_section_composite_test_triangle.
Local Definition after := triangle right based_section_base_test_triangle.
Theorem based_section_base_evaluation_comparison_ok :
  ok_tm K bare_kernel G based_section_base_evaluation_comparison (eq_ty comparison).
Proof.
  exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ dependent_product_evaluation_comparison_ok).
Qed.
Theorem based_section_base_evaluation_comparison_over_ok :
  ok_tm K bare_kernel G based_section_base_evaluation_comparison_over
    (eqv (eq_ty before) (pf before) (pf (thn cell (post_ cell comparison r) after))).
Proof.
  exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ dependent_product_evaluation_comparison_over_ok).
Qed.
Print Assumptions based_section_base_evaluation_comparison_ok.
Print Assumptions based_section_base_evaluation_comparison_over_ok.
