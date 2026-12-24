(* Compare evaluations in the ordinary pullback formulation with the
   given compatibility of the test triangles. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms
  Core.ExtensionSections Core.DependentProductPullback Core.SectionEvaluationPrecompose.
From CaTTExp Require Import Core.SectionMapPairComparison.
Import ListNotations.
Module Product := DependentProductPullback.
Module Pre := SectionEvaluationPrecompose.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := dependent_product_evaluation_context.
Local Definition W := v 5.
Local Definition S0 := v 0.
Local Definition R := v 1.
Local Definition M := v 3.
Local Definition P := Product.P.
Local Definition C := Product.C.
Local Definition m := Product.m_map.
Local Definition J := extension_sections_object.
Local Definition j := mp J S0 extension_sections_projection.
Local Definition h i := mp W J (v i).
Local Definition a := eqn W J (tm (h 9)) (tm (h 11)) (v 12).
Local Definition t i k := eqn W S0 (v 6) (tm (cmp (h i) j)) (v k).
Local Definition transported := thn cell (t 9 10) (post_ cell a j).
Definition dependent_product_evaluation_comparison_context :=
  extend (extend (extend (extend G (hom W J)) (eq_ty a)) (eq_ty (t 11 13)))
    (eqv (eq_ty (t 11 13)) (pf transported) (v 13)).
Local Abbreviation K0 := dependent_product_evaluation_comparison_context.
Local Definition revise := subs (Row 0 9 ++ [v 11; v 13]).
Local Definition pair_args := subs (Row 0 7 ++ [v 9; v 10; v 11; v 12; v 13; v 14]).
Local Definition pair := eqn C M (tm Product.new_evaluation) (subst_tm (tm Product.new_evaluation) revise)
  (subst_tm section_map_pair_evaluation pair_args).
Local Definition pre_args := subs [P; C; M; R; tm Product.q; tm m; tm Product.p; tm Product.c;
  pf Product.q_triangle; lhs pair; rhs pair; pf Product.new_triangle;
  subst_tm (pf Product.new_triangle) revise; pf pair; subst_tm section_map_pair_evaluation_over pair_args].
Local Definition evaluation_cmp := pre_ cell Product.q pair.
Local Definition eval_after :=
  eqn P R (comp P M (subst_tm dependent_product_evaluation revise) R (v 4))
    (tm Product.p) (subst_tm dependent_product_evaluation_over revise).
Local Definition eval_before :=
  eqn P R (comp P M dependent_product_evaluation R (v 4)) (tm Product.p)
    dependent_product_evaluation_over.
Definition dependent_product_evaluation_comparison := pf evaluation_cmp.
Definition dependent_product_evaluation_comparison_over := subst_tm section_evaluation_precompose pre_args.

Local Lemma pair_args_ok : ok_sub K bare_kernel K0 pair_args section_map_pair_comparison_context.
Proof. apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. Qed.
Local Lemma pre_args_ok : ok_sub K bare_kernel K0 pre_args section_evaluation_precompose_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ pair_args_ok eq_refl _ _
    section_map_pair_evaluation_over_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ pair_args_ok eq_refl _ _
    section_map_pair_evaluation_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Theorem dependent_product_evaluation_comparison_over_ok :
  ok_tm K bare_kernel K0 dependent_product_evaluation_comparison_over
    (eqv (eq_ty eval_before) (pf eval_before) (pf (thn cell (post_ cell evaluation_cmp m) eval_after))).
Proof. exact (tm_subst K bare_kernel _ _ _ pre_args_ok eq_refl _ _ section_evaluation_precompose_ok). Qed.
Theorem dependent_product_evaluation_comparison_ok :
  ok_tm K bare_kernel K0 dependent_product_evaluation_comparison
    (eqv (hom P M) dependent_product_evaluation (subst_tm dependent_product_evaluation revise)).
Proof.
  assert (typing : ok_tm K bare_kernel section_evaluation_precompose_context
    (pf Pre.moved) (eq_ty Pre.moved)).
  { refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ pre_args_ok eq_refl _ _ typing).
Qed.
Print Assumptions dependent_product_evaluation_comparison_ok.
Print Assumptions dependent_product_evaluation_comparison_over_ok.
