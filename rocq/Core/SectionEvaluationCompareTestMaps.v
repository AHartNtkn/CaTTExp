(* Compare restrictions of a common evaluation through compatible
   paths of test maps, keeping the triangle over the fixed family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.SectionEvaluationPrecompose Core.SectionPrecompositionAssociativity
  Core.SectionPrecompositionComparison Core.SectionEvaluationComparisonCompose
  Core.SectionEvaluationComparisonReverse.
Import ListNotations.
Module Restrict := SectionEvaluationPrecompose.
Module Assoc := SectionPrecompositionAssociativity.
Module Compare := SectionPrecompositionComparison.
Module Compose := SectionEvaluationComparisonCompose.
Module Reverse := SectionEvaluationComparisonReverse.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation evaluate := Restrict.pre_triangle.
Local Abbreviation composite := Assoc.section_composite_triangle.

Local Definition X := v 0.
Local Definition Y := v 1.
Local Definition T := v 2.
Local Definition M := v 3.
Local Definition R := v 4.
Local Definition a := mp X T (v 5).
Local Definition b := mp X T (v 6).
Local Definition f := mp X Y (v 7).
Local Definition a' := mp Y T (v 8).
Local Definition b' := mp Y T (v 9).
Local Definition e := mp T M (v 10).
Local Definition m := mp M R (v 11).
Local Definition xR := mp X R (v 12).
Local Definition yR := mp Y R (v 13).
Local Definition tR := mp T R (v 14).
Local Definition d_a := eqn X R (tm xR) (tm (cmp a tR)) (v 15).
Local Definition d_b := eqn X R (tm xR) (tm (cmp b tR)) (v 16).
Local Definition d_f := eqn X R (tm xR) (tm (cmp f yR)) (v 17).
Local Definition d_a' := eqn Y R (tm yR) (tm (cmp a' tR)) (v 18).
Local Definition d_b' := eqn Y R (tm yR) (tm (cmp b' tR)) (v 19).
Local Definition d_e := eqn T R (tm (cmp e m)) (tm tR) (v 20).
Local Definition d_fb' := composite f b' tR d_f d_b'.
Local Definition theta := eqn X T (tm a) (tm b) (v 21).
Local Definition psi := eqn X T (tm (cmp f b')) (tm b) (v 22).
Local Definition theta' := eqn Y T (tm a') (tm b') (v 23).
Local Definition test_law p x y :=
  let plus := post_ cell p tR in eqv (eq_ty plus) (pf plus) (pf (thn cell (turn cell x) y)).
Definition section_evaluation_compare_tests_context :=
  ctx_of [star; star; star; star; star; ob 0 2; ob 0 2; ob 0 1; ob 1 2; ob 1 2; ob 2 3; ob 3 4;
    ob 0 4; ob 1 4; ob 2 4; eq_ty d_a; eq_ty d_b; eq_ty d_f; eq_ty d_a'; eq_ty d_b'; eq_ty d_e;
    eq_ty theta; eq_ty psi; eq_ty theta'; test_law theta d_a d_b; test_law psi d_fb' d_b; test_law theta' d_a' d_b'].
Local Abbreviation G := section_evaluation_compare_tests_context.

Local Definition initial := evaluate a m e d_e d_a.
Local Definition over_b := evaluate b m e d_e d_b.
Local Definition over_fb' := evaluate (cmp f b') m e d_e d_fb'.
Local Definition over_b' := evaluate b' m e d_e d_b'.
Local Definition over_a' := evaluate a' m e d_e d_a'.
Local Definition over_f_b' := evaluate f m (cmp b' e) over_b' d_f.
Local Definition last := evaluate f m (cmp a' e) over_a' d_f.

Local Definition first := post_ cell theta e.
Local Definition second := turn cell (post_ cell psi e).
Local Definition third := assoc cell f b' e.
Local Definition target := post_ cell theta' e.
Local Definition fourth := pre_ cell f (turn cell target).

Local Definition first_law :=
  subst_tm Compare.section_precomposition_comparison
    (subs [X; T; M; R; tm a; tm b; pf theta; tm xR; tm tR; tm m; tm e; pf d_e;
      pf d_a; pf d_b; v 24]).
Local Definition reverse_prefix := subs [X; M; R; tm m; rhs second; lhs second; pf (post_ cell psi e); tm xR; pf over_fb'; pf over_b].
Local Definition second_law :=
  subst_tm Reverse.section_evaluation_comparison_reverse (sub_extend reverse_prefix
    (subst_tm Compare.section_precomposition_comparison
      (subs [X; T; M; R; tm (cmp f b'); tm b; pf psi; tm xR; tm tR; tm m; tm e; pf d_e;
        pf d_fb'; pf d_b; v 25]))).
Local Definition third_law :=
  subst_tm (Assoc.section_precomposition_associativity_at true)
    (subs [X; Y; T; M; R; tm f; tm b'; tm e; tm m; tm xR; tm yR; tm tR; pf d_f; pf d_b'; pf d_e]).
Local Definition target_law :=
  subst_tm Compare.section_precomposition_comparison
    (subs [Y; T; M; R; tm a'; tm b'; pf theta'; tm yR; tm tR; tm m; tm e; pf d_e;
      pf d_a'; pf d_b'; v 26]).
Local Definition target_reverse :=
  subst_tm Reverse.section_evaluation_comparison_reverse
    (subs [Y; M; R; tm m; lhs target; rhs target; pf target; tm yR; pf over_a'; pf over_b'; target_law]).
Local Definition fourth_law :=
  subst_tm Restrict.section_evaluation_precompose
    (subs [X; Y; M; R; tm f; tm m; tm xR; tm yR; pf d_f; rhs target; lhs target;
      pf over_b'; pf over_a'; pf (turn cell target); target_reverse]).
Local Definition join (a b A B C : eq_ (K := K)) s t :=
  subst_tm Compose.section_evaluation_comparison_compose
    (subs [X; M; R; tm m; lhs a; rhs a; rhs b; pf a; pf b; tm xR; pf A; pf B; pf C; s; t]).
Local Definition head := thn cell first second.
Local Definition tail := thn cell third fourth.
Local Definition head_law := join first second initial over_b over_fb' first_law second_law.
Local Definition tail_law := join third fourth over_fb' over_f_b' last third_law fourth_law.
Local Definition path := thn cell head tail.
Definition section_evaluation_compare_tests := pf path.
Definition section_evaluation_compare_tests_type := eqv (hom X M) (lhs path) (rhs path).
Definition section_evaluation_compare_tests_triangle :=
  join head tail initial over_fb' last head_law tail_law.
Definition section_evaluation_compare_tests_triangle_type :=
  eqv (eq_ty initial) (pf initial) (pf (thn cell (post_ cell path m) last)).
Theorem section_evaluation_compare_tests_ok :
  ok_tm K bare_kernel G section_evaluation_compare_tests section_evaluation_compare_tests_type.
Proof. refine (snd (checks_sound K bare_kernel 95 _ _ _ _)); vm_compute; reflexivity. Qed.
Theorem section_evaluation_compare_tests_triangle_ok :
  ok_tm K bare_kernel G section_evaluation_compare_tests_triangle section_evaluation_compare_tests_triangle_type.
Proof. refine (snd (checks_sound K bare_kernel 100 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_evaluation_compare_tests_ok.
Print Assumptions section_evaluation_compare_tests_triangle_ok.
