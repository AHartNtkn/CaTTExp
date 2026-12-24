(* Paste the evaluation comparisons at the two tests with the
   comparison of their restrictions through a common evaluation. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.SectionEvaluationPrecompose Core.SectionEvaluationComparisonCompose
  Core.SectionEvaluationComparisonReverse.
From CaTTExp Require Import Core.SectionEvaluationTriangleChange.
Import ListNotations.
Module Restrict := SectionEvaluationPrecompose.
Module Compose := SectionEvaluationComparisonCompose.
Module Reverse := SectionEvaluationComparisonReverse.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation evaluate := Restrict.pre_triangle.

Local Definition X := v 0.
Local Definition Y := v 1.
Local Definition M := v 2.
Local Definition R := v 3.
Local Definition f := mp X Y (v 4).
Local Definition m := mp M R (v 5).
Local Definition xR := mp X R (v 6).
Local Definition yR := mp Y R (v 7).
Local Definition e0 := mp X M (v 8).
Local Definition a0 := mp X M (v 9).
Local Definition a1 := mp Y M (v 10).
Local Definition e1 := mp Y M (v 11).
Local Definition d_f p := eqn X R (tm xR) (tm (cmp f yR)) (v p).
Local Definition d0 p := eqn X R (tm (cmp e0 m)) (tm xR) (v p).
Local Definition d1 p := eqn Y R (tm (cmp e1 m)) (tm yR) (v p).
Local Definition t0 := eqn X R (tm (cmp a0 m)) (tm xR) (v 15).
Local Definition t1 := eqn Y R (tm (cmp a1 m)) (tm yR) (v 16).
Local Definition d0_displayed := d0 14.
Local Definition d1_displayed := d1 17.
Local Definition d0_usual := d0 18.
Local Definition d1_usual := d1 19.
Local Definition first := eqn X M (tm e0) (tm a0) (v 20).
Local Definition middle := eqn X M (tm a0) (tm (cmp f a1)) (v 21).
Local Definition insert_target := eqn Y M (tm e1) (tm a1) (v 22).
Local Definition last := pre_ cell f (turn cell insert_target).
Local Definition restricted_a := evaluate f m a1 t1 (d_f 12).
Local Definition displayed := evaluate f m e1 d1_displayed (d_f 12).
Local Definition usual := evaluate f m e1 d1_usual (d_f 13).
Local Definition law (a b p : eq_ (K := K)) :=
  eqv (eq_ty a) (pf a) (pf (thn cell (post_ cell p m) b)).
Definition section_evaluation_complete_test_context :=
  ctx_of [star; star; star; star; ob 0 1; ob 2 3; ob 0 3; ob 1 3; ob 0 2; ob 0 2; ob 1 2; ob 1 2;
    eq_ty (d_f 12); eq_ty (d_f 13); eq_ty d0_displayed; eq_ty t0; eq_ty t1; eq_ty d1_displayed;
    eq_ty d0_usual; eq_ty d1_usual; eq_ty first; eq_ty middle; eq_ty insert_target;
    law d0_displayed t0 first; law t0 restricted_a middle; law d1_displayed t1 insert_target;
    eqv (eq_ty d0_usual) (pf d0_usual) (pf d0_displayed);
    eqv (eq_ty d1_displayed) (pf d1_displayed) (pf d1_usual);
    eqv (eq_ty (d_f 12)) (pf (d_f 12)) (pf (d_f 13))].
Local Abbreviation G := section_evaluation_complete_test_context.
Local Definition inverse_target_law :=
  subst_tm Reverse.section_evaluation_comparison_reverse
    (subs [Y; M; R; tm m; tm e1; tm a1; pf insert_target; tm yR; pf d1_displayed; pf t1; v 25]).
Local Definition last_law :=
  subst_tm Restrict.section_evaluation_precompose
    (subs [X; Y; M; R; tm f; tm m; tm xR; tm yR; pf (d_f 12);
      tm a1; tm e1; pf t1; pf d1_displayed; pf (turn cell insert_target); inverse_target_law]).
Local Definition join (a b A B C : eq_ (K := K)) s t :=
  subst_tm Compose.section_evaluation_comparison_compose
    (subs [X; M; R; tm m; lhs a; rhs a; rhs b; pf a; pf b; tm xR; pf A; pf B; pf C; s; t]).
Local Definition head := thn cell first middle.
Local Definition head_law := join first middle d0_displayed t0 restricted_a (v 23) (v 24).
Local Definition comparison := thn cell head last.
Local Definition displayed_law := join head last d0_displayed restricted_a displayed head_law last_law.
Local Definition change_reading :=
  subst_tm section_evaluation_triangle_change
    (subs [X; Y; M; R; tm f; tm e1; tm m; tm xR; tm yR; pf d1_displayed; pf d1_usual;
      pf (d_f 12); pf (d_f 13); v 27; v 28]).
Local Definition result :=
  let H := ob 0 1 in
  let B := eqv H (v 2) (v 4) in let C := eqv H (v 3) (v 4) in
  let p := eqn (v 0) (v 1) (v 2) (v 3) (v 5) in
  let d := eqn (v 0) (v 1) (v 3) (v 4) (v 8) in
  let e := thn cell p d in
  FibData.under cell [star; star; H; H; H; eq_ty p; B; B; C; C;
    eqv B (v 6) (v 7); eqv B (v 7) (pf e); eqv C (v 8) (v 9)]
    B (v 6) (pf (thn cell p (eqn (v 0) (v 1) (v 3) (v 4) (v 9))))
    [X; R; lhs d0_usual; lhs usual; tm xR; pf (post_ cell comparison m);
     pf d0_usual; pf d0_displayed; pf displayed; pf usual; v 26; displayed_law; change_reading].

Definition section_evaluation_complete_test_comparison := pf comparison.
Definition section_evaluation_complete_test_comparison_type :=
  eqv (hom X M) (tm e0) (tm (cmp f e1)).
Definition section_evaluation_complete_test_triangle := result.
Definition section_evaluation_complete_test_triangle_type := law d0_usual usual comparison.
Theorem section_evaluation_complete_test_comparison_ok :
  ok_tm K bare_kernel G section_evaluation_complete_test_comparison section_evaluation_complete_test_comparison_type.
Proof. refine (snd (checks_sound K bare_kernel 95 _ _ _ _)); vm_compute; reflexivity. Qed.
Theorem section_evaluation_complete_test_triangle_ok :
  ok_tm K bare_kernel G section_evaluation_complete_test_triangle section_evaluation_complete_test_triangle_type.
Proof. refine (snd (checks_sound K bare_kernel 105 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_evaluation_complete_test_comparison_ok.
Print Assumptions section_evaluation_complete_test_triangle_ok.
