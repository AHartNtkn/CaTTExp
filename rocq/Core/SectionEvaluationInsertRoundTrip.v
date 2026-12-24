(* Insert a projection-compatible round trip between a section and
   its two restriction maps. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.SectionEvaluationPrecompose Core.SectionPrecompositionAssociativity
  Core.SectionPrecompositionRoundTrip Core.SectionEvaluationComparisonCompose
  Core.SectionEvaluationComparisonReverse.
Import ListNotations.
Module Restrict := SectionEvaluationPrecompose.
Module Assoc := SectionPrecompositionAssociativity.
Module Round := SectionPrecompositionRoundTrip.
Module Compose := SectionEvaluationComparisonCompose.
Module Reverse := SectionEvaluationComparisonReverse.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation evaluate := Restrict.pre_triangle.
Local Abbreviation composite := Assoc.section_composite_triangle.
Local Definition X := v 0.
Local Definition C := v 1.
Local Definition D := v 2.
Local Definition T := v 3.
Local Definition M := v 4.
Local Definition R := v 5.
Local Definition q := mp X C (v 6).
Local Definition h := mp C D (v 7).
Local Definition i := mp D T (v 8).
Local Definition p := mp T D (v 9).
Local Definition e := mp D M (v 10).
Local Definition m := mp M R (v 11).
Local Definition xR := mp X R (v 12).
Local Definition cR := mp C R (v 13).
Local Definition dR := mp D R (v 14).
Local Definition tR := mp T R (v 15).
Local Definition d_q := eqn X R (tm xR) (tm (cmp q cR)) (v 16).
Local Definition d_h := eqn C R (tm cR) (tm (cmp h dR)) (v 17).
Local Definition d_i := eqn D R (tm dR) (tm (cmp i tR)) (v 18).
Local Definition d_p := eqn T R (tm tR) (tm (cmp p dR)) (v 19).
Local Definition d_e := eqn D R (tm (cmp e m)) (tm dR) (v 20).
Local Definition round := eqn D D (tm (cmp i p)) (tm (id_ D)) (v 21).
Local Definition round_projection := post_ cell round dR.
Local Definition round_front := path cell (assoc cell i p dR) [pre_ cell i (turn cell d_p); turn cell d_i].
Local Definition round_back := turn cell (one_l cell dR).
Definition section_evaluation_insert_context :=
  ctx_of [star; star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 2; ob 2 4; ob 4 5;
    ob 0 5; ob 1 5; ob 2 5; ob 3 5; eq_ty d_q; eq_ty d_h; eq_ty d_i; eq_ty d_p; eq_ty d_e;
    eq_ty round; eqv (eq_ty round_projection) (pf round_projection) (pf (thn cell round_front round_back))].
Local Abbreviation G := section_evaluation_insert_context.
Local Definition midpoint := cmp q h.
Local Definition midpoint_label := composite q h dR d_q d_h.
Local Definition rebased := cmp midpoint i.
Local Definition rebased_label := composite midpoint i tR midpoint_label d_i.
Local Definition evaluation_on_pullback := cmp p e.
Local Definition evaluation_on_pullback_triangle := evaluate p m e d_e d_p.
Local Definition with_round_trip := cmp i evaluation_on_pullback.
Local Definition with_round_trip_triangle :=
  evaluate i m evaluation_on_pullback evaluation_on_pullback_triangle d_i.
Local Definition initial := evaluate rebased m evaluation_on_pullback evaluation_on_pullback_triangle rebased_label.
Local Definition after_first := evaluate midpoint m with_round_trip with_round_trip_triangle midpoint_label.
Local Definition after_second := evaluate midpoint m e d_e midpoint_label.
Local Definition last := evaluate q m (cmp h e) (evaluate h m e d_e d_h) d_q.
Local Definition first := assoc cell midpoint i evaluation_on_pullback.
Local Definition round_trip_args :=
  subs [D; T; M; R; tm i; tm p; tm e; tm m; tm dR; tm tR; pf d_i; pf d_p; pf d_e; pf round; v 22].
Local Definition round_trip_evaluation :=
  eqn D M (tm with_round_trip) (tm e) (subst_tm Round.section_precomposition_round_trip round_trip_args).
Local Definition second := pre_ cell midpoint round_trip_evaluation.
Local Definition third := assoc cell q h e.

Local Definition first_law :=
  subst_tm (Assoc.section_precomposition_associativity_at true)
    (subs [X; D; T; M; R; tm midpoint; tm i; tm evaluation_on_pullback; tm m;
      tm xR; tm dR; tm tR; pf midpoint_label; pf d_i; pf evaluation_on_pullback_triangle]).
Local Definition second_law :=
  subst_tm Restrict.section_evaluation_precompose
    (subs [X; D; M; R; tm midpoint; tm m; tm xR; tm dR; pf midpoint_label;
      tm with_round_trip; tm e; pf with_round_trip_triangle; pf d_e; pf round_trip_evaluation;
      subst_tm Round.section_precomposition_round_trip_triangle round_trip_args]).
Local Definition third_law :=
  subst_tm (Assoc.section_precomposition_associativity_at true)
    (subs [X; C; D; M; R; tm q; tm h; tm e; tm m; tm xR; tm cR; tm dR; pf d_q; pf d_h; pf d_e]).
Local Definition join (a b A B C : eq_ (K := K)) s t :=
  subst_tm Compose.section_evaluation_comparison_compose
    (subs [X; M; R; tm m; lhs a; rhs a; rhs b; pf a; pf b; tm xR; pf A; pf B; pf C; s; t]).
Local Definition first_second := thn cell first second.
Local Definition first_second_law :=
  join first second initial after_first after_second first_law second_law.
Local Definition forward := thn cell first_second third.
Local Definition forward_law :=
  join first_second third initial after_second last first_second_law third_law.

Definition section_evaluation_insert_path := pf (turn cell forward).
Definition section_evaluation_insert_path_type := eqv (hom X M) (rhs forward) (lhs forward).
Definition section_evaluation_insert_triangle :=
  subst_tm Reverse.section_evaluation_comparison_reverse
    (subs [X; M; R; tm m; lhs forward; rhs forward; pf forward; tm xR; pf initial; pf last; forward_law]).
Definition section_evaluation_insert_triangle_type :=
  eqv (eq_ty last) (pf last) (pf (thn cell (post_ cell (turn cell forward) m) initial)).
Theorem section_evaluation_insert_path_ok :
  ok_tm K bare_kernel G section_evaluation_insert_path section_evaluation_insert_path_type.
Proof. refine (snd (checks_sound K bare_kernel 95 _ _ _ _)); vm_compute; reflexivity. Qed.
Theorem section_evaluation_insert_triangle_ok :
  ok_tm K bare_kernel G section_evaluation_insert_triangle section_evaluation_insert_triangle_type.
Proof. refine (snd (checks_sound K bare_kernel 100 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_evaluation_insert_path_ok.
Print Assumptions section_evaluation_insert_triangle_ok.
