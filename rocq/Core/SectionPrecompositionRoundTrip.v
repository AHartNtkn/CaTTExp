(* Undo two restrictions along a composite compared to the identity,
   keeping its specified family triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
From CaTTExp Require Core.SectionEvaluationPrecompose.
From CaTTExp Require Core.SectionPrecompositionAssociativity Core.SectionPrecompositionComparison
  Core.SectionPrecompositionIdentity Core.SectionEvaluationComparisonCompose Core.SectionEvaluationComparisonReverse.
Import ListNotations.
Module Restrict := SectionEvaluationPrecompose.
Module Composed := SectionPrecompositionAssociativity.
Module Compare := SectionPrecompositionComparison.
Module Unit := SectionPrecompositionIdentity.
Module Compose := SectionEvaluationComparisonCompose.
Module Reverse := SectionEvaluationComparisonReverse.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation restrict := Restrict.pre_triangle.
Local Definition X := v 0.
Local Definition Y := v 1.
Local Definition M := v 2.
Local Definition R := v 3.
Local Definition f := mp X Y (v 4).
Local Definition g := mp Y X (v 5).
Local Definition e := mp X M (v 6).
Local Definition m := mp M R (v 7).
Local Definition pX := mp X R (v 8).
Local Definition pY := mp Y R (v 9).
Local Definition gamma := eqn X R (tm pX) (tm (cmp f pY)) (v 10).
Local Definition delta := eqn Y R (tm pY) (tm (cmp g pX)) (v 11).
Local Definition d := eqn X R (tm (cmp e m)) (tm pX) (v 12).
Local Definition theta := eqn X X (tm (cmp f g)) (tm (id_ X)) (v 13).
Local Definition front := path cell (assoc cell f g pX) [pre_ cell f (turn cell delta); turn cell gamma].
Local Definition back := turn cell (one_l cell pX).
Local Definition projected := post_ cell theta pX.
Local Definition projected_path := thn cell front back.
Definition section_precomposition_round_trip_context :=
  ctx_of [star; star; star; star; ob 0 1; ob 1 0; ob 0 2; ob 2 3; ob 0 3; ob 1 3;
    eq_ty gamma; eq_ty delta; eq_ty d; eq_ty theta;
    eqv (eq_ty projected) (pf projected) (pf projected_path)].
Local Definition r := restrict g m e d delta.
Local Definition nested := restrict f m (cmp g e) r gamma.
Local Definition single := restrict (cmp f g) m e d (turn cell front).
Local Definition after_identity := restrict (id_ X) m e d back.
Local Definition first := turn cell (assoc cell f g e).
Local Definition second := post_ cell theta e.
Local Definition third := one_l cell e.

Local Definition assoc_comparison := subst_tm (Composed.section_precomposition_associativity_at true)
  (subs [X; Y; X; M; R; tm f; tm g; tm e; tm m; tm pX; tm pY; tm pX; pf gamma; pf delta; pf d]).
Local Definition first_comparison := subst_tm Reverse.section_evaluation_comparison_reverse
  (subs [X; M; R; tm m; rhs first; lhs first; pf (assoc cell f g e); tm pX;
    pf single; pf nested; assoc_comparison]).
Local Definition double_turn :=
  let H := ob (K := K) 0 1 in
  let a := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in let b := eqn (v 0) (v 1) (v 3) (v 5) (v 6) in
  let C := [star; star; H; H; eq_ty a; H; eq_ty b] in
  FibData.under cell C (eq_ty (thn cell a b)) (pf (thn cell a b))
    (pf (thn cell (turn cell (turn cell a)) b))
    [X; R; lhs front; rhs front; pf front; rhs back; pf back].
Local Definition doubled_comparison := tr2 X R (lhs projected) (rhs projected)
  (pf projected) (pf projected_path) (pf (thn cell (turn cell (turn cell front)) back))
  (v 14) double_turn.
Local Definition second_comparison := subst_tm Compare.section_precomposition_comparison
  (subs [X; X; M; R; lhs theta; rhs theta; pf theta; tm pX; tm pX; tm m; tm e; pf d;
    pf (turn cell front); pf back; doubled_comparison]).
Local Definition third_comparison := subst_tm Unit.section_precomposition_identity
  (subs [X; M; R; tm e; tm m; tm pX; pf d]).
Local Definition join_triangles a b A B C s t := subst_tm Compose.section_evaluation_comparison_compose
  (subs [X; M; R; tm m; lhs a; rhs a; rhs b; pf a; pf b; tm pX; pf A; pf B; pf C; s; t]).
Local Definition first_second := thn cell first second.
Local Definition part := join_triangles first second nested single after_identity first_comparison second_comparison.
Definition section_precomposition_round_trip := pf (thn cell first_second third).
Definition section_precomposition_round_trip_triangle :=
  join_triangles first_second third nested after_identity d part third_comparison.
Theorem section_precomposition_round_trip_ok :
  ok_tm K bare_kernel section_precomposition_round_trip_context section_precomposition_round_trip
    (eqv (hom X M) (tm (cmp f (cmp g e))) (tm e)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem section_precomposition_round_trip_triangle_ok :
  ok_tm K bare_kernel section_precomposition_round_trip_context section_precomposition_round_trip_triangle
    (eqv (eq_ty nested) (pf nested)
      (pf (thn cell (post_ cell (thn cell first_second third) m) d))).
Proof. refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_precomposition_round_trip_ok.
Print Assumptions section_precomposition_round_trip_triangle_ok.
