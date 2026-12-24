(* Evaluate a path between section maps, transporting its test triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms
  Core.InductionEvery Core.ExtensionSections Core.ExtensionSectionMaps
  Core.SectionExtensionAction Core.SectionConeReconstruction.
From CaTTExp Require Import Core.SectionTestTriangleChange.
Import ListNotations.
Module Tests := ExtensionSectionMaps.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := section_map_context.
Local Definition W := v 5.
Local Definition S0 := v 0.
Local Definition R := v 1.
Local Definition M := v 3.
Local Definition J0 := extension_sections_object.
Local Definition P := SectionExtensionAction.source.
Local Definition m := mp M R (v 4).
Local Definition j := mp J0 S0 extension_sections_projection.
Local Definition h := mp W J0 (v 7).
Local Definition t := Tests.test_comparison.
Local Definition H := hom W J0.
Local Definition reflexive := same cell h.
Local Definition path_at y p := eqn W J0 (tm h) y p.
Local Definition transported a := thn cell t (post_ cell a j).
Local Definition eval_args (a : @eq_ K) := subs (Row 0 7 ++ [rhs a; pf (transported a)]).
Local Definition start := mp P M section_action_evaluation.
Local Definition evaluation a := mp P M (subst_tm section_action_evaluation (eval_args a)).
Local Definition B := hom P M.
Local Definition motive := eqv B (tm start) (tm (evaluation (path_at (v 9) (v 10)))).
Local Definition d := eqn P R (tm (cmp start m)) SectionExtensionAction.first section_action_triangle.
Local Definition d' a := eqn P R (tm (cmp (evaluation a) m)) SectionExtensionAction.first
  (subst_tm section_action_triangle (eval_args a)).
Definition section_map_path_evaluation_context := motive_ctx G H (tm h).

Local Definition unit_law :=
  let f := mp (v 0) (v 1) (v 3) in let p := mp (v 1) (v 2) (v 4) in
  let triangle := eqn (v 0) (v 2) (v 5) (tm (cmp f p)) (v 6) in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty triangle]
    (eq_ty triangle) (pf triangle) (pf (thn cell triangle (post_ cell (same cell f) p)))
    [W; J0; S0; tm h; tm j; lhs t; pf t].
Local Definition change_args := sub_extend (sub_extend (ids 9) (pf (transported reflexive))) unit_law.
Local Definition base := subst_tm section_test_triangle_evaluation_change change_args.
Local Definition base_cmp := subst_tm section_test_triangle_evaluation_change_over change_args.
Definition section_map_path_evaluation :=
  InductionEvery.J cell G H (tm h) motive (ids 9) base (v 9) (v 10).
Local Definition evaluated := eqn P M (tm start) (tm (evaluation (path_at (v 9) (v 10))))
  section_map_path_evaluation.
Local Definition family_comparison a := thn cell (turn cell (post_ cell a m)) d.
Local Definition family_motive :=
  eqv (eq_ty (d' (path_at (v 9) (v 10)))) (pf (family_comparison evaluated))
    (pf (d' (path_at (v 9) (v 10)))).
Local Definition reflex_evaluated := eqn P M (tm start) (tm (evaluation reflexive))
  (InductionEvery.J cell G H (tm h) motive (ids 9) base (tm h) (pf reflexive)).
Local Definition reflex_base := eqn P M (tm start) (tm (evaluation reflexive)) base.
Local Definition beta := J_comp cell G H (tm h) motive (ids 9) base.
Local Definition replace_beta :=
  let f := mp (v 0) (v 1) (v 3) in let g := mp (v 0) (v 1) (v 4) in
  let out := mp (v 1) (v 2) (v 5) in
  let a i := eqn (v 0) (v 1) (tm f) (tm g) (v i) in
  let triangle := eqn (v 0) (v 2) (tm (cmp f out)) (v 9) (v 10) in
  let moved i := thn cell (turn cell (post_ cell (a i) out)) triangle in
  FibData.under cell [star; star; star; ob 0 1; ob 0 1; ob 1 2; eq_ty (a 6); eq_ty (a 7);
    eqv (eq_ty (a 6)) (v 6) (v 7); ob 0 2; eq_ty triangle]
    (eq_ty (moved 6)) (pf (moved 6)) (pf (moved 7))
    [P; M; R; tm start; rhs reflex_evaluated; tm m; pf reflex_evaluated; base; beta; rhs d; pf d].
Local Definition family_base :=
  tr2 P R (lhs (d' reflexive)) (rhs d) (pf (family_comparison reflex_evaluated))
    (pf (family_comparison reflex_base)) (pf (d' reflexive)) replace_beta base_cmp.
Definition section_map_path_evaluation_over :=
  InductionEvery.J cell G H (tm h) family_motive (ids 9) family_base (v 9) (v 10).

Theorem section_map_path_evaluation_ok :
  ok_tm K bare_kernel section_map_path_evaluation_context section_map_path_evaluation (eq_ty evaluated).
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem section_map_path_evaluation_over_ok :
  ok_tm K bare_kernel section_map_path_evaluation_context section_map_path_evaluation_over family_motive.
Proof. refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_map_path_evaluation_ok.
Print Assumptions section_map_path_evaluation_over_ok.
