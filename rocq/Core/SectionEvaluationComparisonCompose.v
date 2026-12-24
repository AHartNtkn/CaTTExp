(* Compose two forward comparisons of evaluations and their triangles. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
From CaTTExp Require Import Core.SectionEvaluationTriangles.
Import ListNotations.
Module Tri := SectionEvaluationTriangles.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition old := thn cell (post_ cell Tri.q Tri.m) Tri.k.
Local Definition equality := eqv (eq_ty Tri.e) (pf Tri.e) (pf old).
Definition section_evaluation_comparison_compose_context :=
  extend (Brep.take 14 section_evaluation_triangles_context) equality.
Local Definition flip_law :=
  let H := ob (K := K) 0 1 in
  let p := eqn (v 0) (v 1) (v 2) (v 3) (v 5) in
  let k := eqn (v 0) (v 1) (v 3) (v 4) (v 6) in
  let e := eqn (v 0) (v 1) (v 2) (v 4) (v 7) in
  let move t := thn cell (turn cell p) t in
  let interim := move (thn cell p k) in
  let change_ctx := [star; star; H; H; H; eq_ty p; eq_ty e; eq_ty e;
    eqv (eq_ty e) (v 6) (v 7)] in
  let same_type i := eqn (v 0) (v 1) (v 2) (v 4) (v i) in
  let change i := move (same_type i) in
  let congr := FibData.under cell change_ctx (eq_ty k) (pf (change 6)) (pf (change 7))
    [v 0; v 1; v 2; v 3; v 4; v 5; v 7; pf (thn cell p k); v 8] in
  let cancel := FibData.under cell [star; star; H; H; H; eq_ty p; eq_ty k]
    (eq_ty k) (pf interim) (pf k) (Row 0 7) in
  subst_tm (tr2 (v 0) (v 1) (lhs k) (rhs k) (pf (move e)) (pf interim) (pf k) congr cancel)
    (subs [v 0; v 2; lhs Tri.e; lhs Tri.k; rhs Tri.e; pf Tri.qa; pf Tri.k; pf Tri.e; v 14]).
Definition section_evaluation_comparison_compose :=
  subst_tm section_evaluation_triangles (sub_extend (ids 14) flip_law).
Theorem section_evaluation_comparison_compose_ok :
  ok_tm K bare_kernel section_evaluation_comparison_compose_context section_evaluation_comparison_compose
    section_evaluation_triangles_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_evaluation_comparison_compose_ok.
