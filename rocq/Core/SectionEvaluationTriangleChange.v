(* Change just the two triangles in a restriction computation. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.SectionEvaluationPrecompose.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation evaluate := SectionEvaluationPrecompose.pre_triangle.
Local Definition X := v 0.
Local Definition Y := v 1.
Local Definition M := v 2.
Local Definition R := v 3.
Local Definition g := mp X Y (v 4).
Local Definition e := mp Y M (v 5).
Local Definition m := mp M R (v 6).
Local Definition xR := mp X R (v 7).
Local Definition yR := mp Y R (v 8).
Local Definition d a := eqn Y R (tm (cmp e m)) (tm yR) (v a).
Local Definition q a := eqn X R (tm xR) (tm (cmp g yR)) (v a).
Definition section_evaluation_triangle_change_context :=
  ctx_of [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 0 3; ob 1 3;
    eq_ty (d 9); eq_ty (d 10); eq_ty (q 11); eq_ty (q 12);
    eqv (eq_ty (d 9)) (v 9) (v 10); eqv (eq_ty (q 11)) (v 11) (v 12)].
Local Definition before := evaluate g m e (d 9) (q 11).
Local Definition after := evaluate g m e (d 10) (q 12).
Definition section_evaluation_triangle_change_type := eqv (eq_ty before) (pf before) (pf after).
Definition section_evaluation_triangle_change :=
  coh_ cell section_evaluation_triangle_change_context section_evaluation_triangle_change_type (ids 15).
Theorem section_evaluation_triangle_change_ok :
  ok_tm K bare_kernel section_evaluation_triangle_change_context section_evaluation_triangle_change
    section_evaluation_triangle_change_type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_evaluation_triangle_change_ok.
