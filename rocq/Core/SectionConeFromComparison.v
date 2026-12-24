(* A forward comparison of evaluations and triangles induces a
   comparison of section lifts over their unchanged test map. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms
  Core.ExtensionSections Core.SectionConeEvaluationPath Core.SectionConeProjection.
From CaTTExp Require Core.SectionEvaluationComparisonCompose.
Import ListNotations.
Module Cone := SectionConeEvaluationPath.

Module Compose := SectionEvaluationComparisonCompose.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Local Definition b := eqn Cone.domain Cone.R (lhs (Cone.project Cone.alpha)) Cone.projection (v 8).
Local Definition b' := eqn Cone.domain Cone.R (rhs (Cone.project Cone.alpha)) Cone.projection (v 11).
Local Definition forward := eqv (eq_ty b) (pf b) (pf (thn cell (Cone.project Cone.alpha) b')).
Definition section_cone_from_comparison_context := extend (extend section_evaluation_path_context (eq_ty b')) forward.
Local Definition flip_args := subs [Cone.domain; Cone.M; Cone.R; tm Cone.m; tm Cone.e0; tm Cone.e0; tm Cone.e1;
  pf (same cell Cone.e0); pf Cone.alpha; Cone.projection; v 8; v 8; v 11; v 0; v 12].
Local Definition comparison := subst_tm Compose.flip_law flip_args.
Local Definition args := sub_extend (ids 12) comparison.

Local Lemma comparison_ok :
  ok_tm K bare_kernel section_cone_from_comparison_context comparison
    (eqv (eq_ty b') (pf (Cone.paste Cone.alpha)) (pf b')).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma args_ok : ok_sub K bare_kernel section_cone_from_comparison_context args section_cone_path_context.
Proof.
  apply ok_snoc; [|exact comparison_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Definition section_cone_from_comparison := subst_tm section_cone_path args.
Definition section_cone_from_comparison_over := subst_tm section_cone_projection args.
Theorem section_cone_from_comparison_ok :
  ok_tm K bare_kernel section_cone_from_comparison_context section_cone_from_comparison
    (eqv (hom (v 5) extension_sections_object) extension_sections_lift Cone.final_lift).
Proof. exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ section_cone_path_ok). Qed.
Theorem section_cone_from_comparison_over_ok :
  ok_tm K bare_kernel section_cone_from_comparison_context section_cone_from_comparison_over
    (subst_ty section_cone_projection_type args).
Proof. exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ section_cone_projection_ok). Qed.
Print Assumptions section_cone_from_comparison_ok.
Print Assumptions section_cone_from_comparison_over_ok.
