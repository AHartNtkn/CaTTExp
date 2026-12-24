(* A map over the fixed family base induces a map of section objects. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations
  Core.Structures Core.StructureNames Core.ExtensionSections Core.SectionLiftEvaluationBeta.
From CaTTExp Require Core.SectionConeReconstruction.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Local Definition B := v 0.
Local Definition R := v 1.
Local Definition u := v 2.
Local Definition M := v 3.
Local Definition m := mp M R (v 4).
Local Definition N := v 5.
Local Definition n := mp N R (v 6).
Local Definition h := mp M N (v 7).
Local Definition comparison := eqn M R (tm (cmp h n)) (tm m) (v 8).
Definition section_map_postcomposition_context :=
  ctx_of [star; star; ob 1 0; star; ob 3 1; star; ob 5 1; ob 3 5; eq_ty comparison].
Local Abbreviation G := section_map_postcomposition_context.

Local Definition source := extension_sections_object.
Local Definition target_args := subs [B; R; u; N; tm n].
Local Definition target := subst_tm extension_sections_object target_args.
Local Definition p_source := extension_sections_projection.
Local Definition p_target := subst_tm extension_sections_projection target_args.
Local Definition domain := section_evaluation_domain.
Local Definition e := mp domain M section_evaluation.
Local Definition e_over :=
  eqn domain R (tm (cmp e m)) section_evaluation_domain_projection section_evaluation_over_domain.
Local Definition new_eval := cmp e h.
Local Definition new_triangle := path cell (assoc cell e h n) [pre_ cell e comparison; e_over].
Local Definition lift_args := subs [B; R; u; N; tm n; source; p_source; tm new_eval; pf new_triangle].
Definition section_map_postcomposition := subst_tm extension_sections_lift lift_args.
Definition section_map_postcomposition_over := subst_tm extension_sections_lift_over_base lift_args.
Local Lemma lift_args_ok : ok_sub K bare_kernel G lift_args extension_sections_signature.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Theorem section_map_postcomposition_ok :
  (ok_tm K bare_kernel G section_map_postcomposition (hom source target) *
   ok_tm K bare_kernel G section_map_postcomposition_over
     (eqv (hom source B) p_source (comp source target section_map_postcomposition B p_target)))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ lift_args_ok eq_refl _ _ extension_sections_lift_ok).
  - exact (tm_subst K bare_kernel _ _ _ lift_args_ok eq_refl _ _ extension_sections_lift_over_base_ok).
Qed.
Print Assumptions section_map_postcomposition_ok.


Local Definition tests := subs [B; R; u; N; tm n; source; p_source;
  section_map_postcomposition; section_map_postcomposition_over].
Local Definition result := subst_tm SectionConeReconstruction.section_action_evaluation tests.
Local Definition result_triangle :=
  eqn domain R (comp domain N result R (tm n)) section_evaluation_domain_projection
    (subst_tm SectionConeReconstruction.section_action_triangle tests).
Definition section_map_postcomposition_evaluation :=
  subst_tm section_lift_evaluation_round_trip lift_args.
Definition section_map_postcomposition_evaluation_over :=
  subst_tm section_lift_evaluation_over_family lift_args.
Local Definition evaluation_comparison := eqn domain N (tm new_eval) result
  section_map_postcomposition_evaluation.
Theorem section_map_postcomposition_evaluation_ok :
  (ok_tm K bare_kernel G section_map_postcomposition_evaluation (eq_ty evaluation_comparison) *
   ok_tm K bare_kernel G section_map_postcomposition_evaluation_over
     (eqv (eq_ty new_triangle) (pf new_triangle)
       (pf (thn cell (post_ cell evaluation_comparison n) result_triangle))))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ lift_args_ok eq_refl _ _ section_lift_evaluation_round_trip_ok).
  - exact (tm_subst K bare_kernel _ _ _ lift_args_ok eq_refl _ _ section_lift_evaluation_over_family_ok).
Qed.
Print Assumptions section_map_postcomposition_evaluation_ok.
