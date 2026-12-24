(* Evaluation respects a comparison between chosen test triangles. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms
  Core.SectionExtensionAction Core.SectionPrefixChange Core.SectionConeReconstruction Core.ExtensionSections Core.ExtensionSectionMaps.
Import ListNotations.
Module Tests := ExtensionSectionMaps.
Module Rec := SectionConeReconstruction.
Module Action := SectionExtensionAction.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition W := v 5.
Local Definition S0 := v 0.
Local Definition w := v 6.
Local Definition given := Tests.test_comparison.
Local Definition revised := eqn W S0 (lhs given) (rhs given) (v 9).
Definition section_test_triangle_change_context :=
  extend (extend section_map_context (eq_ty given)) (eqv (eq_ty given) (pf given) (pf revised)).
Local Abbreviation G := section_test_triangle_change_context.
Local Definition revise := sub_extend (ids 8) (pf revised).
Local Definition raw_revised := subst_tm Rec.raw_w revise.

Local Definition raw_comparison :=
  let H := ob (K := K) 0 1 in
  let p := eqn (v 0) (v 1) (v 2) (v 3) (v 6) in
  let q := eqn (v 0) (v 1) (v 3) (v 4) (v 7) in
  let r i := eqn (v 0) (v 1) (v 4) (v 5) (v i) in
  let composed i := thn cell p (thn cell q (r i)) in
  FibData.under cell [star; star; H; H; H; H; eq_ty p; eq_ty q; eq_ty (r 8); eq_ty (r 9);
    eqv (eq_ty (r 8)) (v 8) (v 9)] (eq_ty (composed 8)) (pf (composed 8)) (pf (composed 9))
    [W; S0; Rec.raw_w_nat; Rec.raw_w_identity; w; rhs given; Rec.raw_w_unchanged;
     pf (one_l cell (mp W S0 w)); pf given; pf revised; v 10].
Local Definition args := subs (Rec.src ++ Rec.tst ++ [(v 7); Rec.raw_w;
  section_evaluation; section_evaluation_over_domain; raw_revised; raw_comparison]).
Local Lemma args_ok : ok_sub K bare_kernel G args section_prefix_change_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Definition section_test_triangle_evaluation_change := subst_tm section_prefix_evaluation_change args.
Definition section_test_triangle_evaluation_change_over := subst_tm section_prefix_triangle_change args.
Local Definition a :=
  eqn Action.source (v 3) section_action_evaluation
    (subst_tm section_action_evaluation revise) section_test_triangle_evaluation_change.
Local Definition d := eqn Action.source (v 1)
  (tm (cmp (mp Action.source (v 3) section_action_evaluation) Rec.over_R))
  Action.first section_action_triangle.
Local Definition d' := eqn Action.source (v 1)
  (tm (cmp (mp Action.source (v 3) (rhs a)) Rec.over_R))
  Action.first (subst_tm section_action_triangle revise).

Theorem section_test_triangle_evaluation_change_ok :
  (ok_tm K bare_kernel G section_test_triangle_evaluation_change (eq_ty a) *
   ok_tm K bare_kernel G section_test_triangle_evaluation_change_over
     (eqv (eq_ty d') (pf (thn cell (turn cell (post_ cell a Rec.over_R)) d)) (pf d')))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ section_prefix_evaluation_change_ok).
  - exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ section_prefix_triangle_change_ok).
Qed.
Print Assumptions section_test_triangle_evaluation_change_ok.
