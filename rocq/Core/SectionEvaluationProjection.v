(* Project the section-lift path induced by changing the evaluation. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.ContractInduction Core.InductionEvery Core.Cells Core.CellsTyped
  Core.FibData Core.Subst Core.Equations Core.ExtensionSections Core.PullbackCompositionBoundary.
From CaTTExp Require Import Core.SectionConeEvaluationPath Core.SectionTriangleProjection.
Import ListNotations.
Module Cone := SectionConeEvaluationPath.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation P := extension_sections_signature.
Local Abbreviation G := section_evaluation_path_context.
Local Abbreviation W := (v 5).
Local Abbreviation J := extension_sections_object.
Local Definition B := v 0.
Local Definition proj := mp J B extension_sections_projection.
Local Definition lift0 := mp W J extension_sections_lift.
Local Definition lift1 := mp W J (Cone.lift_with (v 9) Cone.move).
Local Definition beta0 := eqn W B (v 6) (tm (cmp lift0 proj)) extension_sections_lift_over_base.
Local Definition beta1 := eqn W B (v 6) (tm (cmp lift1 proj))
  (subst_tm extension_sections_lift_over_base
    (sub_extend (sub_extend (ids 7) (v 9)) Cone.move)).
Local Definition moved := post_ cell (eqn W J (tm lift0) (tm lift1) section_evaluation_path) proj.
Local Definition motive := eqv (eq_ty moved) (pf moved)
  (pf (thn cell (turn cell beta0) beta1)).

Module Normalize.
Local Definition f := mp (v 0) (v 1) (v 3).
Local Definition g := mp (v 0) (v 1) (v 4).
Local Definition j := mp (v 1) (v 2) (v 5).
Local Definition x := eqn (v 0) (v 1) (tm f) (tm g) (v 7).
Local Definition y := eqn (v 0) (v 1) (tm f) (tm g) (v 8).
Local Definition b := eqn (v 0) (v 2) (v 6) (tm (cmp f j)) (v 9).
Local Definition c := eqn (v 0) (v 2) (v 6) (tm (cmp g j)) (v 10).
Local Definition t := post_ cell x j.
Local Definition u := post_ cell y j.
Local Definition target := thn cell (turn cell b) c.
Definition context :=
  ctx_of [star; star; star; ob 0 1; ob 0 1; ob 1 2; ob 0 2;
    eq_ty x; eq_ty y; eq_ty b; eq_ty c;
    eqv (eq_ty x) (pf x) (pf y); eqv (eq_ty u) (pf u) (pf target)].
Definition goal := eqv (eq_ty t) (pf t) (pf target).
Local Definition post_congruence :=
  let a := mp (v 0) (v 1) (v 3) in
  let b := mp (v 0) (v 1) (v 4) in
  let k := mp (v 1) (v 2) (v 5) in
  let p := eqn (v 0) (v 1) (tm a) (tm b) (v 6) in
  let q := eqn (v 0) (v 1) (tm a) (tm b) (v 7) in
  let p' := post_ cell p k in
  FibData.under cell
    [star; star; star; ob 0 1; ob 0 1; ob 1 2; eq_ty p; eq_ty q;
      eqv (eq_ty p) (pf p) (pf q)]
    (eq_ty p') (pf p') (pf (post_ cell q k))
    [v 0; v 1; v 2; tm f; tm g; tm j; pf x; pf y; v 11].
Definition comparison := PullbackCompositionBoundary.join t u target post_congruence (v 12).
Lemma comparison_ok : ok_tm K bare_kernel context comparison goal.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Normalize.

Local Definition center_sub :=
  sub_extend (sub_extend (ids 9) (v 7)) (refl_ cell Cone.H (v 7)).
Local Definition moved_lift := subst_tm (tm lift1) center_sub.
Local Definition center_path := subst_tm section_evaluation_path center_sub.
Local Definition center_beta := J_comp cell P Cone.H (v 7) Cone.motive (ids 9) Cone.base.
Local Definition centre_beta1 := subst_tm (pf beta1) center_sub.
Local Definition base_projection := subst_tm section_triangle_projection Cone.base_args.
Local Definition center_maps := [W; J; B; tm lift0; moved_lift; tm proj; v 6].
Local Definition center_args :=
  subs (center_maps ++ [center_path; Cone.base; pf beta0; centre_beta1; center_beta; base_projection]).
Local Definition center := subst_tm Normalize.comparison center_args.

Local Lemma h_ok : ok_ty K bare_kernel P Cone.H.
Proof.
  apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma center_beta_ok : ok_tm K bare_kernel P center_beta
  (eqv (eqv (hom W J) (tm lift0) moved_lift) center_path Cone.base).
Proof.
  change (ok_tm K bare_kernel P center_beta
    (eqv (subst_ty (at_refl cell P Cone.H (v 7) Cone.motive) (ids 9))
      (InductionEvery.J cell P Cone.H (v 7) Cone.motive (ids 9) Cone.base
        (subst_tm (v 7) (ids 9)) (subst_tm (refl_ cell Cone.H (v 7)) (ids 9))) Cone.base)).
  apply J_comp_ok.
  - apply kernel_globular.
  - apply same_head_refl. intros [].
  - exact extension_sections_signature_ok.
  - exact h_ok.
  - apply ok_var. reflexivity.
  - reflexivity.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - exact Cone.base_ok.
Qed.
Local Lemma center_args_ok : ok_sub K bare_kernel P center_args Normalize.context.
Proof.
  apply ok_snoc.
  2: { exact (tm_subst K bare_kernel _ _ _ Cone.base_args_ok eq_refl _ _ section_triangle_projection_ok). }
  apply ok_snoc; [|exact center_beta_ok].
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel P centre_beta1 (eqv (hom W B) (v 6) (comp W J moved_lift B (tm proj)))).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact extension_sections_lift_over_base_ok].
  apply ok_snoc; [|exact Cone.base_ok].
  apply ok_snoc.
  2: { assert (args : ok_sub K bare_kernel P center_sub G).
       { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
           (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
       exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ section_evaluation_path_ok). }
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma center_ok : ok_tm K bare_kernel P center (at_refl cell P Cone.H (v 7) motive).
Proof. exact (tm_subst K bare_kernel _ _ _ center_args_ok eq_refl _ _ Normalize.comparison_ok). Qed.
Definition section_evaluation_projection :=
  InductionEvery.J cell P Cone.H (v 7) motive (ids 9) center (v 9) (v 10).
Theorem section_evaluation_projection_ok : ok_tm K bare_kernel G section_evaluation_projection motive.
Proof.
  change (ok_tm K bare_kernel G section_evaluation_projection (subst_ty motive (ids 11))).
  assert (prefix_ok : ok_ctx K bare_kernel P) by exact extension_sections_signature_ok.
  apply J_ok.
  - apply kernel_globular.
  - apply same_head_refl. intros [].
  - exact prefix_ok.
  - exact h_ok.
  - apply ok_var. reflexivity.
  - reflexivity.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - apply wk_tm; [exact (ok_extend _ _ _ _ prefix_ok h_ok)|].
    apply wk_tm; [exact prefix_ok|exact center_ok].
  - apply ok_var. reflexivity.
  - apply ok_var. reflexivity.
Qed.
Print Assumptions section_evaluation_projection_ok.
