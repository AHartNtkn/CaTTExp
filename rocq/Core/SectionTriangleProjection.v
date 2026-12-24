(* The comparison of section lifts induced by a change in the final
   triangle has the prescribed path over the test map. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.ContractInduction Core.InductionEvery Core.Cells Core.CellsTyped
  Core.FibData Core.Subst Core.Equations Core.ExtensionSections.
From CaTTExp Require Import Core.SectionConeTrianglePath.
Import ListNotations.
Module Tri := SectionConeTrianglePath.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation P := extension_sections_signature.
Local Abbreviation G := section_triangle_path_context.
Local Abbreviation W := (v 5).
Local Abbreviation J := extension_sections_object.
Local Definition B := v 0.
Local Definition proj := mp J B extension_sections_projection.
Local Definition lift0 := mp W J extension_sections_lift.
Local Definition lift1 := mp W J (Tri.lift_with (v 9)).
Local Definition beta0 := eqn W B (v 6) (tm (cmp lift0 proj)) extension_sections_lift_over_base.
Local Definition beta1 := eqn W B (v 6) (tm (cmp lift1 proj))
  (subst_tm extension_sections_lift_over_base (sub_extend (ids 8) (v 9))).
Local Definition moved := post_ cell (eqn W J (tm lift0) (tm lift1) section_triangle_path) proj.
Local Definition motive := eqv (eq_ty moved) (pf moved)
  (pf (thn cell (turn cell beta0) beta1)).

Module Unit.
Local Definition h := mp (v 0) (v 1) (v 3).
Local Definition j := mp (v 1) (v 2) (v 4).
Local Definition b := eqn (v 0) (v 2) (v 5) (tm (cmp h j)) (v 6).
Local Definition x := eqn (v 0) (v 1) (tm h) (tm h) (v 7).
Local Definition t := post_ cell x j.
Definition context :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty b; eq_ty x;
    eqv (eq_ty x) (pf x) (pf (same cell h))].
Definition goal := eqv (eq_ty t) (pf t) (pf (thn cell (turn cell b) b)).
Definition normalize := coh_ cell context goal (ids 9).
Lemma normalize_ok : ok_tm K bare_kernel context normalize goal.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Unit.

Local Definition at_center :=
  sub_extend (sub_extend (ids 9) (v 8)) (refl_ cell Tri.triangle_type (v 8)).
Local Definition center_path := subst_tm section_triangle_path at_center.
Local Definition center_beta := J_comp cell P Tri.triangle_type (v 8) Tri.motive (ids 9) Tri.refl_lift.
Local Definition center_args :=
  subs [W; J; B; tm lift0; tm proj; v 6; pf beta0; center_path; center_beta].
Local Definition center := subst_tm Unit.normalize center_args.
Local Lemma center_beta_ok : ok_tm K bare_kernel P center_beta
  (eqv (eqv (hom W J) (tm lift0) (tm lift0)) center_path Tri.refl_lift).
Proof.
  change (ok_tm K bare_kernel P center_beta
    (eqv (subst_ty (at_refl cell P Tri.triangle_type (v 8) Tri.motive) (ids 9))
      (InductionEvery.J cell P Tri.triangle_type (v 8) Tri.motive (ids 9) Tri.refl_lift
        (subst_tm (v 8) (ids 9)) (subst_tm (refl_ cell Tri.triangle_type (v 8)) (ids 9))) Tri.refl_lift)).
  apply J_comp_ok.
  - apply kernel_globular.
  - apply same_head_refl. intros [].
  - exact extension_sections_signature_ok.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - apply ok_var. reflexivity.
  - reflexivity.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
Qed.
Local Lemma center_args_ok : ok_sub K bare_kernel P center_args Unit.context.
Proof.
  apply ok_snoc; [|exact center_beta_ok].
  apply ok_snoc.
  2: { assert (args : ok_sub K bare_kernel P at_center G).
       { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
           (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
       exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ section_triangle_path_ok). }
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma center_ok : ok_tm K bare_kernel P center
  (at_refl cell P Tri.triangle_type (v 8) motive).
Proof. exact (tm_subst K bare_kernel _ _ _ center_args_ok eq_refl _ _ Unit.normalize_ok). Qed.
Definition section_triangle_projection :=
  InductionEvery.J cell P Tri.triangle_type (v 8) motive (ids 9) center (v 9) (v 10).
Theorem section_triangle_projection_ok : ok_tm K bare_kernel G section_triangle_projection motive.
Proof.
  change (ok_tm K bare_kernel G section_triangle_projection (subst_ty motive (ids 11))).
  assert (prefix_ok : ok_ctx K bare_kernel P) by exact extension_sections_signature_ok.
  apply J_ok.
  - apply kernel_globular.
  - apply same_head_refl. intros [].
  - exact prefix_ok.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - apply ok_var. reflexivity.
  - reflexivity.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - apply wk_tm.
    + constructor; [exact prefix_ok|].
      apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
        (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
    + apply wk_tm; [exact prefix_ok|exact center_ok].
  - apply ok_var. reflexivity.
  - apply ok_var. reflexivity.
Qed.
Print Assumptions section_triangle_projection_ok.
