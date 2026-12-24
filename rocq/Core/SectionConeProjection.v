(* The projection law of the comparison of two section cones. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.CellsTyped Core.FibData Core.Subst Core.Equations
  Core.ExtensionSections.
From CaTTExp Require Import Core.ProjectedPathJoin Core.SectionConeTrianglePath Core.SectionConeEvaluationPath Core.SectionTriangleProjection Core.SectionEvaluationProjection.
Import ListNotations.
Module Cone := SectionConeEvaluationPath.
Module Proj := SectionEvaluationProjection.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := section_cone_path_context.
Local Abbreviation W := (v 5).
Local Abbreviation J := extension_sections_object.
Local Definition B := v 0.
Local Definition p := extension_sections_projection.
Local Definition fin := eqn W B (v 6) (comp W J Cone.final_lift B p)
  (subst_tm extension_sections_lift_over_base (sub_extend (sub_extend (ids 7) (v 9)) (v 11))).
Local Definition middle := Proj.beta1.
Local Definition front := turn cell Proj.beta0.
Local Definition first := Cone.first.
Local Definition second := Cone.second.
Local Definition first_projection := section_evaluation_projection.
Local Definition second_projection := subst_tm section_triangle_projection Cone.final_args.
Local Definition join_prefix :=
  subs [W; J; B; p; lhs first; rhs first; rhs second; pf first; pf second;
    v 6; pf front; pf middle; pf fin].
Local Definition join_args := sub_extend (sub_extend join_prefix first_projection) second_projection.

Local Lemma final_args_ok : ok_sub K bare_kernel G Cone.final_args section_triangle_path_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma weaken_to_cone t T :
  ok_tm K bare_kernel section_evaluation_path_context t T ->
  ok_tm K bare_kernel G t T.
Proof.
  assert (prefix_ok : ok_ctx K bare_kernel section_evaluation_path_context).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  intros typed. apply wk_tm.
  - constructor; [exact prefix_ok|].
    apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - apply wk_tm; [exact prefix_ok|exact typed].
Qed.
Local Lemma join_prefix_ok : ok_sub K bare_kernel G join_prefix (Brep.take 13 projected_path_join_context).
Proof.
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf fin) (eq_ty fin)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf middle) (eq_ty middle)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf front) (eq_ty front)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ final_args_ok eq_refl _ _ section_triangle_path_ok)].
  apply ok_snoc; [|exact (weaken_to_cone _ _ section_evaluation_path_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma join_args_ok : ok_sub K bare_kernel G join_args projected_path_join_context.
Proof.
  apply ok_snoc.
  2: { exact (tm_subst K bare_kernel _ _ _ final_args_ok eq_refl _ _ section_triangle_projection_ok). }
  apply ok_snoc; [exact join_prefix_ok|exact (weaken_to_cone _ _ section_evaluation_projection_ok)].
Qed.
Local Definition projected :=
  post_ cell (eqn W J (lhs first) (rhs second) section_cone_path) (mp J B p).
Definition section_cone_projection_type :=
  eqv (eq_ty projected) (pf projected) (pf (thn cell front fin)).
Definition section_cone_projection := subst_tm projected_path_join join_args.
Theorem section_cone_projection_ok :
  ok_tm K bare_kernel G section_cone_projection section_cone_projection_type.
Proof. exact (tm_subst K bare_kernel _ _ _ join_args_ok eq_refl _ _ projected_path_join_ok). Qed.
Print Assumptions section_cone_projection_ok.
