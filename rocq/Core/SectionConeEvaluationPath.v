(* Change the evaluation leg of a section cone, taking its last
   triangle along the induced path. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.ContractInduction Core.InductionEvery Core.CellsTyped Core.Cells Core.FibData Core.Subst
  Core.Structures Core.StructureNames Core.ExtensionSections Core.Equations.
From CaTTExp Require Import Core.SectionConeTrianglePath.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation P := extension_sections_signature.
Local Abbreviation J := extension_sections_object.
Local Abbreviation W := (v 5).
Local Definition M := v 3.
Local Definition R := v 1.
Local Definition m := mp M R (v 4).
Local Definition comma_args := [R; v 0; v 2; W; v 6].
Local Definition domain := ext_head st true R (v 0) (v 2) W (v 6).
Local Definition projection :=
  at_head st s_gen false 5 6 (sig_ix (ext_sig true)) (subs comma_args).
Local Definition H := hom domain M.
Local Definition e0 := mp domain M (v 7).
Local Definition e1 := mp domain M (v 9).
Local Definition alpha := eqn domain M (tm e0) (tm e1) (v 10).
Local Definition triangle := eqn domain R (tm (cmp e0 m)) projection (v 8).
Local Definition project alpha := post_ cell alpha m.
Local Definition paste alpha := thn cell (turn cell (project alpha)) triangle.

Section Unit.
Local Definition f := mp (v 0) (v 1) (v 3).
Local Definition g := mp (v 1) (v 2) (v 4).
Local Definition b := eqn (v 0) (v 2) (tm (cmp f g)) (v 5) (v 6).
Local Definition moved := thn cell (turn cell (post_ cell (same cell f) g)) b.
Local Definition unit_context :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty b].
Local Definition unit_type := eqv (eq_ty b) (pf b) (pf moved).
Local Definition movement_unit := coh_ cell unit_context unit_type (ids 7).
Local Lemma movement_unit_ok : ok_tm K bare_kernel unit_context movement_unit unit_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Unit.

Local Definition unit_args := subs [domain; M; R; tm e0; tm m; projection; pf triangle].
Local Definition base_triangle_path := subst_tm movement_unit unit_args.
Local Definition base_args := sub_extend (sub_extend (ids 9) (pf (paste (same cell e0)))) base_triangle_path.
Local Definition base := subst_tm section_triangle_path base_args.
Local Definition move := pf (paste alpha).
Local Definition lift_with (e t : Tm K) :=
  subst_tm extension_sections_lift (sub_extend (sub_extend (ids 7) e) t).
Local Definition motive := eqv (hom W J) extension_sections_lift (lift_with (v 9) move).

Definition section_evaluation_path_context := extend (extend P H) (eq_ty alpha).
Definition section_evaluation_path :=
  ind cell P H (tm e0) motive false (sub_extend (ids 11) base).
Local Lemma base_args_ok : ok_sub K bare_kernel P base_args section_triangle_path_context.
Proof.
  apply ok_snoc.
  2: { assert (args : ok_sub K bare_kernel P unit_args unit_context).
       { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
           (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
       exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ movement_unit_ok). }
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma base_ok : ok_tm K bare_kernel P base (at_refl cell P H (tm e0) motive).
Proof. exact (tm_subst K bare_kernel _ _ _ base_args_ok eq_refl _ _ section_triangle_path_ok). Qed.
Theorem section_evaluation_path_ok :
  ok_tm K bare_kernel section_evaluation_path_context section_evaluation_path motive.
Proof.
  change (ok_tm K bare_kernel section_evaluation_path_context
    (InductionEvery.J cell P H (tm e0) motive (ids 9) base (v 9) (v 10))
    (subst_ty motive (ids 11))).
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
    + apply wk_tm; [exact prefix_ok|exact base_ok].
  - apply ok_var. reflexivity.
  - apply ok_var. reflexivity.
Qed.
Print Assumptions section_evaluation_path_ok.

(* Compare full cones once the second triangle is identified with the
   transport of the first. *)
Local Definition final_args :=
  subs (map v (seq 0 7) ++ [v 9; move; v 11; v 12]).
Local Definition final_lift := lift_with (v 9) (v 11).
Local Definition moved_lift := lift_with (v 9) move.
Local Definition next := subst_tm section_triangle_path final_args.
Local Definition first := eqn W J extension_sections_lift moved_lift section_evaluation_path.
Local Definition second := eqn W J moved_lift final_lift next.
Definition section_cone_path_context :=
  extend (extend section_evaluation_path_context (eq_ty (paste alpha)))
    (eqv (eq_ty (paste alpha)) move (v 11)).
Definition section_cone_path := pf (thn cell first second).
Theorem section_cone_path_ok :
  ok_tm K bare_kernel section_cone_path_context section_cone_path
    (eqv (hom W J) extension_sections_lift final_lift).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_cone_path_ok.
