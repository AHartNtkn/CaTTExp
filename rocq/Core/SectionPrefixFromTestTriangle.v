(* An ordinary map of tests with its triangle gives a raw prefix
   morphism. Reading the label triangle recovers the supplied path. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Structures Core.StructureNames
  Core.ConstantTargets Core.PointMorphisms Core.SectionExtensionAction.
From CaTTExp Require Import Core.SectionExtensionActionLabel.
Import ListNotations.
Module Label := SectionExtensionActionLabel.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := section_extension_prefix.
Local Definition given := eqn (v 5) (v 0) (tm Label.w) (tm (cmp Label.g Label.w')) (v 10).
Definition section_prefix_test_context :=
  extend (extend (extend (extend E star) (ob 7 0)) (ob 5 7)) (eq_ty given).
Local Definition center := tm (cmp (id_ (v 5)) Label.w).
Local Definition raw_on_test :=
  along st 5 (Brep.take 6 E) (ob 5 0) (Row 0 6) [v 7] [v 9] center.
Local Definition constant_label :=
  constant st 5 (Brep.take 6 E) (ob 5 0) (Row 0 6) [v 7] [v 9] center.
Local Definition constant_path := eqn (v 5) (v 0) raw_on_test center constant_label.
Local Definition raw :=
  pf (thn cell constant_path (thn cell (one_l cell Label.w) given)).
Definition section_prefix_test_args := sub_extend (ids 10) raw.
Theorem section_prefix_test_args_ok :
  ok_sub K bare_kernel section_prefix_test_context section_prefix_test_args section_extension_action_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Theorem section_prefix_test_args_at G s :
  ok_sub K bare_kernel G s section_prefix_test_context ->
  ok_sub K bare_kernel G (compose section_prefix_test_args s) section_extension_action_context.
Proof.
  intro args.
  exact (sub_subst K bare_kernel _ _ _ args eq_refl _ _ section_prefix_test_args_ok eq_refl).
Qed.
Local Definition agreement :=
  subst_tm section_extension_action_label_agreement section_prefix_test_args.
Local Definition usual :=
  subst_tm section_extension_action_label section_prefix_test_args.
Local Definition read :=
  subst_tm section_extension_action_label_display section_prefix_test_args.

Local Definition triangle_comparison :=
  let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in
  let lh := path cell (turn cell (e 3 4 7)) [turn cell (e 2 3 6);
    thn cell (e 2 3 6) (thn cell (e 3 4 7) (e 4 5 8))] in
  FibData.under cell [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1;
    eq_ty (e 2 3 6); eq_ty (e 3 4 7); eq_ty (e 4 5 8)]
    (eq_ty lh) (pf lh) (v 8)
    [v 5; v 0; raw_on_test; center; tm Label.w; rhs given; constant_label; pf (one_l cell Label.w); pf given].
Definition section_prefix_test_label :=
  let H := eqv (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 6)]
    H (v 4) (v 6) [v 5; v 0; lhs given; rhs given; usual; read; pf given; agreement; triangle_comparison].
Theorem section_prefix_test_label_ok :
  ok_tm K bare_kernel section_prefix_test_context section_prefix_test_label
    (eqv (eq_ty given) usual (pf given)).
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_prefix_test_args_ok.
Print Assumptions section_prefix_test_args_at.
Print Assumptions section_prefix_test_label_ok.
