(* The comparison from the relative image after restriction to the restricted image. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.RelativeImage Core.UniverseImageSignature Core.UniverseImageBaseChange
  Core.Structures Core.StructureNames Core.Desc Core.FibData Core.Equations Core.Subst.
From CaTTExp Require Import Core.PullbackMonicMaps.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation I := (relative_image st cell A B f).
Local Abbreviation i := (relative_image_projection st cell A B f).
Local Abbreviation F := (pull st A B f R u).
Local Abbreviation P := (pull st I B i R u).
Local Definition F_R := p_down st A B f R u.
Local Definition P_R := p_down st I B i R u.

Local Definition inherited_monic :=
  subs [I; B; i; R; u; relative_image_diagonal st cell A B f;
    relative_image_diagonal_comparison st cell A B f].
Local Definition restriction_span_prefix := subs [F; R; F_R; P; P_R].
Local Definition restriction_triangle :=
  turn cell (eqn F R F_R (comp F P restricted_image_unit R P_R) restricted_image_unit_right).
Definition image_restriction_test : Sub K :=
  sub_extend (sub_extend (sub_extend (sub_extend restriction_span_prefix restricted_image_unit)
    (pf restriction_triangle)) (subst_tm monic_base_change_diagonal inherited_monic))
    (subst_tm monic_base_change_comparison inherited_monic).

Lemma inherited_monic_ok :
  ok_sub K bare_kernel image_restriction_context inherited_monic monic_base_change_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Lemma image_restriction_test_ok :
  ok_sub K bare_kernel image_restriction_context image_restriction_test image_signature.
Proof.
  assert (scope : ctx_in monic_base_change_context = true) by (vm_compute; reflexivity).
  assert (formed : ok_ctx K bare_kernel image_restriction_context).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  destruct monic_base_change_ok as [diag compares].
  pose proof (tm_subst K bare_kernel _ _ _ inherited_monic_ok scope _ _ diag) as diagonal_typed.
  pose proof (tm_subst K bare_kernel _ _ _ inherited_monic_ok scope _ _ compares) as compare_typed.
  pose proof (good_turn _ formed _ restricted_image_unit_right_ok) as triangle_typed.
  apply ok_snoc; [|exact compare_typed].
  apply ok_snoc; [|exact diagonal_typed].
  apply ok_snoc; [|exact triangle_typed].
  apply ok_snoc; [|exact restricted_image_unit_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition image_restriction_comparison :=
  subst_tm image_lift image_restriction_test.
Local Definition restricted_image := relative_image st cell F R F_R.

Theorem image_restriction_comparison_ok :
  ok_tm K bare_kernel image_restriction_context image_restriction_comparison (hom restricted_image P).
Proof.
  pose proof (proj1 image_lift_checked) as checked.
  exact (tm_subst K bare_kernel _ _ _ image_restriction_test_ok
    (ctx_scope K bare_kernel _ image_signature_ok)
    _ _ (snd (checks_sound K bare_kernel 60 _ _ _ checked))).
Qed.

Local Definition image_projection_lift_cell :=
  usual_lift_cell st cell bare_same (@multimap Empty_set) true 3 4 (relative_image_index st cell).
Local Definition image_projection_lift_type :=
  eqv (hom (relative_image st cell A B f) B) i
    (comp (relative_image st cell A B f) (v 3) image_lift B (v 4)).
Local Lemma image_projection_lift_ok :
  ok_tm K bare_kernel image_signature image_projection_lift_cell image_projection_lift_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition image_restriction_comparison_over_base :=
  subst_tm image_projection_lift_cell image_restriction_test.
Theorem image_restriction_comparison_over_base_ok :
  ok_tm K bare_kernel image_restriction_context image_restriction_comparison_over_base
    (eqv (hom restricted_image R) (relative_image_projection st cell F R F_R)
      (comp restricted_image P image_restriction_comparison R P_R)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ image_restriction_test_ok (ctx_scope K bare_kernel _ image_signature_ok)
    _ _ image_projection_lift_ok).
Qed.

Print Assumptions image_restriction_comparison_ok.
Print Assumptions image_restriction_comparison_over_base_ok.
