(* Compare the evaluation at the raw lift prefix with the evaluation
   determined by the usual section projection triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.PointMorphisms
  Core.ExtensionSections Core.SectionConeReconstruction.
From CaTTExp Require Import Core.SectionLiftEvaluation Core.SectionPrefixChange.
Import ListNotations.
Module Lift := SectionLiftEvaluation.
Module Change := SectionPrefixChange.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := extension_sections_signature.
Local Definition test_args := Lift.test_args.
Local Definition raw := Lift.lift_entry 6.
Local Definition normalized := subst_tm SectionConeReconstruction.raw_w test_args.
Local Definition prefix := subs (Row 0 7 ++ [extension_sections_object; extension_sections_projection;
  extension_sections_lift; raw; section_evaluation; section_evaluation_over_domain; normalized]).
Local Lemma prefix_ok : ok_sub K bare_kernel E prefix (Brep.take 14 section_prefix_change_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition section_lift_prefix_comparison :
  let args := sub_extend prefix (projT1 section_lift_raw_prefix_normalized) in
  { a & { b & (ok_tm K bare_kernel E a (subst_ty Change.evaluation_motive args) *
    ok_tm K bare_kernel E b (subst_ty Change.triangle_motive args))%type }}.
Proof.
  pose (p := projT1 section_lift_raw_prefix_normalized).
  assert (typed : ok_sub K bare_kernel E (sub_extend prefix p) section_prefix_change_context).
  { apply ok_snoc; [exact prefix_ok|exact (projT2 section_lift_raw_prefix_normalized)]. }
  exists (subst_tm section_prefix_evaluation_change (sub_extend prefix p)).
  exists (subst_tm section_prefix_triangle_change (sub_extend prefix p)).
  split.
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ section_prefix_evaluation_change_ok).
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ section_prefix_triangle_change_ok).
Defined.
Print Assumptions section_lift_prefix_comparison.
