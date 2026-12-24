(* The two readings of the base comparison of a section cone. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Subst Core.Structures
  Core.ExtensionSections Core.LastLifts Core.PointMorphisms.
From CaTTExp Require Import Core.ConeLegReadings.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Definition leg_morphism_context :=
  leg_morphism_context_for extension_sections_signature false.
Local Definition leg_readings_comparison :=
  leg_readings_comparison_for extension_sections_signature false.
Local Lemma leg_readings_comparison_ok :
  ok_tm K bare_kernel leg_morphism_context leg_readings_comparison
    (leg_morphism_comparison_type_for extension_sections_signature false).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition E1 := extension_sections_signature.
Local Definition lift_arguments :=
  subs (Row 0 7 ++ firstn 2 (last_all st 5 E1 (Row 0 5)) ++
    firstn 2 (last_lifts st 5 E1 (Row 0 5) (Row 5 4))).
Local Lemma lift_arguments_ok : ok_sub K bare_kernel E1 lift_arguments leg_morphism_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition A := eqv (hom (v 5) (v 0)) (v 6)
  (comp (v 5) extension_sections_object extension_sections_lift (v 0) extension_sections_projection).
Definition section_lift_leg_agreement := subst_tm leg_readings_comparison lift_arguments.
Theorem section_lift_leg_agreement_ok :
  ok_tm K bare_kernel E1 section_lift_leg_agreement
    (eqv A extension_sections_lift_over_base (pf (lk 5 E1 (Row 0 5) (Row 5 4) 6 (v 0)))).
Proof. exact (tm_subst K bare_kernel _ _ _ lift_arguments_ok eq_refl _ _ leg_readings_comparison_ok). Qed.
Print Assumptions section_lift_leg_agreement_ok.
