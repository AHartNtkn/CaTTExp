(* Read the label comparison of a section prefix morphism as an
   ordinary triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.Structures Core.StructureNames Core.ExtensionSections
  Core.SectionExtensionAction Core.PointMorphisms.
From CaTTExp Require Core.ConeLegReadings.
Import ListNotations.
Module Action := SectionExtensionAction.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := section_extension_prefix.
Local Definition S0 := v 0.
Local Definition W := v 5.
Local Definition W' := v 7.
Local Definition w := mp W S0 (v 6).
Local Definition w' := mp W' S0 (v 8).
Local Definition g := mp W W' (v 9).
Definition section_extension_action_label_type :=
  eqv (hom W S0) (tm w) (tm (cmp g w')).
Definition section_extension_action_label :=
  usual_cell st cell bare_same (@multimap Empty_set) 5 E 6 (hom W S0)
    (ids 7) (tsub 5 7) (hv 5 7) (hv 5 7).

Theorem section_extension_action_label_ok :
  ok_tm K bare_kernel section_extension_action_context section_extension_action_label
    section_extension_action_label_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition section_extension_action_label_display :=
  pf (usual_op 5 E 6 (Row 0 5) (Row 5 2) (Row 7 2) (Row 9 2) S0).

Theorem section_extension_action_label_display_ok :
  ok_tm K bare_kernel section_extension_action_context section_extension_action_label_display
    section_extension_action_label_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition section_extension_action_label_agreement :=
  ConeLegReadings.leg_readings_comparison_for E false.
Theorem section_extension_action_label_agreement_ok :
  ok_tm K bare_kernel section_extension_action_context section_extension_action_label_agreement
    (eqv section_extension_action_label_type section_extension_action_label section_extension_action_label_display).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions section_extension_action_label_ok.
Print Assumptions section_extension_action_label_display_ok.
Print Assumptions section_extension_action_label_agreement_ok.
