(* At the identity test map the raw label component is (nat-beta).
   The displayed label triangle therefore reduces to the inverse unit. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.Structures Core.StructureNames Core.ExtensionSections Core.SectionExtensionAction.
From CaTTExp Require Core.ConeLegReadings.
From CaTTExp Require Import Core.SectionExtensionActionLabel.
Import ListNotations.
Module Read := ConeLegReadings.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := section_extension_prefix.
Local Definition identity_args := one_sub st cell bare_same (@multimap Empty_set) 5 E 7.
Local Definition w := mp (v 5) (v 0) (v 6).
Local Definition initial := Read.moved_identity E false.
Local Definition middle := Read.t false.
Local Definition raw := Read.op_beta E false.
Local Definition normal := unit_swap cell true false (v 5) (v 0) (tm w).
Local Definition standard := subst_tm (Read.standard E false) identity_args.
Local Definition normal_beta := Read.standard_beta E false.
Local Definition normalized :=
  eqn (v 5) (v 0) middle (tm w) normal.
Local Definition usual_at_identity :=
  subst_tm section_extension_action_label identity_args.

Local Definition diagram : list (Ty K) :=
  let H := ob 0 1 in let P := eqv H (v 2) (v 3) in let Q := eqv H (v 3) (v 4) in
  let U := eqv H (v 2) (v 4) in
  [star; star; H; H; H; P; Q; U;
    eqv U (v 7) (trans_eq cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))].
Definition section_extension_label_identity :=
  FibData.under cell diagram (eqv (ob 0 1) (v 4) (v 3))
    (back_eq cell (v 0) (v 1) (v 4) (v 2) (v 3) (v 7) (v 5))
    (pf (turn cell (eqn (v 0) (v 1) (v 3) (v 4) (v 6))))
    [v 5; v 0; initial; middle; tm w; raw; normal; standard; normal_beta].
Theorem section_extension_label_identity_ok :
  ok_tm K bare_kernel E section_extension_label_identity
    (eqv (eqv (hom (v 5) (v 0)) (tm w) middle) usual_at_identity (pf (turn cell normalized))).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_extension_label_identity_ok.
