(* Substituting a map in a discarded slot leaves the deletion operation. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.TensorLabelProjection.
From CaTTExp Require Import Core.TensorConstantResidualNaturality.
From CaTTExp Require Core.TensorResidualPlanar.
From CaTTExp Require Core.ConeLists.
Import ListNotations.
Module Ten := TensorLabelProjection.
Module Planar := TensorResidualPlanar.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Section Side.
Variable keep_first : bool.
Local Definition A := v 0.
Local Definition W := v 1.
Local Definition W' := v 2.
Local Definition g := v 3.
Local Definition U := Ten.residual keep_first A.
Local Definition ev := Ten.evaluation keep_first A.
Local Definition c := Ten.constant_residual keep_first W A.
Local Definition c' := Ten.constant_residual keep_first W' A.
Local Definition comp_constant := comp W W' g U c'.
Local Definition delete X := if keep_first then Ten.deletion true A X else Ten.deletion false X A.
Local Definition source := ConeLists.lst (@multimap Empty_set) (Planar.sides keep_first A W).
Local Definition first := eqn source A (Planar.on_ignored keep_first A W W' A g (delete W'))
  (Planar.on_ignored keep_first A W U A comp_constant ev)
  (subst_tm (Planar.Compose.proof keep_first) (subs [A; W; W'; U; A; g; c'; ev])).
Local Definition second := eqn source A (rhs first) (delete W)
  (subst_tm (Planar.IgnoredPath.proof keep_first)
    (subs [A; W; U; A; comp_constant; c; ev; tensor_constant_residual_natural keep_first])).
Definition tensor_deletion_ignored := pf (thn cell first second).
Definition tensor_deletion_ignored_type := eqv (hom source A) (lhs first) (rhs second).
End Side.
Theorem tensor_deletion_ignored_ok keep_first :
  ok_tm K bare_kernel tensor_constant_residual_context (tensor_deletion_ignored keep_first)
    (tensor_deletion_ignored_type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions tensor_deletion_ignored_ok.
