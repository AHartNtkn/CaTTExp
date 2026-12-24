(* The canonical representation lift with all its morphism entries. *)
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Kernel
  Core.StructureNames Core.Structures Core.UniverseEquivalences
  Core.UniverseRepresentationLift Core.UniverseRepresentationUnit
  Core.StructureLiftArguments.
From CaTTExp Require Core.Fill.

Local Abbreviation K := Fill.K.
Local Abbreviation E := representation_signature.
Local Abbreviation U := representation_test_context.

Definition representation_lift_arguments : Sub K :=
  lift_sub (@structure Fill.fill_name) false 6 (sig_ix E) E.

Theorem representation_lift_arguments_ok :
  ok_sub K Fill.base E representation_lift_arguments U.
Proof.
  apply (check_identity_former_extension_sound Fill.base E 17).
  - exact representation_signature_ok.
  - exact representation_test_context_ok.
  - vm_compute. reflexivity.
Qed.

Theorem representation_lift_arguments_at D s :
  ok_sub K Fill.base D s E ->
  ok_sub K Fill.base D (compose representation_lift_arguments s) U.
Proof.
  intros args.
  exact (sub_subst K Fill.base _ _ _ args (ctx_scope K Fill.base _ representation_signature_ok)
    _ _ representation_lift_arguments_ok (ctx_scope K Fill.base _ representation_test_context_ok)).
Qed.

Print Assumptions representation_lift_arguments_ok.
Print Assumptions representation_lift_arguments_at.
