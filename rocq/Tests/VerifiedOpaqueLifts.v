(* The lift checks also use the opaque registry, and take longer than the
   corresponding signature checks in the default tests. *)
From CaTTExp.Tests Require Import Common VerifiedCorpus OpaqueUnfolding.
From CaTTExp.Facts Require Import KernelDecidable.

Example verified_opaque_lift :
  check_kernel_b (fst opaque_lift_test) (snd opaque_lift_test) = true.
Proof. apply verified_acceptance_from_stage. vm_compute. reflexivity. Qed.

Example verified_unfolded_lift :
  check_kernel_b (fst expanded_lift_test) (snd expanded_lift_test) = true.
Proof. apply verified_acceptance_from_stage. vm_compute. reflexivity. Qed.
