(* A rank-one groupoid append over an arbitrary ambient object. *)
From CaTTExp.Tests Require Import Common VerifiedCorpus.
From CaTTExp.Facts Require Import KernelDecidable.
From CaTTExp.Facts Require Import VerticalGroupoidAppend.

Local Definition based_entries :=
  append_vertical_groupoid [proj (var 1); carrier] 1 (var 2) (var 0) 1.

Example based_groupoid_append_accepted :
  check_kernel_b [] (j_side (s_signature (Sg First based_entries))) = true.
Proof. apply verified_acceptance_from_stage. vm_compute. reflexivity. Qed.
