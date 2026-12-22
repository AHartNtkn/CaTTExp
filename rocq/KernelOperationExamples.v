From Stdlib Require Import Lists.List PArith.BinPos Lia.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks CoreOperations
  DesArity DesHeads KernelOperations.
Import ListNotations.

Definition ambient_disk := disk (K:=kernel_name) 1.
Definition ambient_marks : marks := [(2, inv)].
Definition disk_arrow := disk_ty (K:=kernel_name) 1.
Definition reversed_arrow := inverse_result (K:=kernel_name) 0.
Definition disk_arguments := id_sub kernel_name ambient_disk.
Definition declared_inv := {| jinv := true; jps := false |}.

Definition pointwise_interface (A : Ty kernel_name)
    (scoped : scoped_ty (len ambient_disk) A) : operation_interface kernel_name :=
  {| operation_arity := ambient_disk; operation_parameters := ambient_marks;
     operation_result := A; operation_verdict := declared_inv;
     operation_result_scoped := scoped;
     operation_arity_scoped := disk_entry_scope 1 |}.

Definition earlier_interface := pointwise_interface disk_arrow ltac:(simpl; repeat split; auto; lia).
Definition inverse_interface := pointwise_interface reversed_arrow ltac:(simpl; repeat split; auto; lia).

Definition earlier := apply_kernel (sealed_name 1%positive) earlier_interface disk_arguments.

Definition inverse_body :=
  let p := Build_des_name left_inverse 0 in
  apply_kernel (primitive p) (kernel_des_interface p)
    (sub_extend (sub_extend (sub_extend sub_empty (var 0)) (var 1)) earlier).

Definition register_example :=
  match register_seal no_seals 1%positive earlier_interface (var 2) with
  | Some first => register_seal first 2%positive inverse_interface inverse_body
  | None => None
  end.

Definition example_seals :=
  match register_example with Some seals => seals | None => no_seals end.

Example registered_both : exists seals, register_example = Some seals.
Proof. vm_compute. eexists. reflexivity. Qed.

Definition nested_inverse := apply_kernel (sealed_name 2%positive) inverse_interface disk_arguments.
Definition outer_application :=
  coh ambient_disk (arr disk_arrow (var 2) (var 2))
    (sub_extend (sub_extend (sub_extend sub_empty (var 1)) (var 0)) nested_inverse).
Definition outer_type := arr reversed_arrow nested_inverse nested_inverse.

Example nested_seals_with_inverse :
  check_kernel_expansion example_seals ambient_marks ambient_disk outer_application outer_type = true.
Proof. vm_compute. reflexivity. Qed.

Theorem nested_seals_typed_and_unfolded :
  (kernel_typed example_seals ambient_marks ambient_disk outer_application outer_type *
   kernel_typed no_seals ambient_marks (unfold_kernel_ctx example_seals ambient_disk)
     (unfold_kernel_tm example_seals outer_application) (unfold_kernel_ty example_seals outer_type) *
   (includes_verdict
     (judge_kernel no_seals ambient_marks (unfold_kernel_ctx example_seals ambient_disk)
       (unfold_kernel_tm example_seals outer_application))
     (judge_kernel example_seals ambient_marks ambient_disk outer_application) = true))%type.
Proof. exact (check_kernel_expansion_sound _ _ _ _ _ nested_seals_with_inverse). Qed.

Example same_nested_marks :
  judge_kernel no_seals ambient_marks (unfold_kernel_ctx example_seals ambient_disk)
    (unfold_kernel_tm example_seals outer_application) =
  judge_kernel example_seals ambient_marks ambient_disk outer_application.
Proof. vm_compute. reflexivity. Qed.

Example rejects_unmarked_sealed_argument :
  infer_kernel example_seals [] ambient_disk nested_inverse = None.
Proof. vm_compute. reflexivity. Qed.

From CaTTExp Require Import DagTable DagOperations.

Definition nested_certificate : list kernel_row :=
  [ordinary_row (item_var 0);
   ordinary_row (item_var 1);
   ordinary_row (item_var 2);
   ordinary_row item_empty;
   ordinary_row (item_extend 4%positive rstar);
   ordinary_row (item_extend 5%positive rstar);
   ordinary_row (item_extend 6%positive (rarr rstar 1%positive 2%positive));
   ordinary_row (item_head 7%positive (rarr rstar 1%positive 2%positive));
   seal_row 1%positive 8%positive 3%positive ambient_marks declared_inv;
   application_row (sealed_name 1%positive) [3%positive; 2%positive; 1%positive];
   application_row (primitive (Build_des_name left_inverse 0)) [10%positive; 2%positive; 1%positive];
   ordinary_row (item_head 7%positive (rarr rstar 2%positive 1%positive));
   seal_row 2%positive 12%positive 11%positive ambient_marks declared_inv;
   application_row (sealed_name 2%positive) [3%positive; 2%positive; 1%positive];
   ordinary_row (item_head 7%positive (rarr (rarr rstar 1%positive 2%positive) 3%positive 3%positive));
   ordinary_row (item_coh 15%positive [14%positive; 1%positive; 2%positive])].

Definition nested_query :=
  Build_query 7%positive 16%positive (rarr (rarr rstar 2%positive 1%positive) 14%positive 14%positive).

Example nested_table_accepted :
  check_kernel_table nested_certificate nested_query ambient_marks
    (Some {| jinv := true; jps := true |}) = true.
Proof. vm_compute. reflexivity. Qed.

Example nested_table_rejects_unmarked_argument :
  check_kernel_table nested_certificate nested_query [] None = false.
Proof. vm_compute. reflexivity. Qed.
