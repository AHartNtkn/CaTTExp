From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Syntax GrayMarks DesHeads.
Import ListNotations.

Definition check_interface name :=
  let G := des_arity name in
  check_des_ty [(des_top name, inv)] G (des_result name).

Example checked_des_interfaces :
  forallb (fun n => forallb (fun k => check_interface (Build_des_name k n))
    [left_inverse; right_inverse; left_cancel; right_cancel]) [0; 1; 2; 3] = true.
Proof. vm_compute. reflexivity. Qed.

Definition arrow_inverse := Build_des_name left_inverse 0.
Definition arrow_disk := des_arity arrow_inverse.
Definition arrow_args := id_sub des_name arrow_disk.
Definition arrow_inv_marks := [(des_top arrow_inverse, inv)].

Example inverse_requires_mark :
  infer_des [] arrow_disk (apply_des arrow_inverse arrow_args) = None.
Proof. vm_compute. reflexivity. Qed.

Example left_and_right_cancellation_are_distinct :
  let left := apply_des (Build_des_name left_cancel 0) arrow_args in
  let right := apply_des (Build_des_name right_cancel 0) arrow_args in
  eqb_tm des_name des_eqb left right = false.
Proof. vm_compute. reflexivity. Qed.

Example nested_des_application :
  let inverse := apply_des arrow_inverse arrow_args in
  let inverse_args := sub_extend (sub_extend (sub_extend sub_empty (var 1)) (var 0)) inverse in
  infer_des arrow_inv_marks arrow_disk (apply_des arrow_inverse inverse_args) =
    Some (arr star (var 0) (var 1)).
Proof. vm_compute. reflexivity. Qed.
