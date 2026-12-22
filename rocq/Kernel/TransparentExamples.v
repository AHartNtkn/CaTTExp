From Stdlib Require Import Lists.List PArith.BinPos.
From CaTTExp Require Import Syntax GrayMarks Kernel.Marks Kernel.Definitions Kernel.Names Kernel.Registry Kernel.Library
  Kernel.Transparent.
Import ListNotations.

(* One definition: loop(x) := 1_x. *)
Local Notation K := kernel_name.
Definition point : Ctx K := extend empty star.
Definition identity (x : Tm K) : Tm K := coh point (arr star (var 0) (var 0)) (sub_extend sub_empty x).
Definition loop_request : request kernel_names :=
  Build_request kernel_names point [] (arr star (var 0) (var 0)) {| jinv := true; jps := false |} (identity (var 0)).
Definition loop_table : list entry := [(1%positive, loop_request)].
Definition loop (x : Tm K) : Tm K := former (opaque 1) d_nil (sub_extend sub_empty x).

(* a : 1_x ⇒ 1_x and b : loop(x) ⇒ loop(x), and their composite *)
Definition two_loops : Ctx K :=
  extend (extend point (arr (arr star (var 0) (var 0)) (identity (var 0)) (identity (var 0))))
    (arr (arr star (var 0) (var 0)) (loop (var 0)) (loop (var 0))).
Definition stacked_cells : Ctx K :=
  let edge := arr star (var 0) (var 1) in
  extend (extend (extend (extend (extend (extend (extend empty star) star) edge) edge)
    (arr edge (var 2) (var 3))) edge) (arr edge (var 3) (var 5)).
Definition both : Tm K :=
  coh stacked_cells (arr (arr star (var 0) (var 1)) (var 2) (var 5))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty
      (var 0)) (var 0)) (identity (var 0))) (identity (var 0))) (var 1)) (loop (var 0))) (var 2)).
Definition both_type : Ty K := arr (arr star (var 0) (var 0)) (identity (var 0)) (loop (var 0)).

Lemma loop_sound : sound_library loop_table.
Proof. apply opaque_sound; vm_compute; reflexivity. Qed.

(* The opaque checker refuses the composite, because the middle cells are 1_x and loop(x). *)
Example both_refused : infer_term 1 (interfaces loop_table) [] two_loops both = None.
Proof. vm_compute. reflexivity. Qed.
Example both_accepted : check_upto loop_table [] two_loops both both_type no_marks = true.
Proof. vm_compute. reflexivity. Qed.

(* In the kernel without definitions, loop(x) reads 1_x. *)
Definition both_unfolds := fst (check_upto_sound loop_table loop_sound _ _ _ _ _ both_accepted).
Example both_unfolded_type : unfold_ty kernel_names (library loop_table) both_type =
  arr (arr star (var 0) (var 0)) (identity (var 0)) (identity (var 0)).
Proof. vm_compute. reflexivity. Qed.

(* No other equality: 1_x · 1_x is not 1_x. *)
Definition twice (x : Tm K) : Tm K :=
  coh (extend (extend (extend (extend (extend empty star) star) (arr star (var 0) (var 1))) star) (arr star (var 1) (var 3)))
    (arr star (var 0) (var 3))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty x) x) (identity x)) x) (identity x)).
Example twice_typed : check_upto loop_table [] two_loops (twice (var 0)) (arr star (var 0) (var 0)) no_marks = true.
Proof. vm_compute. reflexivity. Qed.
Example twice_differs : check_upto loop_table [] two_loops both
  (arr (arr star (var 0) (var 0)) (identity (var 0)) (twice (var 0))) no_marks = false.
Proof. vm_compute. reflexivity. Qed.
