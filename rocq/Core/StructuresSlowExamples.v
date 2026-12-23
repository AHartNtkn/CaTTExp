(* An example of Core/StructuresExamples.v that takes minutes to compute. It has a file
   of its own so that no other file waits for it, and is computed once, at Qed. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.StructureNames Core.Structures Core.Kernel Core.StructuresExamples.
Import ListNotations.

(* The based signature with the disks and a cell c, at the last entry of its context *)
Example disks_c_lift_cell_bang_c : at_row (n_st (mk_st s_lift_cell true 4 (len Ebdc - 1))) dcix Ebdc (ids (len Ebdc)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
