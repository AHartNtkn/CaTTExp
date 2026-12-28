(* (lift) at entries over a family G over any A, at s : X → X over El, and at an arrow r : z → z of X. Continued from
   Design/OverSortExamples.v. The types of (lift) at the two entries of o_r are too large to be written out, so
   they are not checked. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples.
Import ListNotations.
Local Notation v := (@var name).
Example lift_d : ok_row s_lift_cell 18 9 (sig E2) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example lift_s : forallb (fun i => ok_row s_lift_cell i 1 (sig E3)) [10; 11] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example lift_r : ok_row s_lift_cell 16 2 (sig (E4 true)) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
