(* Examples of Design/OverSortDescent.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel Core.InductionEvery.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators.
Import ListNotations.
From CaTTExp Require Import Design.OverSortDescent.
Local Notation v := (@var name).
Local Notation path := (path n_cell).
Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).

Example base_signature : forallb (fun d => ok_ctx_ (Base d) && signature n_st n_cell Kernel.bare_same Kernel.multimap true 19 (Base d)) [true; false] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example lift_r_end : forallb (fun d => match lift_r_ty d with eqv (arrg _ x y _) _ r | eqv (eqv _ x y) _ r => forallb (fun '(a, b) => eqb_tm name Kernel.bare_same a b) [(x, v 20); (y, v 21); (r, v 22)] | _ => false end) [true; false] = true.
Proof. vm_compute. reflexivity. Qed.
