(* Examples of Design/OverSortSum.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators Design.OverSortFull.
Import ListNotations.
From CaTTExp Require Import Design.OverSortSum.
Local Notation v := (@var name).

Example pairs_signature : ok_ctx_ pairs_sig && last_signature 9 pairs_sig = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example pairs_rows : ok_last s_form 9 9 (sig pairs_sig) && forallb (fun i => ok_last s_gen i 9 (sig pairs_sig)) [10; 11] && forallb (fun i => ok_last s_lift_cell i 9 (sig pairs_sig)) [10; 11] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
