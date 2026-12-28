(* Examples of Design/OverSortFunction.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators Design.OverSortFull Design.OverSortSum.
From CaTTExp Require Design.CartesianIdentity Design.AlongIdentity.
Import ListNotations.
From CaTTExp Require Import Design.OverSortFunction.
Local Notation v := (@var name).

Example fun_signature : ok_ctx_ fun_sig && last_signature 5 fun_sig = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example fun_rows : ok_last s_form 5 5 (sig fun_sig) && forallb (fun i => ok_last s_gen i 5 (sig fun_sig) && ok_last s_lift_cell i 5 (sig fun_sig)) [6; 7; 8] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example endo_context : ok_ctx_ Endo && star_signature 0 Endo = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example C_accepted : value_covariant 0 B0 Vc = true. Proof. vm_cast_no_check (eq_refl true). Qed.
