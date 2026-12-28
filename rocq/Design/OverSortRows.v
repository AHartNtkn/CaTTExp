(* Rows of (X over ⋆;  z : ⊤ → X over N), continued from Design/OverSortExamples.v: (lift) at z and at the cell
   o_z, (unit) and (nat). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples.
Import ListNotations.
Local Notation v := (@var name).
Example lift_z : ok_row s_lift_cell 11 2 (sig E1) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* o_z: the map N → E and its cell over X *)
Example lift_oz : forallb (fun i => ok_row s_lift_cell i 2 (sig E1)) [12; 13] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* (unit) at C := ([τ]_X ≡ h_X): two morphisms out of the first structure agree at X *)
Definition Cunit : Ty name := eqv (arr star (at_head n_st s_form true 2 2 (sig_ix E1) (ids 2)) (v 2)) (lift_at true 2 E1 2) (uhx 2 E1 2).
Example unit_row : ok_row s_unit 0 2 (d_ctx E1 [] (d_ty Cunit d_nil)) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* (nat) at C := (E_σ ▸ X_τ). Its premise uses that 1_σ preserves El *)
Example nat_row : ok_row s_nat 0 2 (d_ctx E1 [] (d_ty (arr star (v 3) (v 17)) d_nil)) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example beta_rows : ok_row s_unit_beta 0 2 (d_ctx E1 [] (d_ty Cunit d_nil)) && ok_row s_nat_beta 0 2 (d_ctx E1 [] (d_ty (arr star (v 3) (v 17)) d_nil)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
