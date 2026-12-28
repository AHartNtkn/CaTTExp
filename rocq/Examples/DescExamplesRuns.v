(* Examples of Core/DescExamples.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Contract Core.Side Core.Cells Core.Maps Core.Definitions Core.Brep Core.Structures Core.Telescope Core.FibData Core.Desc.
Import ListNotations.
From CaTTExp Require Import Core.DescExamples.
Local Notation v := (@var name).

Example family_over_cylinder :
  let L := glued n_st n_cell (v 0) (v 1) (v 2) (v 1) (v 9) in let q := glued_map n_st n_cell (v 0) (v 1) (v 2) (v 1) (v 2) (v 9) (v 10) in
  (ck endo_ctx (endo_part 0) (hom (comma n_st L (cyl n_st (v 0)) q) L) && ck endo_ctx (endo_part 6) (eqv star (v 1) (pull n_st L (cyl n_st (v 0)) q (v 0) (end0 n_st (v 0))))
   && ck endo_ctx (endo_part 8) (eqv star (v 1) (pull n_st L (cyl n_st (v 0)) q (v 0) (end1 n_st (v 0))))) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example inverse_accepted : ck two_maps (with_map 21 22) (type_at 21 22) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example other_inverse_refused : ck two_maps (with_map 25 26) (type_at 25 26) = false. Proof. vm_cast_no_check (eq_refl false). Qed.
Example right_way_accepted : ck (g_ctx (G t_arr)) (arr_part 6) (arr_type 6) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example wrong_way_refused : closed_ok wrong_way = true /\ ck wrong_way (arr_part 6) (arr_type 6) = false. Proof. vm_compute. split; reflexivity. Qed.
