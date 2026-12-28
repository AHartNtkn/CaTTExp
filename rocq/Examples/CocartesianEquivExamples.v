(* Examples of Core/CocartesianEquiv.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts.
Import ListNotations.
From CaTTExp Require Import Core.CocartesianEquiv.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).

(* The coherences end at the parts of the round trip, as terms *)
Example k_literal b : at_args (k2 b (V 11)) = nt (round b gen_l) 4. Proof. destruct b; vm_compute; reflexivity. Qed.
Example r_literal b : at_args (r2 b (V 11) (V 12)) = nt (round b gen_l) 5. Proof. destruct b; vm_compute; reflexivity. Qed.
