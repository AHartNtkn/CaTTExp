(* Examples of Core/InvertibleLift.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples.
Import ListNotations.
From CaTTExp Require Import Core.InvertibleLift.
Local Notation Tm := (Tm K).
Local Notation v := (@var K).
Local Notation v := (@var name).

(* Refused: the same c for a φ with φ̄ but without h, with φ̄ in the place of h *)
Example without_h_refused : ck D (triv_c n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 7)) (lift_over n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 4) (v 7) l_) = false.
Proof. vm_compute. reflexivity. Qed.
