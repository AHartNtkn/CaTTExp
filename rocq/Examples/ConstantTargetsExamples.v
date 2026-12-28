(* Examples of Core/ConstantTargets.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.LastLifts.
Import ListNotations.
From CaTTExp Require Import Core.ConstantTargets.
Local Notation Tm := (Tm K).
Local Notation Ty := (Ty K).
Local Notation Ctx := (Ctx K).
Local Notation v := (@var K).
Local Notation under := (FibData.under cell).
Local Notation name := (Kernel.head Empty_set).
Local Notation v := (@var name).
Local Notation n_st := (@Kernel.structure Empty_set).
Local Notation n_cell := (@Kernel.rule Empty_set).
Local Notation T := Kernel.bare_kernel.

Example constant_ok : checks name T 60 mor2 (constant n_st 4 pre2 (hom (NW 4 5) (v 3)) (row 0 6) (row 6 2) (row 8 2) (v 10))
  (eqv (hom (NW 4 5) (v 3)) (along n_st 4 pre2 (hom (NW 4 5) (v 3)) (row 0 6) (row 6 2) (row 8 2) (v 10)) (v 10)) = true.
Proof. vm_compute. reflexivity. Qed.
