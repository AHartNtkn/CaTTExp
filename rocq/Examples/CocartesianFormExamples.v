(* Examples of Core/CocartesianForm.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples.
Import ListNotations.
From CaTTExp Require Import Core.CocartesianForm.
Local Notation v := (@var name).

Example below_covered : signature (K := name) n_st Kernel.rule Kernel.bare_same Kernel.multimap false 7 below_sig = true. Proof. reflexivity. Qed.
