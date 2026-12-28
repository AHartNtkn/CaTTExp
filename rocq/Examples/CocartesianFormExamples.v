(* Examples of Core/CocartesianForm.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples.
Import ListNotations.
From CaTTExp Require Import Core.CocartesianForm.
Local Notation Tm := (Tm K).
Local Notation Ty := (Ty K).
Local Notation Ctx := (Ctx K).
Local Notation v := (@var K).
Local Notation under := (FibData.under cell).
Local Notation Lo := (FibData.Lo st).
Local Notation out_head := (FibData.out_head st).
Local Notation Ro := (FibData.Ro st).
Local Notation cocart_head := (FibData.cocart_head st).
Local Notation chi_r := (FibData.chi_r cell).
Local Notation v := (@var name).

Example below_covered : signature (K := name) n_st Kernel.rule Kernel.bare_same Kernel.multimap false 7 below_sig = true. Proof. reflexivity. Qed.
