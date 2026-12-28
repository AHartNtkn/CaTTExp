(* Examples of Core/Fill.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Kernel Core.Desc Core.FibData Core.EquationCells.
From CaTTExp Require Core.FillRows Core.FillFormers.
Import ListNotations.
From CaTTExp Require Import Core.Fill.
Local Notation Tm := (Tm K).
Local Notation v := (@var K).
Local Notation cell := (@rule Empty_set).
Local Notation st := (@structure Empty_set).
Local Abbreviation all f := (f st cell (@multimap Empty_set) (@shape Empty_set) (@product Empty_set) (@cone_list Empty_set)).

Example im_ok : forallb (fun k => checks im_arity (im k (v 0) (v 1) (v 2)) (im_type k))
  [im_form; im_to; im_eta; im_eta_over; im_join; im_join_over] = true.
Proof. vm_compute. reflexivity. Qed.
