(* Examples of Core/FillImage.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Kernel Core.Desc Core.FibData Core.EquationCells Core.LastLifts Core.Fill.
Import ListNotations.
From CaTTExp Require Import Core.FillImage.
Local Abbreviation K := Fill.K.
Local Abbreviation T := Fill.T.
Local Notation Tm := (Tm K).
Local Notation v := (@var K).
Local Notation cell := (@rule Empty_set).
Local Notation st := (@structure Empty_set).
Local Notation path := (path cell).
Local Notation turn := (turn cell).
Local Notation pre_ := (pre_ cell).
Local Notation post_ := (post_ cell).
Local Notation assoc := (assoc cell).
Local Notation one_l := (one_l cell).
Local Notation one_r := (one_r cell).

Example back_t_ok : checks Dim (pf back_t) (eq_ty back_t) = true. Proof. vm_compute. reflexivity. Qed.
Example t_back_ok : checks Dim (pf t_back) (eqv (hom I I) (tm (cmp t_ back)) (unit_ star I)) = true. Proof. vm_compute. reflexivity. Qed.
