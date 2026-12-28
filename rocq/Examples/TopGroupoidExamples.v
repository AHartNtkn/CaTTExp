(* Examples of Core/TopGroupoid.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.CarrierData Core.Multimap Core.ShapeInputs Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.InvertibleLiftEquiv Core.GroupoidFibrations.
Import ListNotations.
From CaTTExp Require Import Core.TopGroupoid.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Ltac computed := apply ck_tm; vm_cast_no_check (eq_refl true).

(* It is a fibration A → ⊤ *)
Example every_object_map : map (sub_lookup (compose fibration over_top)) [0; 1; 2] = [top_; v 0; bang_ (v 0)].
Proof. vm_compute. reflexivity. Qed.
