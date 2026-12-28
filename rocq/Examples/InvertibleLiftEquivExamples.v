(* Examples of Core/InvertibleLiftEquiv.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift.
Import ListNotations.
From CaTTExp Require Import Core.InvertibleLiftEquiv.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).

Example same_maps : chi_ = to_R1 (chi_e L1_all) /\ back_ = to_L1 (back_e R1_all) /\ L_ = nt L1_all 0 /\ Ro_ = nt R1_all 0.
Proof. vm_compute. repeat split. Qed.
