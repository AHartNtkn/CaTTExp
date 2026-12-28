(* Examples of Core/CircleFamilies.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianEquiv Core.LastLifts Core.ConstantTargets Core.Equations Core.TopGroupoid Core.CircleExamples Core.FamilyCases Core.FamilyMaps Core.FamilyOver.
Import ListNotations.
From CaTTExp Require Import Core.CircleFamilies.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation cmp := (@cmp name).
Local Notation mp := (@mp name).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (turn n_cell).
Local Notation same := (EquationCells.same n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation psig := (pull_sig (K := name)).
Local Notation csig := (ext_sig (K := name) true).

Example same_points : top_ = point /\ bang_ two = to_point two /\ Two top_ = two. Proof. vm_compute. repeat split; reflexivity. Qed.
