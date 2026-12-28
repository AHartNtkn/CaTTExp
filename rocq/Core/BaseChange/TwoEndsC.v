(* The ends of an equation of ladders do not depend on the arrows, and agree for two parallel arrows. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.Desc Core.DescExamples Core.CocartesianForm.
From CaTTExp Require Import Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.Equations Core.InductionEvery Core.PointMorphisms Core.OverIdentity.
From CaTTExp Require Import Core.BaseChange.ProblemCells Core.BaseChange.SolveCoherences.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (Equations.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.PointIsLift Core.BaseChange.Cylinder Core.BaseChange.CylinderArrow Core.BaseChange.Ladders.
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.CylinderLadder Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.Cylinder2L Core.BaseChange.EndsOnly.
Definition dG0 i := nt (match iee with former _ _ s => (fix go (s : Sub name) := match s with sub_empty => [] | sub_extend s t => go s ++ [t] end) s | _ => [] end) (if Nat.eqb i 0 then 10 else 12).
Lemma zg0_form a : zg0a a = sub_ (dG0 0) (uDA (l17d a)). Proof. reflexivity. Qed.
Lemma zg1_form a : zg1a a = sub_ (dG0 1) (uDA (l17d a)). Proof. reflexivity. Qed.
Ltac posl := match goal with |- Forall _ ?l => let l' := eval vm_compute in l in change l with l' end; repeat (apply Forall_cons); [..|apply Forall_nil].
Lemma C0_same : uDA (C0d 0) = uDA (C0d 1).
Proof. unfold uDA. unfold C0d. apply sub_same; [vm_compute; reflexivity|]. posl. all: reflexivity. Qed.
Lemma C1_same : uDA (C1d 0) = uDA (C1d 1).
Proof. unfold uDA. unfold C1d. apply sub_same; [vm_compute; reflexivity|]. posl. all: reflexivity. Qed.
