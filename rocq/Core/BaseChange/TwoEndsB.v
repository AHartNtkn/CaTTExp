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
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.CylinderLadder Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.Cylinder2L Core.BaseChange.EndsOnly Core.BaseChange.TwoEndsC.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Lemma zg0_same : zg0a 0 = zg0a 1.
Proof. rewrite !zg0_form. apply sub_same; [vm_compute; reflexivity|]. unfold uDA. posl. all: first [exact C0_same|reflexivity]. Qed.
Lemma zg1_same : zg1a 0 = zg1a 1.
Proof. rewrite !zg1_form. apply sub_same; [vm_compute; reflexivity|]. unfold uDA. posl. all: first [exact C1_same|reflexivity]. Qed.
Ltac sames := match goal with |- Forall _ ?l => let l' := eval vm_compute in l in change l with l' end; repeat (apply Forall_cons; [first [assumption|match goal with h : _ = _ |- _ => exact h end|vm_compute; reflexivity]|]); apply Forall_nil.
Lemma cyd_ladder'_sa q0 q1 q2 q3 r0 r1 r2 r3 : fst3 q0 = fst3 r0 -> fst3 q1 = fst3 r1 -> fst3 q2 = fst3 r2 -> fst3 q3 = fst3 r3 -> fst3 (cyd_ladder' 0 q0 q1 q2 q3) = fst3 (cyd_ladder' 1 r0 r1 r2 r3).
Proof. destruct q0 as [[? ?] ?], q1 as [[? ?] ?], q2 as [[? ?] ?], q3 as [[? ?] ?], r0 as [[? ?] ?], r1 as [[? ?] ?], r2 as [[? ?] ?], r3 as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3. unfold cyd_ladder', zyes, zyss. apply part_same; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma cyl_sa : fst3 (cyd_ladder' 0 (zye3 0) (zye4 0) (zye2 0) (zyq1 0)) = fst3 (cyd_ladder' 1 (zye3 1) (zye4 1) (zye2 1) (zyq1 1)).
Proof. apply cyd_ladder'_sa; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|exact zg0_same]. Qed.
Lemma cyd_ladder'_sb q0 q1 q2 q3 r0 r1 r2 r3 : snd3 q0 = snd3 r0 -> snd3 q1 = snd3 r1 -> snd3 q2 = snd3 r2 -> snd3 q3 = snd3 r3 -> snd3 (cyd_ladder' 0 q0 q1 q2 q3) = snd3 (cyd_ladder' 1 r0 r1 r2 r3).
Proof. destruct q0 as [[? ?] ?], q1 as [[? ?] ?], q2 as [[? ?] ?], q3 as [[? ?] ?], r0 as [[? ?] ?], r1 as [[? ?] ?], r2 as [[? ?] ?], r3 as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3. unfold cyd_ladder', zyes, zyss. apply part_same2; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma cyl_sb : snd3 (cyd_ladder' 0 (zye3 0) (zye4 0) (zye2 0) (zyq1 0)) = snd3 (cyd_ladder' 1 (zye3 1) (zye4 1) (zye2 1) (zyq1 1)).
Proof. apply cyd_ladder'_sb; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|exact zg1_same]. Qed.
