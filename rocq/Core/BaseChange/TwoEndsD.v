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
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints.
From CaTTExp Require Import Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderLadder Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.TwoArrowsA Core.BaseChange.TwoArrowsB.
From CaTTExp Require Import Core.BaseChange.EndsOnly Core.BaseChange.TwoEndsA.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac sames := match goal with |- Forall _ ?l => let l' := eval vm_compute in l in change l with l' end; repeat (apply Forall_cons; [first [assumption|match goal with h : _ = _ |- _ => exact h end|vm_compute; reflexivity]|]); apply Forall_nil.
Lemma a1'_sa q0_ q1_ q0_r q1_r : fst3 q0_ = fst3 q0_r -> fst3 q1_ = fst3 q1_r -> fst3 (a1' 0 q0_ q1_) = fst3 (a1' 1 q0_r q1_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold a1'. apply part_same; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma a1'_sb q0_ q1_ q0_r q1_r : snd3 q0_ = snd3 q0_r -> snd3 q1_ = snd3 q1_r -> snd3 (a1' 0 q0_ q1_) = snd3 (a1' 1 q0_r q1_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold a1'. apply part_same2; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma a2'_sa q0_ q1_ q0_r q1_r : fst3 q0_ = fst3 q0_r -> fst3 q1_ = fst3 q1_r -> fst3 (a2' 0 q0_ q1_) = fst3 (a2' 1 q0_r q1_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold a2'. apply part_same; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma a2'_sb q0_ q1_ q0_r q1_r : snd3 q0_ = snd3 q0_r -> snd3 q1_ = snd3 q1_r -> snd3 (a2' 0 q0_ q1_) = snd3 (a2' 1 q0_r q1_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold a2'. apply part_same2; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma a3'_sa q0_ q1_ q2_ q3_ q4_ q0_r q1_r q2_r q3_r q4_r : fst3 q0_ = fst3 q0_r -> fst3 q1_ = fst3 q1_r -> fst3 q2_ = fst3 q2_r -> fst3 q3_ = fst3 q3_r -> fst3 q4_ = fst3 q4_r -> fst3 (a3' 0 q0_ q1_ q2_ q3_ q4_) = fst3 (a3' 1 q0_r q1_r q2_r q3_r q4_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?], q4_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold a3'. apply part_same; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma a3'_sb q0_ q1_ q2_ q3_ q4_ q0_r q1_r q2_r q3_r q4_r : snd3 q0_ = snd3 q0_r -> snd3 q1_ = snd3 q1_r -> snd3 q2_ = snd3 q2_r -> snd3 q3_ = snd3 q3_r -> snd3 q4_ = snd3 q4_r -> snd3 (a3' 0 q0_ q1_ q2_ q3_ q4_) = snd3 (a3' 1 q0_r q1_r q2_r q3_r q4_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?], q4_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold a3'. apply part_same2; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma b1'_sa q0_ q1_ q0_r q1_r : fst3 q0_ = fst3 q0_r -> fst3 q1_ = fst3 q1_r -> fst3 (b1' 0 q0_ q1_) = fst3 (b1' 1 q0_r q1_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold b1'. apply part_same; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma b1'_sb q0_ q1_ q0_r q1_r : snd3 q0_ = snd3 q0_r -> snd3 q1_ = snd3 q1_r -> snd3 (b1' 0 q0_ q1_) = snd3 (b1' 1 q0_r q1_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold b1'. apply part_same2; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma b2'_sa q0_ q1_ q2_ q3_ q4_ q0_r q1_r q2_r q3_r q4_r : fst3 q0_ = fst3 q0_r -> fst3 q1_ = fst3 q1_r -> fst3 q2_ = fst3 q2_r -> fst3 q3_ = fst3 q3_r -> fst3 q4_ = fst3 q4_r -> fst3 (b2' 0 q0_ q1_ q2_ q3_ q4_) = fst3 (b2' 1 q0_r q1_r q2_r q3_r q4_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?], q4_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold b2'. apply part_same; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma b2'_sb q0_ q1_ q2_ q3_ q4_ q0_r q1_r q2_r q3_r q4_r : snd3 q0_ = snd3 q0_r -> snd3 q1_ = snd3 q1_r -> snd3 q2_ = snd3 q2_r -> snd3 q3_ = snd3 q3_r -> snd3 q4_ = snd3 q4_r -> snd3 (b2' 0 q0_ q1_ q2_ q3_ q4_) = snd3 (b2' 1 q0_r q1_r q2_r q3_r q4_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?], q4_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold b2'. apply part_same2; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma a1_sa : fst3 (a1 0) = fst3 (a1 1). Proof. unfold a1. apply a1'_sa; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Lemma a1_sb : snd3 (a1 0) = snd3 (a1 1). Proof. unfold a1. apply a1'_sb; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Lemma a2_sa : fst3 (a2 0) = fst3 (a2 1). Proof. unfold a2. apply a2'_sa; [vm_compute; reflexivity|exact a1_sa]. Qed.
Lemma a2_sb : snd3 (a2 0) = snd3 (a2 1). Proof. unfold a2. apply a2'_sb; [vm_compute; reflexivity|exact a1_sb]. Qed.
Lemma a3_sa : fst3 (a3 0) = fst3 (a3 1). Proof. unfold a3. apply a3'_sa; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|exact a2_sa|vm_compute; reflexivity]. Qed.
Lemma a3_sb : snd3 (a3 0) = snd3 (a3 1). Proof. unfold a3. apply a3'_sb; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|exact a2_sb|vm_compute; reflexivity]. Qed.
Lemma b1_sa : fst3 (b1 0) = fst3 (b1 1). Proof. unfold b1. apply b1'_sa; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Lemma b1_sb : snd3 (b1 0) = snd3 (b1 1). Proof. unfold b1. apply b1'_sb; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Lemma b2_sa : fst3 (b2 0) = fst3 (b2 1). Proof. unfold b2. apply b2'_sa; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Lemma b2_sb : snd3 (b2 0) = snd3 (b2 1). Proof. unfold b2. apply b2'_sb; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
