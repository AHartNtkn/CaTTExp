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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderUnique Core.BaseChange.CylinderLadder Core.BaseChange.Ladders.
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.PointLadders Core.BaseChange.PointLaddersA Core.BaseChange.PointLaddersB Core.BaseChange.PointLaddersC Core.BaseChange.PointLaddersD Core.BaseChange.PointLaddersE Core.BaseChange.EndsOnly.
Definition BZ := [8; 12; 21; 24; 27; 30; 33; 34; 37; 40].
Ltac frees := match goal with |- Forall _ ?l => let l' := eval vm_compute in l in change l with l' end; repeat (apply Forall_cons; [first [assumption|match goal with h : free _ ?a |- free _ ?b => change (free BZ a); exact h end|apply free_vm; vmc]|]); apply Forall_nil.
Lemma zs1'_fa q0_ q1_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 (zs1' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs1'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs1'_fb q0_ q1_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 (zs1' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs1'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs2'_fa q0_ q1_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 (zs2' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs2'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs2'_fb q0_ q1_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 (zs2' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs2'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs3'_fa q0_ q1_ q2_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 q2_) -> free BZ (fst3 (zs3' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zs3'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs3'_fb q0_ q1_ q2_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 q2_) -> free BZ (snd3 (zs3' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zs3'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs4'_fa q0_ q1_ q2_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 q2_) -> free BZ (fst3 (zs4' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zs4'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs4'_fb q0_ q1_ q2_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 q2_) -> free BZ (snd3 (zs4' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zs4'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs5'_fa q0_ q1_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 (zs5' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs5'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs5'_fb q0_ q1_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 (zs5' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs5'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs6'_fa q0_ q1_ q2_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 q2_) -> free BZ (fst3 (zs6' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zs6'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs6'_fb q0_ q1_ q2_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 q2_) -> free BZ (snd3 (zs6' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zs6'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs7'_fa q0_ q1_ q2_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 q2_) -> free BZ (fst3 (zs7' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zs7'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs7'_fb q0_ q1_ q2_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 q2_) -> free BZ (snd3 (zs7' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zs7'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs8'_fa q0_ q1_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 (zs8' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs8'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs8'_fb q0_ q1_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 (zs8' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs8'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs9'_fa q0_ q1_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 (zs9' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs9'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zs9'_fb q0_ q1_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 (zs9' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold zs9'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zsa'_fa q0_ : free BZ (fst3 q0_) -> free BZ (fst3 (zsa' q0_)).
Proof. destruct q0_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0. unfold zsa'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zsa'_fb q0_ : free BZ (snd3 q0_) -> free BZ (snd3 (zsa' q0_)).
Proof. destruct q0_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0. unfold zsa'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zsb'_fa q0_ q1_ q2_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 q2_) -> free BZ (fst3 (zsb' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zsb'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zsb'_fb q0_ q1_ q2_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 q2_) -> free BZ (snd3 (zsb' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zsb'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
