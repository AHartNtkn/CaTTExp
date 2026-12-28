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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.TwoArrowsA Core.BaseChange.Cylinder2L.
From CaTTExp Require Import Core.BaseChange.Cylinder2F Core.BaseChange.TwoArrowsB Core.BaseChange.TwoArrowsC Core.BaseChange.PointLadders Core.BaseChange.PointLaddersE Core.BaseChange.TwoArrowsD Core.BaseChange.TwoArrowsE Core.BaseChange.EndsOnly.
From CaTTExp Require Import Core.BaseChange.TwoArrowsF Core.BaseChange.TwoArrowsH Core.BaseChange.LadderEnds0 Core.BaseChange.LadderEnds Core.BaseChange.TwoArrowsG Core.BaseChange.TwoEndsA Core.BaseChange.TwoEndsB Core.BaseChange.TwoEndsD.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
Import CaTTExp.Core.BaseChange.TwoArrowsB(zE,zY,zEp,zYi).
Import CaTTExp.Core.BaseChange.TwoArrowsA(zk).
Lemma cyd_sa : fst3 (cyd_ladder 0) = fst3 (cyd_ladder 1). Proof. exact cyl_sa. Qed.
Lemma cyd_sb : snd3 (cyd_ladder 0) = snd3 (cyd_ladder 1). Proof. exact cyl_sb. Qed.
Ltac alls := match goal with |- Forall _ ?l => let l' := eval vm_compute in l in change l with l' end; repeat (apply Forall_cons; [lazy beta delta [nth] iota; first [reflexivity|vm_compute; reflexivity]|]); apply Forall_nil.
Lemma aAG_s f1 f2 a1 b1 c1 c1' a2 b2 c2 c2' t : free BF t -> sub_ t (aAG 0 f1 f2 a1 b1 c1 a2 b2 c2) = sub_ t (aAG 1 f1 f2 a1 b1 c1' a2 b2 c2').
Proof. intros h. apply (free_at BF); [exact h|reflexivity|]. alls. Qed.
Lemma xDU_sa : fst3 (xDU 0) = fst3 (xDU 1).
Proof. unfold xDU, xD. rewrite !q3t_1. cbv beta. unfold aAGc. rewrite cyd_sa, cyd_sb. exact (aAG_s _ _ _ _ _ _ _ _ _ _ _ x3_fa). Qed.
Lemma xDU_sb : snd3 (xDU 0) = snd3 (xDU 1).
Proof. unfold xDU, xD. rewrite !q3t_2. cbv beta. unfold aAGc. rewrite cyd_sa, cyd_sb. exact (aAG_s _ _ _ _ _ _ _ _ _ _ _ x3_fb). Qed.
Lemma g3s_sa s : fst3 (g3s 0 s) = fst3 (g3s 1 s). Proof. change (sub_ (fst3 (cyd_ladder 0)) s = sub_ (fst3 (cyd_ladder 1)) s). now rewrite cyd_sa. Qed.
Lemma g3s_sb s : snd3 (g3s 0 s) = snd3 (g3s 1 s). Proof. change (sub_ (snd3 (cyd_ladder 0)) s = sub_ (snd3 (cyd_ladder 1)) s). now rewrite cyd_sb. Qed.
Lemma c1'_sa q0_ q1_ q2_ q3_ q0_r q1_r q2_r q3_r : fst3 q0_ = fst3 q0_r -> fst3 q1_ = fst3 q1_r -> fst3 q2_ = fst3 q2_r -> fst3 q3_ = fst3 q3_r -> fst3 (c1' (pf C2) 0 q0_ q1_ q2_ q3_) = fst3 (c1' (pf C2) 1 q0_r q1_r q2_r q3_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3. unfold c1'. apply part_same; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma c1'_sb q0_ q1_ q2_ q3_ q0_r q1_r q2_r q3_r : snd3 q0_ = snd3 q0_r -> snd3 q1_ = snd3 q1_r -> snd3 q2_ = snd3 q2_r -> snd3 q3_ = snd3 q3_r -> snd3 (c1' (pf C2) 0 q0_ q1_ q2_ q3_) = snd3 (c1' (pf C2) 1 q0_r q1_r q2_r q3_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3. unfold c1'. apply part_same2; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma c1_sa : fst3 (c1 0) = fst3 (c1 1). Proof. unfold c1. apply c1'_sa; [exact a3_sa|exact xDU_sa|exact b1_sa|exact b2_sa]. Qed.
Lemma c1_sb : snd3 (c1 0) = snd3 (c1 1). Proof. unfold c1. apply c1'_sb; [exact a3_sb|exact xDU_sb|exact b1_sb|exact b2_sb]. Qed.
Lemma m1'_sa q0_ q1_ q2_ q3_ q4_ q0_r q1_r q2_r q3_r q4_r : fst3 q0_ = fst3 q0_r -> fst3 q1_ = fst3 q1_r -> fst3 q2_ = fst3 q2_r -> fst3 q3_ = fst3 q3_r -> fst3 q4_ = fst3 q4_r -> fst3 (m1' (pf (dE' gE)) 0 q0_ q1_ q2_ q3_ q4_) = fst3 (m1' (pf (dE' gE)) 1 q0_r q1_r q2_r q3_r q4_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?], q4_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold m1'. apply part_same; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma m1'_sb q0_ q1_ q2_ q3_ q4_ q0_r q1_r q2_r q3_r q4_r : snd3 q0_ = snd3 q0_r -> snd3 q1_ = snd3 q1_r -> snd3 q2_ = snd3 q2_r -> snd3 q3_ = snd3 q3_r -> snd3 q4_ = snd3 q4_r -> snd3 (m1' (pf (dE' gE)) 0 q0_ q1_ q2_ q3_ q4_) = snd3 (m1' (pf (dE' gE)) 1 q0_r q1_r q2_r q3_r q4_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?], q4_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold m1'. apply part_same2; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma m2'_sa q0_ q1_ q2_ q3_ q4_ q0_r q1_r q2_r q3_r q4_r : fst3 q0_ = fst3 q0_r -> fst3 q1_ = fst3 q1_r -> fst3 q2_ = fst3 q2_r -> fst3 q3_ = fst3 q3_r -> fst3 q4_ = fst3 q4_r -> fst3 (m2' (pf (dX' gX)) 0 q0_ q1_ q2_ q3_ q4_) = fst3 (m2' (pf (dX' gX)) 1 q0_r q1_r q2_r q3_r q4_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?], q4_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold m2'. apply part_same; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma m2'_sb q0_ q1_ q2_ q3_ q4_ q0_r q1_r q2_r q3_r q4_r : snd3 q0_ = snd3 q0_r -> snd3 q1_ = snd3 q1_r -> snd3 q2_ = snd3 q2_r -> snd3 q3_ = snd3 q3_r -> snd3 q4_ = snd3 q4_r -> snd3 (m2' (pf (dX' gX)) 0 q0_ q1_ q2_ q3_ q4_) = snd3 (m2' (pf (dX' gX)) 1 q0_r q1_r q2_r q3_r q4_r).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?], q0_r as [[? ?] ?], q1_r as [[? ?] ?], q2_r as [[? ?] ?], q3_r as [[? ?] ?], q4_r as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold m2'. apply part_same2; [vm_compute; reflexivity|vm_compute; reflexivity|]. sames. Qed.
Lemma m1_sa : fst3 (m1 0) = fst3 (m1 1). Proof. unfold m1. apply m1'_sa; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|exact (g3s_sa dgE)]. Qed.
Lemma m1_sb : snd3 (m1 0) = snd3 (m1 1). Proof. unfold m1. apply m1'_sb; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|exact (g3s_sb dgE)]. Qed.
Lemma m2_sa : fst3 (m2 0) = fst3 (m2 1). Proof. unfold m2. apply m2'_sa; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|exact (g3s_sa dgX)]. Qed.
Lemma m2_sb : snd3 (m2 0) = snd3 (m2 1). Proof. unfold m2. apply m2'_sb; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|exact (g3s_sb dgX)]. Qed.
Lemma aZd_s t c1 c2 C q1 q2 q4 r1 r2 r4 : free BZ t -> fst3 q1 = fst3 r1 -> snd3 q1 = snd3 r1 -> fst3 q2 = fst3 r2 -> snd3 q2 = snd3 r2 -> fst3 q4 = fst3 r4 -> snd3 q4 = snd3 r4 ->
  sub_ t (aZd 0 c1 c2 C q1 q2 q4) = sub_ t (aZd 1 c1 c2 C r1 r2 r4).
Proof.
  destruct q1 as [[x1 y1] z1], q2 as [[x2 y2] z2], q4 as [[x4 y4] z4], r1 as [[x1' y1'] z1'], r2 as [[x2' y2'] z2'], r4 as [[x4' y4'] z4']. cbn [fst3 snd3 fst snd]. intros h <- <- <- <- <- <-.
  apply (free_at BZ); [exact h|reflexivity|]. alls.
Qed.
Theorem same_ends : fst3 (sZ 0) = fst3 (sZ 1) /\ snd3 (sZ 0) = snd3 (sZ 1).
Proof.
  unfold sZ. rewrite !q3t_1, !q3t_2. split; (apply aZd_s; [first [exact zsf_fa|exact zsf_fb]|exact m1_sa|exact m1_sb|exact m2_sa|exact m2_sb|exact c1_sa|exact c1_sb]).
Qed.
