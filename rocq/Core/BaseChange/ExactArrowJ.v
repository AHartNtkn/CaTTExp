(* Existence: an arrow of the base change with exactly the given components (`exact_arrow` in ExactArrow.v). *)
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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.MoveArrowA.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
From CaTTExp Require Import Core.CircleLoops Core.CellsByPoints Core.BaseChange.ThirdValue Core.BaseChange.ThirdValueAt Core.BaseChangeArrow Core.BaseChange.ThirdChoice Core.BaseChange.MoveArrowA Core.BaseChange.MoveArrow.
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC Core.BaseChange.ExactArrowA Core.BaseChange.ExactArrowB Core.BaseChange.EndsOnly Core.BaseChange.ExactArrowC Core.BaseChange.MoveArrowEnds.
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE Core.BaseChange.ExactArrowF Core.BaseChange.ExactArrowG Core.BaseChange.ExactArrowH Core.BaseChange.ExactArrowI.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Definition p1_ (R : led) := pf (ls R). Definition p2_ (R : led) := pf (lt_ R).
Lemma fr_K : eEa (p1_ AK) = turn (mf (v 6)) /\ eEb (p2_ AK) = turn (mf (v 7)). Proof. split; vmr. Qed.
Lemma fr_a l u d : eEa (p1_ (Rga l u d)) = Rf (v 6) /\ eEb (p2_ (Rga l u d)) = Rf (v 7). Proof. split; vmr. Qed.
Lemma fr_m l u d : eEa (p1_ (Rgm l u d)) = Rmt (v 6) /\ eEb (p2_ (Rgm l u d)) = Rmt (v 7). Proof. split; vmr. Qed.
Lemma last_ l u d l' u' d' lm um dm A B C x y cB zx zy x0 y0 cF zx0 zy0 : okL (Rga l u d) -> okL (Rgm lm um dm) -> okL (Rga l' u' d') -> tok AL AK (Rga l u d) (A, B, C) ->
  tok AL (Rgm lm um dm) (Rga l u d) (x, y, cB) -> endc (v 6) A x zx -> endc (v 7) B y zy -> tok AL (Rgm lm um dm) (Rga l' u' d') (x0, y0, cF) -> endc (v 6) (A0f (v 6)) x0 zx0 -> endc (v 7) (A0f (v 7)) y0 zy0 ->
  {w : Tm name & ok_tm name T AL w (lsw AK (Rga l' u' d') (A0f (v 6)) (A0f (v 7)))}.
Proof.
  intros o1 om o2 h1 h2 k1 k2 h3 k3 k4. destruct Zt_ok as [z1 z2]. pose proof (A0f_ok (v 6) (inl eq_refl)) as a1. pose proof (A0f_ok (v 7) (inr eq_refl)) as a2.
  pose proof eta_K as eK. pose proof (eta_a l u d) as eP. pose proof (eta_a l' u' d') as eO. pose proof (eta_m lm um dm) as eM. destruct fr_K as [q1 q2], (fr_a l u d) as [q3 q4], (fr_a l' u' d') as [q5 q6], (fr_m lm um dm) as [q7 q8].
  unfold endc in *. rewrite <- ?q1, <- ?q3, <- ?q7 in z1, k1. rewrite <- ?q2, <- ?q4, <- ?q8 in z2, k2. rewrite <- q1, <- q5 in a1. rewrite <- q2, <- q6 in a2. rewrite <- ?q1, <- ?q5, <- ?q7 in k3. rewrite <- ?q2, <- ?q6, <- ?q8 in k4.
  clear q1 q2 q3 q4 q5 q6 q7 q8. pose proof okL_K as oK. unfold okL in *. fold (p1_ AK) (p2_ AK) in oK.
  set (K := AK) in *. set (P := Rga l u d) in *. set (O := Rga l' u' d') in *. set (M := Rgm lm um dm) in *. rewrite eK, eO. rewrite eK, eP in h1. rewrite eM, eP in h2. rewrite eM, eO in h3. clear eK eP eO eM.
  exact (asm_ (p1_ K) (p2_ K) (lw K) (p1_ P) (p2_ P) (lw P) (p1_ M) (p2_ M) (lw M) (p1_ O) (p2_ O) (lw O) A B C _ _ x y zx zy cB x0 y0 zx0 zy0 cF _ _ oK o1 om o2 h1 z1 z2 h2 k1 k2 a1 a2 h3 k3 k4).
Qed.
