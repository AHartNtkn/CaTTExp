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
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* The theorem *)
Definition uE := sub_ (pf jeps0) (Row 0 5). Definition uA := sub_ (sub_ jet jea) (Row 0 5). Definition uB := sub_ (sub_ jetd jea) (Row 0 5).
Lemma r5_ok : ok_sub name T AL (list_sub (Row 0 5)) P5. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma unit_values_ e q : ok_tm name T P5 e (typ PSe 5 (Row 0 5 ++ [e; q])) -> ok_tm name T P5 q (typ PSe 6 (Row 0 5 ++ [e; q])) ->
  let e' := sub_ e (Row 0 5) in let a := sub_ (sub_ jet (Row 0 5 ++ [e; q])) (Row 0 5) in let b := sub_ (sub_ jetd (Row 0 5 ++ [e; q])) (Row 0 5) in let s := Row 0 5 ++ [e'; a; b] in
  ok_tm name T AL e' (typ Pj 5 s) * ok_tm name T AL a (typ Pj 6 s) * ok_tm name T AL b (typ Pj 7 s).
Proof.
  intros de dq e' a b s. assert (o : ok_sub name T P5 (list_sub (Row 0 5 ++ [e; q])) PSe) by (apply (args_known _ _ [5; 6]); [clear; vmc|exact (de, (dq, tt))]).
  split; [split|].
  - refine (puts _ P5 _ _ _ _ P5_ok r5_ok de _). clear. vmr.
  - refine (puts _ P5 _ _ _ _ P5_ok r5_ok (puts _ PSe _ _ _ _ PSe_ok o unit_value eq_refl) _). clear. vmr.
  - refine (puts _ P5 _ _ _ _ P5_ok r5_ok (puts _ PSe _ _ _ _ PSe_ok o unit_value_down eq_refl) _). clear. vmr.
Qed.
Lemma units_ : ok_tm name T AL uE (typ Pj 5 (Row 0 5 ++ [uE; uA; uB])) * ok_tm name T AL uA (typ Pj 6 (Row 0 5 ++ [uE; uA; uB])) * ok_tm name T AL uB (typ Pj 7 (Row 0 5 ++ [uE; uA; uB])).
Proof. exact (unit_values_ _ _ jeps0_ok jful_ok). Qed.
