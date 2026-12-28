(* Uniqueness with control: the cell between two arrows with the same components can be chosen with a given image in X (ArrowControlU.v). *)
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
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE Core.BaseChange.ExactArrowF Core.BaseChange.ExactArrowG Core.BaseChange.ExactArrowH Core.BaseChange.ExactArrowI Core.BaseChange.ExactArrowJ Core.BaseChange.LaterInduction.
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB Core.BaseChange.ArrowControlC Core.BaseChange.ArrowControlD Core.BaseChange.ArrowControlE.
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG Core.BaseChange.ArrowControlH Core.BaseChange.ArrowControlI Core.BaseChange.ArrowControlJ Core.BaseChange.ArrowControlK Core.BaseChange.ArrowControlL Core.BaseChange.ArrowControlM.
From CaTTExp Require Import Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP.
Section Control.
Context (lam us ds ws : Tm name) (hx : exact_ lam us ds ws).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation Ld := (Ld lam). Local Notation ed := (ed ds).
Local Notation claim := (claim lam ds).
Local Notation hl := (hl_ _ _ _ _ hx). Local Notation hd := (hd_ _ _ _ _ hx).
Local Notation L1 := (L1 lam). Local Notation y1 := (y1 lam). Local Notation z0 := (z0 lam us ds ws).
Local Notation z0_ok := (z0_ok _ _ _ _ hx). Local Notation L1_ok := (L1_ok _ _ _ _ hx). Local Notation y1_ok := (y1_ok _ _ _ _ hx). Local Notation at_point := (at_point _ _ _ _ hx).
Definition r9 := Row 0 9. Definition r9' := Row 0 8 ++ [v 9].
Definition Z1 := eqv H_ (Ld r9) (v 8). Definition Z2 := QTy (v 8) (Ld r9) (v 11) (ed r9).
Definition Jc := jD ASl H_ (v 8) [Z1; Z2].
Definition A9 := eqv H_ (Ld r9') (v 9). Definition S9 := QTy (v 9) (Ld r9') (v 13) (ed r9').
(* a context with new entries on top still has the arrow at 8, or the one at 9 *)
Lemma pt G y l : ok_sub name T G (list_sub y) AS -> y = Row 0 8 ++ [l] -> ok_tm name T G (Ld y) H_ * ok_tm name T G (ed y) (eqv Tb (ldn (Ld y)) (ldn l)).
Proof. intros h ->. destruct (at_point G _ h eq_refl) as [a b]. split; [refine (ok_eq _ _ _ _ a _); clear; vmr|refine (ok_eq _ _ _ _ b _)]. generalize (Ld (Row 0 8 ++ [l])). clear. intros. vmr. Qed.
Lemma AS2_ok : ok_ctx name T (extend (extend AS H_) (eqv H_ (v 8) (v 9))). Proof. apply closed_sound. vmc. Qed.
Lemma Jc_ok : ok_ctx name T Jc * ok_ctx name T (extend (extend (extend AS H_) (eqv H_ (v 8) (v 9))) Z1).
Proof.
  assert (w1 : ok_ctx name T (extend (extend (extend AS H_) (eqv H_ (v 8) (v 9))) Z1)).
  { constructor; [exact AS2_ok|]. set (G := extend _ _). assert (s : ok_sub name T G (list_sub (Row 0 8 ++ [v 8])) AS) by (apply (args_known _ _ []); [vmc|exact tt]).
    destruct (pt G _ _ s eq_refl) as [a b]. exact (fst (pq_ty G (v 8) _ s a)). }
  split; [|exact w1]. change (ok_ctx name T (extend (extend (extend (extend AS H_) (eqv H_ (v 8) (v 9))) Z1) Z2)). constructor; [exact w1|].
  set (G := extend _ _). assert (s : ok_sub name T G (list_sub (Row 0 8 ++ [v 8])) AS) by (apply (args_known _ _ []); [vmc|exact tt]).
  destruct (pt G _ _ s eq_refl) as [a b]. refine (snd (pq_ty G (v 8) _ s a) _ _ _ b). exact (last_ok T _ Z1).
Qed.
Lemma A9_ty : ok_ty name T Jc A9 * ok_ty name T (extend Jc A9) S9.
Proof.
  destruct Jc_ok as [wJ _]. assert (s : ok_sub name T Jc (list_sub (Row 0 8 ++ [v 9])) AS) by (apply (args_known _ _ []); [vmc|exact tt]).
  destruct (pt Jc _ _ s eq_refl) as [a b]. pose proof (fst (pq_ty Jc (v 9) _ s a)) as t. split; [exact t|].
  assert (w : ok_ctx name T (extend Jc A9)) by (constructor; [exact wJ|exact t]).
  assert (s' : ok_sub name T (extend Jc A9) (list_sub (Row 0 8 ++ [v 9])) AS) by exact (wk_sub_any T Jc A9 _ _ wJ AS_ok s).
  destruct (pt _ _ _ s' eq_refl) as [a' b']. refine (snd (pq_ty _ (v 9) _ s' a') _ _ _ b'). exact (last_ok T Jc A9).
Qed.
End Control.
