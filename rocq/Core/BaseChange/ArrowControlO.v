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
From CaTTExp Require Import Core.BaseChange.ArrowControlN.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN.
Section Control.
Context (lam us ds ws : Tm name) (hx : exact_ lam us ds ws).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation Ld := (Ld lam). Local Notation ed := (ed ds).
Local Notation claim := (claim lam ds).
Local Notation hl := (hl_ _ _ _ _ hx). Local Notation hd := (hd_ _ _ _ _ hx).
Local Notation L1 := (L1 lam). Local Notation y1 := (y1 lam). Local Notation z0 := (z0 lam us ds ws).
Local Notation z0_ok := (z0_ok _ _ _ _ hx). Local Notation L1_ok := (L1_ok _ _ _ _ hx). Local Notation y1_ok := (y1_ok _ _ _ _ hx). Local Notation at_point := (at_point _ _ _ _ hx).
Lemma K2 : {p : Tm name & {c : Tm name & (ok_tm name T AS p (eqv H_ (Ld y1) L1) * ok_tm name T AS c (QTy L1 (Ld y1) p (ed y1)))%type}}.
Proof.
  destruct (CaTTExp.Core.BaseChange.ArrowControlE.K1 _ _ hl hd AS z0 eq_refl z0_ok) as [p [q [hp hq]]]. destruct (claim_is _ _ _ _ hx L1 (lup (v 8)) (uq us q0) (ldn (v 8)) (dq q0) (nth 10 q0 (v 0)) (wrq lam us ds ws q0) p) as [e1 e2].
  fold z0 in e1, e2. rewrite e1 in hp. rewrite e2 in hq. rewrite q0_is in hp, hq. fold y1 L1 in hp, hq. destruct (at_point AS y1 y1_ok eq_refl) as [a b]. destruct L1_ok as [c d]. exists p.
  assert (a' : ok_tm name T AS (Ld y1) H_) by (refine (ok_eq _ _ _ _ a _); clear; vmr).
  assert (b' : ok_tm name T AS (ed y1) (eqv Tb (ldn (Ld y1)) (ldn L1))) by (refine (ok_eq _ _ _ _ b _); generalize (Ld y1); unfold y1; generalize L1; clear; intros; vmr).
  destruct (cwd_at AS L1 (Ld y1) p y1_ok a' hp) as [w1 w2]. assert (w3 : ok_tm name T AS (ldn L1) Tb * ok_tm name T AS (ldn (v 8)) Tb).
  { split; [exact (snd (cwd_at AS L1 L1 _ y1_ok c (InductionEvery.refl_ok n_cell T (Kernel.kernel_globular _ _) (Kernel.same_head_refl _ (fun a : Empty_set => match a with end)) AS H_ L1 AS_ok (typed_type name T _ _ _ AS_ok c) eq_refl c)))|apply ctm_sound; clear; vmc]. }
  destruct w3 as [w3 w4]. unfold T3 in hq.
  assert (o : ok_sub name T AS (list_sub (frd ++ [ldn (Ld y1); ldn L1; ldn (v 8); cwd (Ld y1) L1 p; ed y1; dq q0; q])) (ctx_of Drc)).
  { revert w1 w2 w3 w4 b' d hq. generalize (Ld y1) (ed y1) (dq q0) L1. clear. intros L e f l w1 w2 w3 w4 b' d hq. apply (args_known _ _ [4; 5; 6; 7; 8; 9; 10]); [vmc|].
    refine (ok_eq _ _ _ _ w2 _, (ok_eq _ _ _ _ w3 _, (ok_eq _ _ _ _ w4 _, (ok_eq _ _ _ _ w1 _, (ok_eq _ _ _ _ b' _, (ok_eq _ _ _ _ d _, (ok_eq _ _ _ _ hq _, tt))))))); vmr. }
  exists (sub_ rc_ (frd ++ [ldn (Ld y1); ldn L1; ldn (v 8); cwd (Ld y1) L1 p; ed y1; dq q0; q])). split; [exact hp|].
  refine (puts _ _ _ _ _ _ (fst rc_ok) o (snd rc_ok) _). generalize (Ld y1) (ed y1) (dq q0) L1. clear. intros. vmr.
Qed.
End Control.
