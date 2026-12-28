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
(* the types of the pair for an arrow l at 8 *)
Definition DQl := ASl ++ [H_; eqv H_ (v 9) (v 8); eqv Tb (ldn (v 9)) (ldn (v 8))].
Lemma DQ_ok : ok_ctx name T (extend (ctx_of DQl) (QTy (v 8) (v 9) (v 10) (v 11))). Proof. apply closed_sound. vmc. Qed.
Lemma pq_ty G l L : ok_sub name T G (list_sub (Row 0 8 ++ [l])) AS -> ok_tm name T G L H_ -> ok_ty name T G (eqv H_ L l) *
  (forall p e, ok_tm name T G p (eqv H_ L l) -> ok_tm name T G e (eqv Tb (ldn L) (ldn l)) -> ok_ty name T G (QTy l L p e)).
Proof.
  intros h a. pose proof DQ_ok as w. inversion w as [|? ? w1 t1]; subst. inversion w1 as [|? ? w2 t2]; subst. inversion w2 as [|? ? w3 t3_]; subst.
  assert (o : ok_sub name T G (list_sub (Row 0 8 ++ [l; L])) (extend AS H_)).
  { change (ok_sub name T G (sub_extend (list_sub (Row 0 8 ++ [l])) L) (extend AS H_)). constructor; [exact h|]. refine (ok_eq _ _ _ _ a _). clear. vmr. }
  split.
  - assert (e : subst_ty (eqv H_ (v 9) (v 8)) (list_sub (Row 0 8 ++ [l; L])) = eqv H_ L l) by (clear; vmr). rewrite <- e. exact (ty_subst name T _ _ _ o (ctx_scope name T _ w3) _ t3_).
  - intros p e b c. assert (o2 : ok_sub name T G (list_sub (Row 0 8 ++ [l; L; p; e])) (ctx_of DQl)).
    { change (ok_sub name T G (sub_extend (sub_extend (list_sub (Row 0 8 ++ [l; L])) p) e) (extend (extend (extend AS H_) (eqv H_ (v 9) (v 8))) (eqv Tb (ldn (v 9)) (ldn (v 8))))). constructor; [constructor; [exact o|]|].
      - refine (ok_eq _ _ _ _ b _). clear. vmr.
      - refine (ok_eq _ _ _ _ c _). clear. vmr. }
    assert (e0 : subst_ty (QTy (v 8) (v 9) (v 10) (v 11)) (list_sub (Row 0 8 ++ [l; L; p; e])) = QTy l L p e) by (clear; vmr). rewrite <- e0. exact (ty_subst name T _ _ _ o2 (ctx_scope name T _ w1) _ t1).
Qed.
Section Control.
Context (lam us ds ws : Tm name) (hx : exact_ lam us ds ws).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation Ld := (Ld lam). Local Notation ed := (ed ds).
Local Notation claim := (claim lam ds).
Local Notation hl := (hl_ _ _ _ _ hx). Local Notation hd := (hd_ _ _ _ _ hx).
Local Notation L1 := (L1 lam). Local Notation y1 := (y1 lam). Local Notation z0 := (z0 lam us ds ws).
Local Notation z0_ok := (z0_ok _ _ _ _ hx). Local Notation L1_ok := (L1_ok _ _ _ _ hx). Local Notation y1_ok := (y1_ok _ _ _ _ hx). Local Notation at_point := (at_point _ _ _ _ hx).
Definition aCC := q0 ++ [L1; uq us q0; dq q0; wrq lam us ds ws q0; v 8; rx; ry; refl_ n_cell Tz kz].
Lemma aCC_ok : ok_sub name T AS (list_sub aCC) CC.
Proof.
  destruct L1_ok as [a c]. assert (b : ok_tm name T AS (uq us q0) (eqv Ta (lup L1) (lup (v 8)))) by (refine (puts _ _ _ _ _ _ AL_ok q0_ok (snd (fst (fst hx))) _); unfold ArrowControlN.L1, ArrowControlC.Lq; generalize lam; clear; intros; vmr).
  assert (d : ok_tm name T AS (wrq lam us ds ws q0) (eqv Tz (kn L1 (lup (v 8)) (ldn (v 8)) (uq us q0) (dq q0)) kz)).
  { refine (puts _ _ _ _ _ _ AL_ok q0_ok (wr_ok _ _ _ _ hx) _). unfold ArrowControlN.L1, ArrowControlC.Lq, ArrowControlC.dq, uq. generalize lam us ds. clear. intros. veq. }
  apply (args_known _ _ [11; 12; 13; 14]); [clear; vmc|]. refine (ok_eq _ _ _ _ a _, (ok_eq _ _ _ _ b _, (ok_eq _ _ _ _ c _, (ok_eq _ _ _ _ d _, tt)))); unfold aCC; generalize L1 (uq us q0) (dq q0) (wrq lam us ds ws q0); clear; intros; first [veq|vmr].
Qed.
Lemma x_here : {x : Tm name & ok_tm name T AS x (eqv H_ L1 (v 8))}.
Proof. destruct same_here as [t h]. exists (sub_ t aCC). refine (puts _ _ _ _ _ _ CC_ok aCC_ok h _). unfold aCC. generalize L1 (uq us q0) (dq q0) (wrq lam us ds ws q0). clear. intros. vmr. Qed.
End Control.
