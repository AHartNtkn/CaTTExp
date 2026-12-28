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
From CaTTExp Require Import Core.BaseChange.ExactArrowD.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Definition Rga l u d := ARg (AA l) (Uof l u) (Dof l d).
Definition Rgm l u d := let i := aw (v 5) jP (m_t (v 6)) (m_t (v 7)) l in ARg i (lde (v 5) (v 0) (ai (wh i jup)) (v 8) (turn (m6 (v 6))) (turn (m6 (v 7))) u) (lde (v 5) (v 3) (ai (wh i jdn)) (v 9) (turn (m7 (v 6))) (turn (m7 (v 7))) d).
Definition fL i j w := lde (v 5) (v 1) (lr AK) (lr' AK) (eqn (v 5) (v 1) (lhs (ls AK)) (rhs (ls AK)) i) (eqn (v 5) (v 1) (lhs (lt_ AK)) (rhs (lt_ AK)) j) w.
Definition eta (R : led) := fL (pf (ls R)) (pf (lt_ R)) (lw R).
Lemma eta_K : AK = eta AK. Proof. vmr. Qed.
Lemma eta_a l u d : Rga l u d = eta (Rga l u d). Proof. vmr. Qed.
Lemma eta_m l u d : Rgm l u d = eta (Rgm l u d). Proof. vmr. Qed.
Definition okL (R : led) := okl AL (v 5) (v 1) (lhs (ls AK)) (lhs (lt_ AK)) (lr AK) (rhs (ls AK)) (rhs (lt_ AK)) (lr' AK) (pf (ls R)) (pf (lt_ R)) (lw R).
Lemma okL_K : okL AK. Proof. repeat split; apply ctm_sound; vmc. Qed.
(* over QX *)
Lemma okq : (let R := ARg qi qU qD in ok_tm name T QX (pf (ls R)) (eq_ty (ls R)) * ok_tm name T QX (pf (lt_ R)) (eq_ty (lt_ R)) * ok_tm name T QX (lw R) (lty R)) *
  (let R := ARg qi' qU' qD' in ok_tm name T QX (pf (ls R)) (eq_ty (ls R)) * ok_tm name T QX (pf (lt_ R)) (eq_ty (lt_ R)) * ok_tm name T QX (lw R) (lty R)).
Proof. repeat split; apply ctm_sound; vmc. Qed.
Section At.
Context (Mk1 w61 w71 Mk2 w62 w72 lm_ la0 xl um dm ua0 da0 r1 r2 : Tm name).
Let l := [lm_; la0; xl; v 8; v 9; um; dm; ua0; da0; r1; r2].
Let s := two_ends Mk1 w61 w71 Mk2 w62 w72 ++ l.
Lemma yM_at : ok_sub name T AL (list_sub s) QX ->
  tok AL (Rgm lm_ um dm) (Rga la0 ua0 da0) (sub_ Xa (aXt (v 6) Mk1 w61 w71), sub_ Xb (aXt (v 7) Mk2 w62 w72), sub_ (snd yM) s) * okL (Rgm lm_ um dm) * okL (Rga la0 ua0 da0).
Proof.
  intros o. destruct okq as [[[a1 a2] a3] [[b1 b2] b3]]. destruct (at_ends Mk1 w61 w71 Mk2 w62 w72 l eq_refl) as [e1 e2]. fold s in e1, e2. rewrite <- e1, <- e2. clear e1 e2.
  pose proof yM_ok as h. unfold fst3, snd3. destruct yM as [[x y] z]. destruct h as [[dx dy] dz]. cbn [fst snd]. repeat split.
  - refine (puts _ _ _ _ _ _ QX_ok o dx _). clear. vmr.
  - refine (puts _ _ _ _ _ _ QX_ok o dy _). clear. vmr.
  - refine (puts _ _ _ _ _ _ QX_ok o dz _). clear. vmr.
  - refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ QX_ok o a1 eq_refl) _). clear. vmr.
  - refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ QX_ok o a2 eq_refl) _). clear. vmr.
  - refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ QX_ok o a3 eq_refl) _). clear. vmr.
  - refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ QX_ok o b1 eq_refl) _). clear. vmr.
  - refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ QX_ok o b2 eq_refl) _). clear. vmr.
  - refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ QX_ok o b3 eq_refl) _). clear. vmr.
Qed.
End At.
