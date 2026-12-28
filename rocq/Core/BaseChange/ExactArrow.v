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
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE Core.BaseChange.ExactArrowF Core.BaseChange.ExactArrowG Core.BaseChange.ExactArrowH Core.BaseChange.ExactArrowI Core.BaseChange.ExactArrowJ.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
From CaTTExp Require Core.BaseChange.ArrowAgree.
Definition typ_ty (D : Ctx name) i := match lookup D i with Some A => A | None => star end.
Definition exact_ l u d w := (ok_tm name T AL l (arr (hom (v 5) jP) (v 6) (v 7)) * ok_tm name T AL u (lty (Uof l u)) * ok_tm name T AL d (lty (Dof l d)) * ok_tm name T AL w (lsw AK (Rga l u d) (A0f (v 6)) (A0f (v 7))))%type.
Section Out.
Context (Mk1 w61 w71 Mk2 w62 w72 lm_ la0 xl um dm ua0 da0 r1 r2 : Tm name).
Let s := two_ends Mk1 w61 w71 Mk2 w62 w72 ++ [lm_; la0; xl; v 8; v 9; um; dm; ua0; da0; r1; r2].
(* the arrows and their components from a list of arguments for QX *)
Lemma out_ : ok_sub name T AL (list_sub s) QX -> (ok_tm name T AL la0 (arr (hom (v 5) jP) (v 6) (v 7)) * ok_tm name T AL ua0 (lty (Uof la0 ua0)) * ok_tm name T AL da0 (lty (Dof la0 da0))) *
 (ok_tm name T AL lm_ (arr (hom (v 5) jP) (m_t (v 6)) (m_t (v 7))) *
  ok_tm name T AL um (let i := aw (v 5) jP (m_t (v 6)) (m_t (v 7)) lm_ in lty (lde (v 5) (v 0) (ai (wh i jup)) (v 8) (turn (m6 (v 6))) (turn (m6 (v 7))) um)) *
  ok_tm name T AL dm (let i := aw (v 5) jP (m_t (v 6)) (m_t (v 7)) lm_ in lty (lde (v 5) (v 3) (ai (wh i jdn)) (v 9) (turn (m7 (v 6))) (turn (m7 (v 7))) dm))).
Proof.
  intros o. assert (q : forall i A, ok_tm name T QX (v i) A -> ok_tm name T AL (sub_ (v i) s) (subst_ty A (list_sub s))) by (intros i A h; exact (puts _ _ _ _ _ _ QX_ok o h eq_refl)).
  assert (g : ok_tm name T QX (v 29) (typ_ty QX 29) * ok_tm name T QX (v 35) (typ_ty QX 35) * ok_tm name T QX (v 36) (typ_ty QX 36) * ok_tm name T QX (v 28) (typ_ty QX 28) * ok_tm name T QX (v 33) (typ_ty QX 33) * ok_tm name T QX (v 34) (typ_ty QX 34)) by (clear; repeat split; apply ctm_sound; vmc).
  destruct g as [[[[[g1 g2] g3] g4] g5] g6]. repeat split; [refine (ok_eq _ _ _ _ (q _ _ g1) _)|refine (ok_eq _ _ _ _ (q _ _ g2) _)|refine (ok_eq _ _ _ _ (q _ _ g3) _)|refine (ok_eq _ _ _ _ (q _ _ g4) _)|refine (ok_eq _ _ _ _ (q _ _ g5) _)|refine (ok_eq _ _ _ _ (q _ _ g6) _)]; clear; vmr.
Qed.
End Out.
Lemma exact_from l u d q : ok_tm name T AL l (arr (hom (v 5) jP) (v 6) (v 7)) -> ok_tm name T AL u (TLu l) -> ok_tm name T AL d (TLd l) -> tok AL AK (AR l u d) q ->
  {l' : Tm name & {u' : Tm name & {d' : Tm name & {w : Tm name & exact_ l' u' d' w}}}}.
Proof.
  intros hl hu hd hq. destruct q as [[a b] c]. destruct (start_ l u d hl hu hd) as [[[x [y [z hz]]] oR] oA]. destruct (ud1_ok l u d hl hu hd) as [hu1 hd1]. set (u1 := u1_ l u d) in *. set (d1 := d1_ l u d) in *. clearbody u1 d1.
  destruct (compose_L _ _ _ _ _ _ _ _ oR oA (eta_R l u d) (eta_a l u1 d1) hq hz) as [A [B [C h]]]. clear hq hz oR hu hd. pose proof h as h'. destruct h' as [[hA hB] _].
  destruct units_ as [[e0 e1] e2].
  destruct (end_for _ _ _ e0 e1 e2 Xa Xa_ok (v 6) A (inl eq_refl) (ends_a _ _ _ _ hA)) as [M1 [p1 [r1 [z1 [[[[i1 i2] i3] i4] i5]]]]].
  destruct (end_for _ _ _ e0 e1 e2 Xb Xb_ok (v 7) B (inr eq_refl) (ends_b _ _ _ _ hB)) as [M2 [p2 [r2 [z2 [[[[j1 j2] j3] j4] j5]]]]].
  destruct (end_for _ _ _ e0 e1 e2 Xa Xa_ok (v 6) (A0f (v 6)) (inl eq_refl) (A0f_ok (v 6) (inl eq_refl))) as [M1' [p1' [r1' [z1' [[[[i1' i2'] i3'] i4'] i5']]]]].
  destruct (end_for _ _ _ e0 e1 e2 Xb Xb_ok (v 7) (A0f (v 7)) (inr eq_refl) (A0f_ok (v 7) (inr eq_refl))) as [M2' [p2' [r2' [z2' [[[[j1' j2'] j3'] j4'] j5']]]]].
  pose proof (tB_ok M1 p1 r1 M2 p2 r2 (i1, i2, i3) (j1, j2, j3) l u1 d1 hl hu1 hd1) as o. unfold tB in o. set (f := CaTTExp.Core.BaseChange.ExactArrowF.lB _ _ _ _ _ _ _ _ _) in o. clearbody f.
  destruct (yM_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o) as [[t1 om] _]. destruct (out_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o) as [_ [[k1 k2] k3]].
  pose proof (tF_ok M1' p1' r1' M2' p2' r2' (i1', i2', i3') (j1', j2', j3') _ _ _ k1 k2 k3) as o'. unfold tF in o'. set (f' := CaTTExp.Core.BaseChange.ExactArrowF.lF _ _ _ _ _ _ _ _ _) in o'. clearbody f'.
  destruct (yM_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o') as [[t2 _] oO]. destruct (out_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o') as [[[m1 m2] m3] _].
  destruct (last_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ oA om oO h t1 i5 j5 t2 i5' j5') as [w hw].
  exact (existT _ _ (existT _ _ (existT _ _ (existT _ w (m1, m2, m3, hw))))).
Qed.
Theorem exact_arrow : {l : Tm name & {u : Tm name & {d : Tm name & {w : Tm name & exact_ l u d w}}}}.
Proof. exact (exact_from _ _ _ _ arr_ok arr_u_ok arr_d_ok CaTTExp.Core.BaseChange.ArrowAgree.arr_agree_ok). Qed.
