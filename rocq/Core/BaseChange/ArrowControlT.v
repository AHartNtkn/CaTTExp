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
From CaTTExp Require Import Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS.
Section Control.
Context (lam us ds ws : Tm name) (hx : exact_ lam us ds ws).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation Ld := (Ld lam). Local Notation ed := (ed ds).
Local Notation claim := (claim lam ds).
Local Notation hl := (hl_ _ _ _ _ hx). Local Notation hd := (hd_ _ _ _ _ hx).
Local Notation L1 := (L1 lam). Local Notation y1 := (y1 lam). Local Notation z0 := (z0 lam us ds ws).
Local Notation z0_ok := (z0_ok _ _ _ _ hx). Local Notation L1_ok := (L1_ok _ _ _ _ hx). Local Notation y1_ok := (y1_ok _ _ _ _ hx). Local Notation at_point := (at_point _ _ _ _ hx).
Definition r11 := Row 0 11. Definition yl (l : Tm name) := Row 0 8 ++ [l].
Definition zl l u d w := Row 0 8 ++ [l; v 8; u; v 9; d; v 10; w].
Definition rtl l d p q := frd ++ [ldn (Ld (yl l)); ldn (Lq r11); ldn l; v 9; cwd (Ld (yl l)) (Lq r11) p; dq r11; ed (yl l); d; q].
Definition eiL l p := sub_ (ei ab) (rtl l (v 0) p (v 0)).
Lemma CC_okk : ok_ctx name T CC. Proof. apply closed_sound. vmc. Qed.
Lemma arrow_data l u d w : ok_sub name T CC (list_sub (zl l u d w)) CG -> ok_sub name T CC (list_sub (yl l)) AS -> ok_tm name T CC l H_ -> ok_tm name T CC d (eqv Tb (ldn l) (v 9)) ->
  {p : Tm name & {r : Tm name & {c : Tm name & {n : Tm name & (ok_tm name T CC p (eqv H_ (Ld (yl l)) (Lq r11)) * ok_tm name T CC r (eqv H_ (Ld (yl l)) l) * ok_tm name T CC c (QTy l (Ld (yl l)) r (ed (yl l))) *
    ok_tm name T CC n (eqv (eqv Tb (ldn l) (v 9)) (eiL l p) d))%type}}}}.
Proof.
  intros hz hy hl' hd'. destruct (CaTTExp.Core.BaseChange.ArrowControlE.K1 _ _ hl hd CC (zl l u d w) eq_refl hz) as [p [q [hp hq]]]. destruct (claim_is _ _ _ _ hx l (v 8) u (v 9) d (v 10) w p) as [e1 e2].
  change (Row 0 8 ++ [l; v 8; u; v 9; d; v 10; w]) with (zl l u d w) in e1, e2. rewrite e1 in hp. rewrite e2 in hq. clear e1 e2. change (Row 0 8 ++ [v 8; v 9; v 10]) with r11 in hp, hq. change (Row 0 8 ++ [l]) with (yl l) in hp, hq.
  destruct (K3 _ _ _ _ hx) as [r [c [hr hc]]].
  assert (g : map (fun t => subst_tm t (list_sub (yl l))) (Row 0 8) = Row 0 8 /\ map (fun t => subst_tm t (list_sub (yl l))) r9 = yl l /\ subst_tm (v 8) (list_sub (yl l)) = l) by (clear; split; [|split]; vmr). destruct g as [g0 [g1 g2]].
  destruct (Ld_sub _ _ _ _ hx r9 (list_sub (yl l)) eq_refl) as [f1 f2]. rewrite g1 in f1, f2.
  exists p, (sub_ r (yl l)), (sub_ c (yl l)), (sub_ rot_ (rtl l d p q)). split; [split; [split; [exact hp|]|]|].
  - refine (puts _ _ _ _ _ _ AS_ok hy hr _). cbn [subst_ty]. fold (@subst_ty name). rewrite f1, (row8 _ g0). now rewrite g2.
  - refine (puts _ _ _ _ _ _ AS_ok hy hc _). rewrite QTy_sub by exact g0. now rewrite f1, f2, g2.
  - destruct (pt _ _ _ _ hx CC _ _ hy eq_refl) as [a b].
    assert (i11 : ok_sub name T CC (list_sub r11) AL) by (clear; apply (args_known _ _ []); [vmc|exact tt]).
    assert (m1 : ok_tm name T CC (Lq r11) H_) by (refine (puts _ _ _ _ _ _ AL_ok i11 hl _); clear; vmr).
    assert (m2 : ok_tm name T CC (dq r11) (eqv Tb (ldn (Lq r11)) (v 9))) by (refine (puts _ _ _ _ _ _ AL_ok i11 hd _); unfold ArrowControlC.Lq; generalize lam; clear; intros; vmr).
    assert (y11 : ok_sub name T CC (list_sub (yl (Lq r11))) AS) by (apply (args_known _ _ [8]); [clear; vmc|]; exact (ok_eq _ _ _ _ m1 ltac:(clear; vmr), tt)).
    destruct (cwd_at CC (Lq r11) (Ld (yl l)) p y11 a hp) as [w1 w2].
    pose (rl :=  fun t tt => InductionEvery.refl_ok n_cell T (Kernel.kernel_globular _ _) (Kernel.same_head_refl _ (fun a : Empty_set => match a with end)) CC H_ t CC_okk (typed_type name T _ _ _ CC_okk tt) eq_refl tt).
    assert (w3 : ok_tm name T CC (ldn (Lq r11)) Tb) by exact (snd (cwd_at CC (Lq r11) (Lq r11) _ y11 m1 (rl _ m1))).
    assert (w4 : ok_tm name T CC (ldn l) Tb) by exact (snd (cwd_at CC l l _ hy hl' (rl _ hl'))).
    assert (w5 : ok_tm name T CC (v 9) Tb) by (clear; apply ctm_sound; vmc).
    unfold T3 in hq. refine (puts _ _ _ _ _ _ (fst rot_ok) _ (snd rot_ok) _); unfold eiL, rtl.
    + revert w1 w2 w3 w4 w5 b m2 hd' hq. generalize (Ld (yl l)) (ed (yl l)) (dq r11) (Lq r11). clear. intros L e f m w1 w2 w3 w4 w5 b m2 d' hq. apply (args_known _ _ [4; 5; 6; 7; 8; 9; 10; 11; 12]); [vmc|].
      refine (ok_eq _ _ _ _ w2 _, (ok_eq _ _ _ _ w3 _, (ok_eq _ _ _ _ w4 _, (ok_eq _ _ _ _ w5 _, (ok_eq _ _ _ _ w1 _, (ok_eq _ _ _ _ m2 _, (ok_eq _ _ _ _ b _, (ok_eq _ _ _ _ d' _, (ok_eq _ _ _ _ hq _, tt))))))))); vmr.
    + generalize (Ld (yl l)) (ed (yl l)) (dq r11) (Lq r11). clear. intros. vmr.
Qed.
End Control.
