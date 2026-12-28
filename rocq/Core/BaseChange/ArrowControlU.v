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
From CaTTExp Require Import Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT.
Section Control.
Context (lam us ds ws : Tm name) (hx : exact_ lam us ds ws).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation Ld := (Ld lam). Local Notation ed := (ed ds).
Local Notation claim := (claim lam ds).
Local Notation hl := (hl_ _ _ _ _ hx). Local Notation hd := (hd_ _ _ _ _ hx).
Local Notation L1 := (L1 lam). Local Notation y1 := (y1 lam). Local Notation z0 := (z0 lam us ds ws).
Local Notation z0_ok := (z0_ok _ _ _ _ hx). Local Notation L1_ok := (L1_ok _ _ _ _ hx). Local Notation y1_ok := (y1_ok _ _ _ _ hx). Local Notation at_point := (at_point _ _ _ _ hx).
Local Notation Lr := (Lq r11).
Definition fin l1 l2 L1 r1 e1 c1 p1 d1 n1 L2 r2 e2 c2 p2 d2 n2 M dM := [v 5; jP; v 6; v 7; l1; l2; M; v 3; tm jdn; v 9; dM; L1; r1; e1; c1; p1; d1; n1; L2; r2; e2; c2; p2; d2; n2].
Theorem same_here_dn : {h : Tm name & {n : Tm name & (ok_tm name T CC h (eqv H_ (v 11) (v 15)) * ok_tm name T CC n (eqv (eqv Tb (ldn (v 11)) (v 9)) (T3 (v 11) (v 15) (v 9) (cwd (v 11) (v 15) h) (v 17)) (v 13)))%type}}.
Proof.
  assert (hz : forall i, (i = 11) + (i = 15) -> ok_sub name T CC (list_sub (zl (v i) (v (1+i)) (v (2+i)) (v (3+i)))) CG * ok_sub name T CC (list_sub (yl (v i))) AS * ok_tm name T CC (v i) H_ * ok_tm name T CC (v (2+i)) (eqv Tb (ldn (v i)) (v 9)))
    by (clear; intros i [->| ->]; (split; [split; [split|]|]; [apply (args_known _ _ []); [vmc|exact tt]|apply (args_known _ _ []); [vmc|exact tt]|apply ctm_sound; vmc|apply ctm_sound; vmc])).
  destruct (hz 11 (inl eq_refl)) as [[[a1 b1] c1] d1]. destruct (hz 15 (inr eq_refl)) as [[[a2 b2] c2] d2]. clear hz.
  destruct (arrow_data _ _ _ _ hx _ _ _ _ a1 b1 c1 d1) as [p1 [r1 [k1 [n1 [[[hp1 hr1] hk1] hn1]]]]]. destruct (arrow_data _ _ _ _ hx _ _ _ _ a2 b2 c2 d2) as [p2 [r2 [k2 [n2 [[[hp2 hr2] hk2] hn2]]]]].
  destruct (pt _ _ _ _ hx CC _ _ b1 eq_refl) as [L1' E1']. destruct (pt _ _ _ _ hx CC _ _ b2 eq_refl) as [L2' E2'].
  assert (i11 : ok_sub name T CC (list_sub r11) AL) by (clear; apply (args_known _ _ []); [vmc|exact tt]).
  assert (m1 : ok_tm name T CC (Lq r11) H_) by (refine (puts _ _ _ _ _ _ AL_ok i11 hl _); clear; vmr).
  assert (m2 : ok_tm name T CC (dq r11) (eqv Tb (ldn (Lq r11)) (v 9))) by (refine (puts _ _ _ _ _ _ AL_ok i11 hd _); unfold ArrowControlC.Lq; generalize lam; clear; intros; vmr).
  change (2 + 11) with 13 in *. change (2 + 15) with 17 in *. unfold eiL, rtl in hn1, hn2.
  set (ls := fin (v 11) (v 15) (Ld (yl (v 11))) r1 (ed (yl (v 11))) k1 p1 (v 13) n1 (Ld (yl (v 15))) r2 (ed (yl (v 15))) k2 p2 (v 17) n2 (Lq r11) (dq r11)).
  assert (o : ok_sub name T CC (list_sub ls) (ctx_of Dal)).
  { unfold ls. revert L1' E1' L2' E2' m1 m2 hp1 hr1 hk1 hn1 hp2 hr2 hk2 hn2. generalize (Ld (yl (v 11))) (ed (yl (v 11))) (Ld (yl (v 15))) (ed (yl (v 15))) (Lq r11) (dq r11). clear.
    intros L1 E1 L2 E2 M dM L1' E1' L2' E2' m1 m2 hp1 hr1 hk1 hn1 hp2 hr2 hk2 hn2. unfold QTy in hk1, hk2.
    apply (args_known _ _ [6; 10; 11; 12; 13; 14; 15; 17; 18; 19; 20; 21; 22; 24]); [vmc|].
    refine (ok_eq _ _ _ _ m1 _, (ok_eq _ _ _ _ m2 _, (ok_eq _ _ _ _ L1' _, (ok_eq _ _ _ _ hr1 _, (ok_eq _ _ _ _ E1' _, (ok_eq _ _ _ _ hk1 _, (ok_eq _ _ _ _ hp1 _, (ok_eq _ _ _ _ hn1 _,
      (ok_eq _ _ _ _ L2' _, (ok_eq _ _ _ _ hr2 _, (ok_eq _ _ _ _ E2' _, (ok_eq _ _ _ _ hk2 _, (ok_eq _ _ _ _ hp2 _, (ok_eq _ _ _ _ hn2 _, tt)))))))))))))); vmr. }
  destruct alg_ok as [[w hh_] al_]. exists (sub_ hh ls), (sub_ alg ls). split.
  - refine (puts _ _ _ _ _ _ w o hh_ _). unfold ls. generalize (Ld (yl (v 11))) (ed (yl (v 11))) (Ld (yl (v 15))) (ed (yl (v 15))) (Lq r11) (dq r11). clear. intros. vmr.
  - refine (puts _ _ _ _ _ _ w o al_ _). unfold ls. generalize (Ld (yl (v 11))) (ed (yl (v 11))) (Ld (yl (v 15))) (ed (yl (v 15))) (Lq r11) (dq r11). clear. intros. vmr.
Qed.
End Control.
Theorem same_here_dn_closed : {h : Tm name & {n : Tm name & (ok_tm name T CC h (eqv H_ (v 11) (v 15)) * ok_tm name T CC n (eqv (eqv Tb (ldn (v 11)) (v 9)) (T3 (v 11) (v 15) (v 9) (cwd (v 11) (v 15) h) (v 17)) (v 13)))%type}}.
Proof. destruct exact_arrow as [l [u [d [w hx]]]]. exact (same_here_dn _ _ _ _ hx). Qed.
