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
From CaTTExp Require Import Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR.
Section Control.
Context (lam us ds ws : Tm name) (hx : exact_ lam us ds ws).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation Ld := (Ld lam). Local Notation ed := (ed ds).
Local Notation claim := (claim lam ds).
Local Notation hl := (hl_ _ _ _ _ hx). Local Notation hd := (hd_ _ _ _ _ hx).
Local Notation L1 := (L1 lam). Local Notation y1 := (y1 lam). Local Notation z0 := (z0 lam us ds ws).
Local Notation z0_ok := (z0_ok _ _ _ _ hx). Local Notation L1_ok := (L1_ok _ _ _ _ hx). Local Notation y1_ok := (y1_ok _ _ _ _ hx). Local Notation at_point := (at_point _ _ _ _ hx).
Local Notation Z1 := (Z1 lam). Local Notation Z2 := (Z2 lam ds). Local Notation Jc := (Jc lam ds). Local Notation A9 := (A9 lam). Local Notation S9 := (S9 lam ds). Local Notation kj := (kj lam ds).
Lemma lg_QTy l L p e : last_gaps (QTy l L p e) = true. Proof. reflexivity. Qed.
Theorem K3 : {p : Tm name & {c : Tm name & (ok_tm name T AS p (eqv H_ (Ld r9) (v 8)) * ok_tm name T AS c (QTy (v 8) (Ld r9) p (ed r9)))%type}}.
Proof.
  destruct (x_here _ _ _ _ hx) as [x hxx]. destruct (K2 _ _ _ _ hx) as [p [c [hp hc]]]. destruct (Jc_ok _ _ _ _ hx) as [wJ _]. destruct (A9_ty _ _ _ _ hx) as [tA tS].
  assert (wz : ok_ctx name T (extend (extend AS Z1) (QTy (v 8) (Ld r9) (v 9) (ed r9)))).
  { assert (s0 : ok_sub name T AS (list_sub (Row 0 8 ++ [v 8])) AS) by (clear; apply (args_known _ _ []); [vmc|exact tt]).
    destruct (pt _ _ _ _ hx AS _ _ s0 eq_refl) as [a b]. assert (w1 : ok_ctx name T (extend AS Z1)) by (constructor; [exact AS_ok|exact (fst (pq_ty AS (v 8) _ s0 a))]). constructor; [exact w1|].
    pose proof (wk_sub_any T AS Z1 _ _ AS_ok AS_ok s0) as s1. destruct (pt _ _ _ _ hx _ _ _ s1 eq_refl) as [a' b']. refine (snd (pq_ty _ (v 8) _ s1 a') _ _ _ b'). exact (last_ok T AS Z1). }
  destruct (kj_at lam ds) as [m0 [m1 m2]].
  destruct (Ld_sub _ _ _ _ hx r9' kj eq_refl) as [e1 e2]. rewrite m1 in e1, e2.
  destruct (J_pair ASl H_ (v 8) [Z1; Z2] A9 S9 (v 9) (v 10)) with (G := AS) (s := list_sub (Row 0 8 ++ [L1; v 8; x; p; c])) as [p' [c' [hp' hc']]].
  - exact AS_ok.
  - exact (typed_type name T _ _ _ AS_ok (fst (L1_ok))).
  - clear. apply ctm_sound. vmc.
  - reflexivity.
  - exact wJ.
  - reflexivity.
  - exact tA.
  - reflexivity.
  - reflexivity.
  - exact tS.
  - reflexivity.
  - rewrite (jB_is _ _ _ _ hx). assert (eA : jA ASl H_ (v 8) [Z1; Z2] A9 = Z1).
    { unfold jA. change (subst_ty A9 kj = Z1). unfold ArrowControlQ.A9. cbn [subst_ty]. fold (@subst_ty name). rewrite e1, (row8 _ m0). now rewrite m2. }
    rewrite eA. inversion wz as [|? ? w1 ?]; subst. apply (wk_tm T); [exact w1|]. exact (last_ok T AS Z1).
  - rewrite (jB_is _ _ _ _ hx). change (ok_tm name T (extend (extend AS Z1) (QTy (v 8) (Ld r9) (v 9) (ed r9))) (v 10) (subst_ty S9 (sub_extend kj (v 9)))).
    assert (n0 : map (fun t => subst_tm t (sub_extend kj (v 9))) (Row 0 8) = Row 0 8) by (clear; vmr). assert (n1 : map (fun t => subst_tm t (sub_extend kj (v 9))) r9' = r9) by (clear; vmr).
    assert (n2 : subst_tm (v 9) (sub_extend kj (v 9)) = v 8) by (clear; vmr). assert (n3 : subst_tm (v 13) (sub_extend kj (v 9)) = v 9) by (clear; vmr).
    unfold ArrowControlQ.S9. rewrite QTy_sub by exact n0. destruct (Ld_sub _ _ _ _ hx r9' (sub_extend kj (v 9)) eq_refl) as [f1 f2]. rewrite f1, f2, n1, n2, n3. exact (last_ok T (extend AS Z1) _).
  - change (ok_sub name T AS (sub_extend (sub_extend (sub_extend (sub_extend (list_sub y1) (v 8)) x) p) c) (extend (extend (extend (extend AS H_) (eqv H_ (v 8) (v 9))) Z1) Z2)).
    assert (o0 : map (fun t => subst_tm t (list_sub (Row 0 8 ++ [L1; v 8; x]))) (Row 0 8) = Row 0 8 /\ map (fun t => subst_tm t (list_sub (Row 0 8 ++ [L1; v 8; x]))) r9 = y1) by (unfold ArrowControlN.y1; generalize L1; clear; intros; split; vmr).
    assert (o1 : map (fun t => subst_tm t (list_sub (Row 0 8 ++ [L1; v 8; x; p]))) (Row 0 8) = Row 0 8 /\ map (fun t => subst_tm t (list_sub (Row 0 8 ++ [L1; v 8; x; p]))) r9 = y1) by (unfold ArrowControlN.y1; generalize L1; clear; intros; split; vmr).
    destruct o0 as [o0 o0'], o1 as [o1 o1']. constructor; [constructor; [constructor; [constructor; [exact y1_ok|]|]|]|].
    + clear. apply ctm_sound. vmc.
    + refine (ok_eq _ _ _ _ hxx _). unfold ArrowControlN.y1. generalize L1. clear. intros. vmr.
    + change (ok_tm name T AS p (subst_ty Z1 (list_sub (Row 0 8 ++ [L1; v 8; x])))). destruct (Ld_sub _ _ _ _ hx r9 (list_sub (Row 0 8 ++ [L1; v 8; x])) eq_refl) as [f1 _]. unfold ArrowControlQ.Z1. cbn [subst_ty]. fold (@subst_ty name). rewrite f1, (row8 _ o0), o0'. exact hp.
    + change (ok_tm name T AS c (subst_ty Z2 (list_sub (Row 0 8 ++ [L1; v 8; x; p])))). destruct (Ld_sub _ _ _ _ hx r9 (list_sub (Row 0 8 ++ [L1; v 8; x; p])) eq_refl) as [f1 f2]. unfold ArrowControlQ.Z2. rewrite QTy_sub by exact o1. rewrite f1, f2, o1'. exact hc.
  - exists p', c'. assert (g0 : map (fun t => subst_tm t (list_sub (Row 0 8 ++ [L1; v 8; x; p; c]))) (Row 0 8) = Row 0 8 /\ map (fun t => subst_tm t (list_sub (Row 0 8 ++ [L1; v 8; x; p; c]))) r9' = r9) by (generalize L1; clear; intros; split; vmr).
    assert (g1 : map (fun t => subst_tm t (sub_extend (list_sub (Row 0 8 ++ [L1; v 8; x; p; c])) p')) (Row 0 8) = Row 0 8 /\ map (fun t => subst_tm t (sub_extend (list_sub (Row 0 8 ++ [L1; v 8; x; p; c])) p')) r9' = r9) by (generalize L1; clear; intros; split; vmr).
    destruct g0 as [g0 g0'], g1 as [g1 g1']. split.
    + destruct (Ld_sub _ _ _ _ hx r9' (list_sub (Row 0 8 ++ [L1; v 8; x; p; c])) eq_refl) as [f1 _]. unfold ArrowControlQ.A9 in hp'. cbn [subst_ty] in hp'. fold (@subst_ty name) in hp'. rewrite f1, (row8 _ g0), g0' in hp'. exact hp'.
    + destruct (Ld_sub _ _ _ _ hx r9' (sub_extend (list_sub (Row 0 8 ++ [L1; v 8; x; p; c])) p') eq_refl) as [f1 f2]. unfold ArrowControlQ.S9 in hc'. rewrite QTy_sub in hc' by exact g1. rewrite f1, f2, g1' in hc'. exact hc'.
Qed.
End Control.
