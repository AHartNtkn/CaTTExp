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
From CaTTExp Require Import Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ.
Lemma row8 s : map (fun t => subst_tm t s) (Row 0 8) = Row 0 8 -> subst_ty H_ s = H_.
Proof.
  intros h. assert (e : H_ = subst_ty H_ (list_sub (Row 0 8))) by (clear; vmr). rewrite e at 1. rewrite ty_list by vmr. now rewrite h, <- e.
Qed.
Lemma QTy_sub l L p e s : map (fun t => subst_tm t s) (Row 0 8) = Row 0 8 -> subst_ty (QTy l L p e) s = QTy (subst_tm l s) (subst_tm L s) (subst_tm p s) (subst_tm e s).
Proof.
  intros h. assert (k : forall l L p e, QTy l L p e = subst_ty (QTy (v 8) (v 9) (v 10) (v 11)) (list_sub (Row 0 8 ++ [l; L; p; e]))) by (clear; intros; vmr).
  rewrite (k l L p e), ty_list by vmr. rewrite map_app, h. cbn [map]. now rewrite <- k.
Qed.
Section Control.
Context (lam us ds ws : Tm name) (hx : exact_ lam us ds ws).
Local Notation Lq := (Lq lam). Local Notation dq := (dq ds). Local Notation Ld := (Ld lam). Local Notation ed := (ed ds).
Local Notation claim := (claim lam ds).
Local Notation hl := (hl_ _ _ _ _ hx). Local Notation hd := (hd_ _ _ _ _ hx).
Local Notation L1 := (L1 lam). Local Notation y1 := (y1 lam). Local Notation z0 := (z0 lam us ds ws).
Local Notation z0_ok := (z0_ok _ _ _ _ hx). Local Notation L1_ok := (L1_ok _ _ _ _ hx). Local Notation y1_ok := (y1_ok _ _ _ _ hx). Local Notation at_point := (at_point _ _ _ _ hx).
Local Notation Z1 := (Z1 lam). Local Notation Z2 := (Z2 lam ds). Local Notation Jc := (Jc lam ds). Local Notation A9 := (A9 lam). Local Notation S9 := (S9 lam ds).
Lemma Ld_sub y s : length y = 9 -> subst_tm (Ld y) s = Ld (map (fun t => subst_tm t s) y) /\ subst_tm (ed y) s = ed (map (fun t => subst_tm t s) y).
Proof.
  intros n. unfold ArrowControlL.Ld, ArrowControlL.ed. rewrite (Lq_sub _ hl), (dq_sub _ _ hd) by (unfold Qd; now rewrite length_map). split; f_equal; unfold Qd; rewrite map_map; apply map_ext_in; intros t ht;
    (assert (k : forallb (tm_in 9) q0 = true) by (clear; vmr); rewrite forallb_forall in k; rewrite (proj1 (proj2 Syntax.assoc)) by (rewrite list_sub_len, n; exact (k t ht)); now rewrite compose_list).
Qed.
Definition kj := later_kap n_cell (ctx_of ASl) H_ (v 8) (rev [Z1; Z2]).
Definition kj1 := later_kap n_cell (ctx_of ASl) H_ (v 8) (rev [Z1]). Definition kj0 := later_kap n_cell (ctx_of ASl) H_ (v 8) (rev []).
Lemma kj_at : map (fun t => subst_tm t kj) (Row 0 8) = Row 0 8 /\ map (fun t => subst_tm t kj) r9' = r9 /\ subst_tm (v 9) kj = v 8.
Proof. split; [|split]; vmr. Qed.
Lemma kj1_at : map (fun t => subst_tm t kj1) (Row 0 8) = Row 0 8 /\ map (fun t => subst_tm t kj1) r9 = r9 /\ subst_tm (v 8) kj1 = v 8 /\ subst_tm (v 11) kj1 = v 9.
Proof. split; [|split; [|split]]; vmr. Qed.
Lemma kj0_at : map (fun t => subst_tm t kj0) (Row 0 8) = Row 0 8 /\ map (fun t => subst_tm t kj0) r9 = r9 /\ subst_tm (v 8) kj0 = v 8.
Proof. split; [|split]; vmr. Qed.
Lemma jB_is : jB ASl H_ (v 8) [Z1; Z2] = extend (extend AS Z1) (QTy (v 8) (Ld r9) (v 9) (ed r9)).
Proof.
  change (jB ASl H_ (v 8) [Z1; Z2]) with (extend (extend AS (subst_ty Z1 kj0)) (subst_ty Z2 kj1)). destruct kj0_at as [a [b c]], kj1_at as [d [e [f g]]]. f_equal; [f_equal|].
  - unfold ArrowControlQ.Z1. cbn [subst_ty]. fold (@subst_ty name). destruct (Ld_sub r9 kj0 eq_refl) as [x _]. rewrite x, b, (row8 _ a). now rewrite c.
  - unfold ArrowControlQ.Z2. rewrite QTy_sub by exact d. destruct (Ld_sub r9 kj1 eq_refl) as [x y]. now rewrite x, y, e, f, g.
Qed.
End Control.
