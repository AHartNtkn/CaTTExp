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
(* The start: the ladder of the arrow found from the components, in the form of ARg *)
Lemma eta_R l u d : AR l u d = eta (AR l u d). Proof. vmr. Qed.
Lemma okR : (let R := AR (v 11) (v 12) (v 13) in ok_tm name T (ctx_of ALul) (pf (ls R)) (eq_ty (ls R)) * ok_tm name T (ctx_of ALul) (pf (lt_ R)) (eq_ty (lt_ R)) * ok_tm name T (ctx_of ALul) (lw R) (lty R)) *
  (let R := Rga (v 11) (uw_ (v 11) (v 12)) (dw_ (v 11) (v 13)) in ok_tm name T (ctx_of ALul) (pf (ls R)) (eq_ty (ls R)) * ok_tm name T (ctx_of ALul) (pf (lt_ R)) (eq_ty (lt_ R)) * ok_tm name T (ctx_of ALul) (lw R) (lty R)).
Proof. repeat split; apply ctm_sound; vmc. Qed.
Section Start.
Context (l u d : Tm name) (hl : ok_tm name T AL l (arr (hom (v 5) jP) (v 6) (v 7))) (hu : ok_tm name T AL u (TLu l)) (hd : ok_tm name T AL d (TLd l)).
Definition s12 := Row 0 11 ++ [l; u; d].
Lemma s12_ok : ok_sub name T AL (list_sub s12) (ctx_of ALul).
Proof. apply (args_known _ _ [11; 12; 13]); [clear; vmc|]. refine (ok_eq _ _ _ _ hl _, (ok_eq _ _ _ _ hu _, (ok_eq _ _ _ _ hd _, tt))); clear; vmr. Qed.
Definition u1_ := sub_ (uw_ (v 11) (v 12)) s12. Definition d1_ := sub_ (dw_ (v 11) (v 13)) s12.
Lemma ud1_ok : ok_tm name T AL u1_ (lty (Uof l u1_)) * ok_tm name T AL d1_ (lty (Dof l d1_)).
Proof. pose proof uw_ok as [a b]. split; [refine (puts _ _ _ _ _ _ ALu_ok s12_ok a _)|refine (puts _ _ _ _ _ _ ALu_ok s12_ok b _)]; clear; vmr. Qed.
Lemma start_ : {a : Tm name & {b : Tm name & {c : Tm name & tok AL (AR l u d) (Rga l u1_ d1_) (a, b, c) }}} * okL (AR l u d) * okL (Rga l u1_ d1_).
Proof.
  destruct okR as [[[a1 a2] a3] [[b1 b2] b3]]. pose proof cv__ok as h. destruct cv_ as [[x y] z]. destruct h as [[dx dy] dz]. split; [split|].
  - exists (sub_ x s12), (sub_ y s12), (sub_ z s12). repeat split.
    + refine (puts _ _ _ _ _ _ ALu_ok s12_ok dx _). clear. vmr.
    + refine (puts _ _ _ _ _ _ ALu_ok s12_ok dy _). clear. vmr.
    + refine (puts _ _ _ _ _ _ ALu_ok s12_ok dz _). clear. vmr.
  - split; [split|].
    + refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ ALu_ok s12_ok a1 eq_refl) _). clear. vmr.
    + refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ ALu_ok s12_ok a2 eq_refl) _). clear. vmr.
    + refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ ALu_ok s12_ok a3 eq_refl) _). clear. vmr.
  - split; [split|].
    + refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ ALu_ok s12_ok b1 eq_refl) _). clear. vmr.
    + refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ ALu_ok s12_ok b2 eq_refl) _). clear. vmr.
    + refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ ALu_ok s12_ok b3 eq_refl) _). clear. vmr.
Qed.
End Start.
