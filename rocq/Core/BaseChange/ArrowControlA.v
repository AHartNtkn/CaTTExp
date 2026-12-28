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
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Definition Gp : list (Tm name) := Row 0 5.
Definition ASl : list (Ty name) := firstn 6 ALl ++ [hom (v 5) jP; hom (v 5) jP; arr (hom (v 5) jP) (v 6) (v 7)].
Definition AS := ctx_of ASl.
(* A pair of terms by induction with later variables *)
Lemma J_pair P B a zs A S d e :
  ok_ctx name T (ctx_of P) -> ok_ty name T (ctx_of P) B -> ok_tm name T (ctx_of P) a B -> last_gaps B = true ->
  ok_ctx name T (jD P B a zs) -> is_star A = false -> ok_ty name T (jD P B a zs) A -> last_gaps A = true ->
  is_star S = false -> ok_ty name T (extend (jD P B a zs) A) S -> last_gaps S = true ->
  ok_tm name T (jB P B a zs) d (jA P B a zs A) -> ok_tm name T (jB P B a zs) e (subst_ty S (sub_extend (later_kap n_cell (ctx_of P) B a (rev zs)) d)) ->
  forall G s, ok_sub name T G s (jD P B a zs) -> { p & { q & ok_tm name T G p (subst_ty A s) * ok_tm name T G q (subst_ty S (sub_extend s p)) }%type }.
Proof.
  intros wP dB da lB wD sA dA lA sS dS lS dd de G s hs. rewrite <- jD_is in wD, dA, hs, dS.
  refine (later_pair n_cell T (Kernel.kernel_globular _ _) _ (ctx_of P) B a wP dB da lB (rev zs) A S d e wD sA dA lA sS dS lS dd de G s hs).
  exact (Kernel.same_head_refl _ (fun a : Empty_set => match a with end)).
Qed.
(* λ : a → b and components with cells: 8 λ, 9 α, 10 u, 11 β, 12 d, 13 κ, 14 w *)
Definition ql (a b k : nat) := Row 0 8 ++ [v a; v b; v k].
Definition Uo l x w := lde (v 5) (v 0) (ai (wh (AA l) jup)) x (turn (rup la_)) (turn (rup lb_)) w. Definition Do l x w := lde (v 5) (v 3) (ai (wh (AA l) jdn)) x (turn (rdn la_)) (turn (rdn lb_)) w.
Definition Ro (l : Tm name) x y w1 w2 := ARg (AA l) (Uo l x w1) (Do l y w2).
Definition Tat i : Ty name := nth i ALl star.
Definition Ta := Tat 8. Definition Tb := Tat 9. Definition Tk a b := subst_ty (Tat 10) (list_sub (Row 0 8 ++ [a; b])).
Definition cdtl (x : led) := cdt (lW x) (lS x) (lr x) (ls x) (lt_ x).
Definition AKo x y k := lde (v 5) (v 1) (subst_tm (lr AK) (list_sub (Row 0 8 ++ [x; y]))) (subst_tm (lr' AK) (list_sub (Row 0 8 ++ [x; y]))) (ls AK) (lt_ AK) k.
Definition kn l x y w1 w2 := ltr (AKo x y (v 0)) (Ro l x y w1 w2) (A0f (v 6)) (A0f (v 7)).
Definition lup l := cdtl (Uo l (v 0) (v 0)). Definition ldn l := cdtl (Do l (v 0) (v 0)).
Definition CGl := ASl ++ [Ta; eqv Ta (lup (v 8)) (v 9); Tb; eqv Tb (ldn (v 8)) (v 11); Tk (v 9) (v 11); eqv (Tk (v 9) (v 11)) (kn (v 8) (v 9) (v 11) (v 10) (v 12)) (v 13)].
Definition CG := ctx_of CGl.
Lemma AS_ok : ok_ctx name T AS. Proof. apply closed_sound. vmc. Qed.
Lemma CG_ok : ok_ctx name T CG. Proof. apply closed_sound. vmc. Qed.
Lemma types_same : lty (Uof (v 0) (v 0)) = lty (Uo (v 0) (v 8) (v 0)) /\ Tat 10 = lty AK /\ Tk (v 8) (v 9) = lty AK. Proof. repeat split; vmr. Qed.
