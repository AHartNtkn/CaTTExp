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
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC Core.BaseChange.ExactArrowA.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* The points at the ends of the wanted arrow, over AL; t is a = 6 or b = 7 *)
Definition lf t := mp (v 5) jP t. Definition mf t := mce (lf t). Definition Rf t := RAg (v 5) t (rup (lf t)) (rdn (lf t)).
(* e ≡ e · e⁻¹ for the loops from the unit cells *)
Definition lpg (f p : map_ (K := name)) (g : eq_ (K := name)) := let F := mpv 0 1 3 in let P := mpv 1 2 4 in let G := eqn (v 0) (v 2) (tm (cmp F P)) (v 5) (v 6) in let L := post_ (turn (grf F)) P in
  under [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty G] (eq_ty L) (pf L) (pf (path G [turn G])) [dom f; cod_ f; cod_ p; tm f; tm p; rhs g; pf g].
Definition A0f t : Tm name := let f := lf t in calc [(0, true, assoc f jup dp); (1, true, pre_ f jcl); (2, false, assoc f jdn di)]
  [(3, 3, post_ (turn (rdn f)) di, (fun g s => path (g 2) [turn (g 2)]), lpg (cmp f jdn) di (assoc f jdn di));
   (0, 0, post_ (turn (rup f)) dp, (fun g s => path (g 0) [turn (g 0)]), lpg (cmp f jup) dp (assoc f jup dp));
   (2, 1, pre_ f (turn jcl), (fun g s => turn (g 1)), preT f jcl)]
  (fun g s => turn (path (g 0) [g 1; turn (g 2)])) (fun g s => path (turn (s 0)) [g 2; s 2; turn (g 0); s 1]).
Lemma A0f_ok t : (t = v 6) + (t = v 7) -> ok_tm name T AL (A0f t) (eqt_ (turn (mf t)) (Rf t)). Proof. intros [->| ->]; apply ctm_sound; vmc. Qed.
Section E.
(* the unit cell and its values *)
Context (e0 e1 e2 : Tm name) (h0 : ok_tm name T AL e0 (typ Pj 5 (Row 0 5 ++ [e0; e1; e2]))) (h1 : ok_tm name T AL e1 (typ Pj 6 (Row 0 5 ++ [e0; e1; e2]))) (h2 : ok_tm name T AL e2 (typ Pj 7 (Row 0 5 ++ [e0; e1; e2]))).
Definition jk t K := Row 0 5 ++ [e0; e1; e2] ++ [v 5; tm (cmp (lf t) jup); tm (cmp (lf t) jdn); t; pf (rup (lf t)); pf (rdn (lf t)); pf (mf t); K].
Definition at_t t x := sub_ x (Row 0 5 ++ [v 0; v 0; v 0] ++ [v 5; tm (cmp (lf t) jup); tm (cmp (lf t) jdn); t; pf (rup (lf t)); pf (rdn (lf t)); pf (mf t); v 0]).
Definition h_t t := eqn (v 5) (v 1) (lhs (mf t)) (rhs (mf t)) (at_t t cSt).
Definition m_t t := at_t t pm. Definition h6t t := at_t t ph6. Definition h7t t := at_t t ph7. Definition q1t t := at_t t pq1. Definition q3t_ t := at_t t pq3.
Definition m6 t := eqn (v 5) (v 0) (tm (cmp (lf t) jup)) (tm (cmp (mp (v 5) jP (m_t t)) jup)) (h6t t). Definition m7 t := eqn (v 5) (v 3) (tm (cmp (lf t) jdn)) (tm (cmp (mp (v 5) jP (m_t t)) jdn)) (h7t t).
Definition Rmt t := RAg (v 5) (m_t t) (m6 t) (m7 t).
Definition mM t M := eqn (v 5) jP (m_t t) t M.
Definition Kof t A := KA (mf t) (Rf t) (h_t t) (q3t_ t) A.
Lemma Kof_ok t A : (t = v 6) + (t = v 7) -> ok_tm name T AL A (eqt_ (turn (mf t)) (Rf t)) -> ok_tm name T AL (Kof t A) (eqt_ (mf t) (h_t t)).
Proof.
  intros ht d. pose (P := extend AL (eqt_ (turn (mf t)) (Rf t))).
  assert (w : ok_ctx name T P) by (unfold P; destruct ht as [->| ->]; apply closed_sound; vmc).
  assert (o : ok_tm name T P (Kof t (v 11)) (eqt_ (mf t) (h_t t))) by (unfold P; destruct ht as [->| ->]; apply ctm_sound; vmc).
  pose proof (put_last AL _ A (Kof t (v 11)) _ (eqt_ (mf t) (h_t t)) AL_ok d w o ltac:(clear - ht; destruct ht as [->| ->]; vm_compute; reflexivity)) as r.
  assert (e : at_last AL (Kof t (v 11)) A = Kof t A) by (clear - ht; destruct ht as [->| ->]; vm_compute; reflexivity). now rewrite e in r.
Qed.
Lemma jk_ok_ t K : (t = v 6) + (t = v 7) -> ok_tm name T AL K (eqt_ (mf t) (h_t t)) -> ok_sub name T AL (list_sub (jk t K)) Pk.
Proof.
  intros ht d. apply (args_known _ _ [5; 6; 7; 15]); [clear - ht; destruct ht as [->| ->]; vmc|].
  refine (ok_eq _ _ _ _ h0 _, (ok_eq _ _ _ _ h1 _, (ok_eq _ _ _ _ h2 _, (ok_eq _ _ _ _ d _, tt)))); clear - ht; destruct ht as [->| ->]; vmr.
Qed.
End E.
