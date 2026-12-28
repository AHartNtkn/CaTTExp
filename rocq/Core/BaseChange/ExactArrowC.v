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
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC Core.BaseChange.ExactArrowA Core.BaseChange.ExactArrowB.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Definition aDg (W S l r c m a h q1 q3 A x z : Tm name) := [W; S; l; r; c; m; a; h; q1; q3; A; x; z].
Lemma Dca12 W S l r c m a h q1 q3 A x z : let C := eqn W S l r in let R := eqn W S r l in typ (ctx_of Dca) 12 (aDg W S l r c m a h q1 q3 A x z) = eqv (eqt_ (C c) (C h)) (KtY (C c) (R m) (R a) (C h) q1 q3 x) (KA (C c) (R a) (C h) q3 A).
Proof. vm_compute. reflexivity. Qed.
Lemma Dcat W S l r c m a h q1 q3 A x z : let C := eqn W S l r in let R := eqn W S r l in subst_ty (eqv (eqt_ cm_ ca_) (v 11) cZa) (list_sub (aDg W S l r c m a h q1 q3 A x z)) = eqv (eqt_ (R m) (R a)) x (jne (R m) (turn (C c)) (R a) (cZ (C c) (R m) q1) A).
Proof. vm_compute. reflexivity. Qed.
Lemma rec_t t : (t = v 6) + (t = v 7) -> let C := eqn (v 5) (v 1) (lhs (mf t)) (rhs (mf t)) in let R := eqn (v 5) (v 1) (rhs (mf t)) (lhs (mf t)) in (mf t = C (pf (mf t)) /\ h_t t = C (pf (h_t t))) /\ (Rmt t = R (pf (Rmt t)) /\ Rf t = R (pf (Rf t))).
Proof. intros [->| ->]; repeat split; vmr. Qed.
Lemma KtY_sub W S l r c m a h q1 q3 x k (s : Sub name) : let C := eqn W S l r in let R := eqn W S r l in let f t := subst_tm t s in let C' := eqn (f W) (f S) (f l) (f r) in let R' := eqn (f W) (f S) (f r) (f l) in
  subst_ty (eqv (eqt_ (C c) (C h)) (KtY (C c) (R m) (R a) (C h) q1 q3 x) k) s = eqv (eqt_ (C' (f c)) (C' (f h))) (KtY (C' (f c)) (R' (f m)) (R' (f a)) (C' (f h)) (f q1) (f q3) (f x)) (f k).
Proof. vm_compute. reflexivity. Qed.
Lemma rec_k : let C := eqn (v 8) (v 1) (lhs kkc) (rhs kkc) in let R := eqn (v 8) (v 1) (rhs kkc) (lhs kkc) in (kkc = C (pf kkc) /\ kkh = C (pf kkh)) /\ (kRm = R (pf kRm) /\ kRa = R (pf kRa)).
Proof. repeat split; vmr. Qed.
Section E.
Context (e0 e1 e2 : Tm name) (h0 : ok_tm name T AL e0 (typ Pj 5 (Row 0 5 ++ [e0; e1; e2]))) (h1 : ok_tm name T AL e1 (typ Pj 6 (Row 0 5 ++ [e0; e1; e2]))) (h2 : ok_tm name T AL e2 (typ Pj 7 (Row 0 5 ++ [e0; e1; e2]))).
Definition aXt t M w6 w7 := Row 0 6 ++ [tm (cmp (lf t) jup); tm (cmp (lf t) jdn); m_t t; t; M; h6t t; h7t t; pf (rup (lf t)); pf (rdn (lf t)); w6; w7].
Definition Zt t := cZ (mf t) (Rmt t) (q1t t).
Definition is_end X t A M w6 w7 z := (ok_tm name T AL M (eqv (hom (v 5) jP) (m_t t) t) * ok_tm name T AL w6 (eqt_ (post_ (mM t M) jup) (path (turn (m6 t)) [rup (lf t)])) * ok_tm name T AL w7 (eqt_ (post_ (mM t M) jdn) (path (turn (m7 t)) [rdn (lf t)])) *
  ok_tm name T AL (sub_ X (aXt t M w6 w7)) (eqt_ (Rmt t) (Rf t)) * ok_tm name T AL z (eqv (eqt_ (Rmt t) (Rf t)) (sub_ X (aXt t M w6 w7)) (jne (Rmt t) (turn (mf t)) (Rf t) (Zt t) A)))%type.
Lemma aX_at t K M w6 w7 : (t = v 6) + (t = v 7) -> let s := list_sub (jk e0 e1 e2 t K) in map (fun x => subst_tm x s) (aX M w6 w7) = aXt t (subst_tm M s) (subst_tm w6 s) (subst_tm w7 s).
Proof. intros ht s. unfold aX, aXt. rewrite !map_app. cbn [Row map app seq List.seq Nat.add]. unfold s. clear - ht. destruct ht as [->| ->]; each. Qed.
Lemma q_at t : (t = v 6) + (t = v 7) -> ok_tm name T AL (q1t t) (eqt_ (mf t) (turn (Rmt t))) * ok_tm name T AL (q3t_ t) (eqt_ (h_t t) (turn (Rf t))) * ok_tm name T AL (pf (Rmt t)) (eq_ty (Rmt t)) * ok_tm name T AL (pf (Rf t)) (eq_ty (Rf t)) * ok_tm name T AL (pf (h_t t)) (eq_ty (h_t t)).
Proof. intros [->| ->]; repeat split; apply ctm_sound; vmc. Qed.
Definition aDca t A x z := [v 5; v 1; lhs (mf t); rhs (mf t); pf (mf t); pf (Rmt t); pf (Rf t); pf (h_t t); q1t t; q3t_ t; A; x; z].
Lemma aDca_ok t A x z : (t = v 6) + (t = v 7) -> ok_tm name T AL A (eqt_ (turn (mf t)) (Rf t)) -> ok_tm name T AL x (eqt_ (Rmt t) (Rf t)) ->
  ok_tm name T AL z (eqv (eqt_ (mf t) (h_t t)) (KtY (mf t) (Rmt t) (Rf t) (h_t t) (q1t t) (q3t_ t) x) (Kof t A)) -> ok_sub name T AL (list_sub (aDca t A x z)) (ctx_of Dca).
Proof.
  intros ht dA dx dz. apply (args_known _ _ [10; 11; 12]); [clear - ht; destruct ht as [->| ->]; vmc|].
  assert (e : typ (ctx_of Dca) 12 (aDca t A x z) = eqv (eqt_ (mf t) (h_t t)) (KtY (mf t) (Rmt t) (Rf t) (h_t t) (q1t t) (q3t_ t) x) (Kof t A)).
  { destruct (rec_t t ht) as [[a1 a2] [a3 a4]]. unfold Kof. rewrite a1, a2, a3, a4. exact (Dca12 _ _ _ _ _ _ _ _ _ _ _ _ _). }
  refine (ok_eq _ _ _ _ dA _, (ok_eq _ _ _ _ dx _, (ok_eq _ _ _ _ dz (eq_sym e), tt))); clear - ht; destruct ht as [->| ->]; vmr.
Qed.
Theorem end_for X (hX : ok_tm name T Qe X Xty) t A : (t = v 6) + (t = v 7) -> ok_tm name T AL A (eqt_ (turn (mf t)) (Rf t)) ->
  {M : Tm name & {w6 : Tm name & {w7 : Tm name & {z : Tm name & is_end X t A M w6 w7 z}}}}.
Proof.
  intros ht dA. destruct (point_for X hX) as [M [w6 [w7 [x [k [[[[[dM d6] d7] dx] dk] ex]]]]]]. subst x.
  pose proof (jk_ok_ e0 e1 e2 h0 h1 h2 t _ ht (Kof_ok t A ht dA)) as w. set (s := jk e0 e1 e2 t (Kof t A)) in *.
  assert (ex : subst_tm (sub_ X (aX M w6 w7)) (list_sub s) = sub_ X (aXt t (sub_ M s) (sub_ w6 s) (sub_ w7 s))).
  { unfold sub_. rewrite (proj1 (proj2 Syntax.assoc)); [|exact (tm_scope name T Qe _ _ hX)]. rewrite compose_list. exact (f_equal (fun l => subst_tm X (list_sub l)) (aX_at t _ M w6 w7 ht)). }
  assert (dx' : ok_tm name T AL (sub_ X (aXt t (sub_ M s) (sub_ w6 s) (sub_ w7 s))) (eqt_ (Rmt t) (Rf t))).
  { rewrite <- ex. refine (puts _ _ _ _ _ _ Pk_ok w dx _). unfold s. generalize (Kof t A). clear - ht. intros K. destruct ht as [->| ->]; vmr. }
  assert (dk' : ok_tm name T AL (sub_ k s) (eqv (eqt_ (mf t) (h_t t)) (KtY (mf t) (Rmt t) (Rf t) (h_t t) (q1t t) (q3t_ t) (sub_ X (aXt t (sub_ M s) (sub_ w6 s) (sub_ w7 s)))) (Kof t A))).
  { rewrite <- ex. refine (puts _ _ _ _ _ _ Pk_ok w dk _). unfold s. generalize (sub_ X (aX M w6 w7)). generalize (Kof t A). clear - ht. intros K x. destruct (rec_t t ht) as [[a1 a2] [a3 a4]]. destruct rec_k as [[b1 b2] [b3 b4]].
    rewrite a1, a2, a3, a4, b1, b2, b3, b4, KtY_sub. clear a1 a2 a3 a4 b1 b2 b3 b4.
    assert (e : let f t0 := subst_tm t0 (list_sub (jk e0 e1 e2 t K)) in [f (v 8); f (v 1); f (lhs kkc); f (rhs kkc); f (pf kkc); f (pf kkh); f (pf kRm); f (pf kRa); f pq1; f pq3; f (v 15)] =
      [v 5; v 1; lhs (mf t); rhs (mf t); pf (mf t); pf (h_t t); pf (Rmt t); pf (Rf t); q1t t; q3t_ t; K]) by (destruct ht as [->| ->]; vmr).
    cbv zeta in e.
    pose proof (f_equal (fun l => nth 0 l (v 0)) e) as c1; cbv beta iota delta [nth] in c1.
    pose proof (f_equal (fun l => nth 1 l (v 0)) e) as c2; cbv beta iota delta [nth] in c2.
    pose proof (f_equal (fun l => nth 2 l (v 0)) e) as c3; cbv beta iota delta [nth] in c3.
    pose proof (f_equal (fun l => nth 3 l (v 0)) e) as c4; cbv beta iota delta [nth] in c4.
    pose proof (f_equal (fun l => nth 4 l (v 0)) e) as c5; cbv beta iota delta [nth] in c5.
    pose proof (f_equal (fun l => nth 5 l (v 0)) e) as c6; cbv beta iota delta [nth] in c6.
    pose proof (f_equal (fun l => nth 6 l (v 0)) e) as c7; cbv beta iota delta [nth] in c7.
    pose proof (f_equal (fun l => nth 7 l (v 0)) e) as c8; cbv beta iota delta [nth] in c8.
    pose proof (f_equal (fun l => nth 8 l (v 0)) e) as c9; cbv beta iota delta [nth] in c9.
    pose proof (f_equal (fun l => nth 9 l (v 0)) e) as c10; cbv beta iota delta [nth] in c10.
    pose proof (f_equal (fun l => nth 10 l (v 0)) e) as c11; cbv beta iota delta [nth] in c11.
    clear e. rewrite c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11. reflexivity. }
  exists (sub_ M s), (sub_ w6 s), (sub_ w7 s), (sub_ same_x (aDca t A (sub_ X (aXt t (sub_ M s) (sub_ w6 s) (sub_ w7 s))) (sub_ k s))). unfold is_end. repeat split.
  - refine (puts _ _ _ _ _ _ Pk_ok w dM _). unfold s. generalize (Kof t A). clear - ht. intros K. destruct ht as [->| ->]; vmr.
  - refine (puts _ _ _ _ _ _ Pk_ok w d6 _). unfold s. generalize (Kof t A). clear - ht. intros K. destruct ht as [->| ->]; vmr.
  - refine (puts _ _ _ _ _ _ Pk_ok w d7 _). unfold s. generalize (Kof t A). clear - ht. intros K. destruct ht as [->| ->]; vmr.
  - exact dx'.
  - refine (puts _ _ _ _ _ _ Dca_ok (aDca_ok t A _ _ ht dA dx' dk') same_x_ok _). destruct (rec_t t ht) as [[a1 a2] [a3 a4]]. unfold Zt. rewrite a1, a3, a4. exact (Dcat _ _ _ _ _ _ _ _ _ _ _ _ _).
Qed.
End E.
