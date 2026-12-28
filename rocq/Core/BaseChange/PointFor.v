(* An arrow of the base change moved along equations at its ends, with its components. *)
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
From CaTTExp Require Import Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* Generic steps, over any category of maps. KtY: the condition from a cell x : Rm ≡ Ra *)
Definition KtY (c Rm Ra h : eq_ (K := name)) q1 q3 x := jne c (turn Ra) h (jne c (turn Rm) (turn Ra) q1 (tcg Rm Ra x)) (csp (from h) (to h) (lhs h) (rhs h) (pf h) (pf (turn Ra)) q3).
Definition ttt (c : eq_ (K := name)) := let C := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in under [star; star; ob 0 1; ob 0 1; eq_ty C] (eq_ty C) (pf C) (pf (turn (turn C))) [from c; to c; lhs c; rhs c; pf c].
Definition KA c Ra h q3 a := KtY c (turn c) Ra h (ttt c) q3 a.
(* 4 c, 5 Rm, 6 Ra, 7 h, 8 c ≡ Rm⁻¹, 9 h ≡ Ra⁻¹, 10 a : c⁻¹ ≡ Ra, 11 x : Rm ≡ Ra, 12 the conditions from x and a are equal *)
Definition cE i j k := eqn (v 0) (v 1) (v i) (v j) (v k).
Definition cc_ := cE 2 3 4. Definition cm_ := cE 3 2 5. Definition ca_ := cE 3 2 6. Definition ch_h := cE 2 3 7.
Definition Dca : list (Ty name) := [star; star; ob 0 1; ob 0 1; eq_ty cc_; eq_ty cm_; eq_ty ca_; eq_ty ch_h; eqt_ cc_ (turn cm_); eqt_ ch_h (turn ca_); eqt_ (turn cc_) ca_; eqt_ cm_ ca_; eqv (eqt_ cc_ ch_h) (KtY cc_ cm_ ca_ ch_h (v 8) (v 9) (v 11)) (KA cc_ ca_ ch_h (v 9) (v 10))].
Definition cs3 (x y : eq_ (K := name)) p := csp (from x) (to x) (lhs x) (rhs x) (pf x) (pf y) p.
Definition cZ (c m : eq_ (K := name)) q1 := cohp Dca [8] (eq_ty cm_) (pf cm_) (pf (turn cc_)) [from c; to c; lhs c; rhs c; pf c; pf m; v 0; v 0; q1].
Definition cY (h a : eq_ (K := name)) q3 := cohp Dca [9] (eq_ty ca_) (pf (turn ch_h)) (pf ca_) [from h; to h; lhs h; rhs h; v 0; v 0; pf a; pf h; v 0; q3].
Definition phk (c m a h : eq_ (K := name)) u w k := jne m (turn h) a (jne m (turn c) (turn h) u (tcg c h k)) w.
Definition cq x y := let D := firstn 12 Dca in cohp D (vtm x ++ vtm y) (eqt_ cm_ ca_) x y (Row 0 12).
Definition cph k := phk cc_ cm_ ca_ ch_h (cZ cc_ cm_ (v 8)) (cY ch_h ca_ (v 9)) k.
(* k ≡ k′ gives the same for phk: 8 u, 9 w, 10 k, 11 k′, 12 *)
Definition Dcg : list (Ty name) := firstn 8 Dca ++ [eqt_ cm_ (turn cc_); eqt_ (turn ch_h) ca_; eqt_ cc_ ch_h; eqt_ cc_ ch_h; eqv (eqt_ cc_ ch_h) (v 10) (v 11)].
Definition cgk := cohp Dcg [12] (eqt_ cm_ ca_) (phk cc_ cm_ ca_ ch_h (v 8) (v 9) (v 10)) (phk cc_ cm_ ca_ ch_h (v 8) (v 9) (v 11)) (Row 0 8 ++ [cZ cc_ cm_ (v 8); cY ch_h ca_ (v 9); KtY cc_ cm_ ca_ ch_h (v 8) (v 9) (v 11); KA cc_ ca_ ch_h (v 9) (v 10); v 12]).
Definition kX := KtY cc_ cm_ ca_ ch_h (v 8) (v 9) (v 11). Definition kA := KA cc_ ca_ ch_h (v 9) (v 10).
Definition cZa := jne cm_ (turn cc_) ca_ (cZ cc_ cm_ (v 8)) (v 10).
Definition c1x := cohp (firstn 10 Dca ++ [eqt_ cm_ ca_]) [8; 9] (eqt_ cm_ ca_) (v 10) (cph (KtY cc_ cm_ ca_ ch_h (v 8) (v 9) (v 10))) (Row 0 10 ++ [v 11]).
Definition c3x := cohp (firstn 11 Dca) [8; 9; 10] (eqt_ cm_ ca_) (cph kA) cZa (Row 0 11).
Definition t3x (A : Ty name) x y z w p q r := under [star; star; ob 0 1; ob 0 1; eq_ty cc_; eq_ty cc_; eqt_ cc_ (cE 2 3 5); eqt_ cc_ (cE 2 3 5); eqt_ cc_ (cE 2 3 5); eqt_ cc_ (cE 2 3 5); eqv (eqt_ cc_ (cE 2 3 5)) (v 6) (v 7); eqv (eqt_ cc_ (cE 2 3 5)) (v 7) (v 8); eqv (eqt_ cc_ (cE 2 3 5)) (v 8) (v 9)]
  (eqt_ cc_ (cE 2 3 5)) (v 6) (v 9) (match A with eqv (eqv (arr star a b) s t) X Y => [a; b; s; t; X; Y; x; y; z; w; p; q; r] | _ => [] end).
Definition same_x := t3x (eqt_ cm_ ca_) (v 11) (cph kX) (cph kA) cZa c1x cgk c3x.
Lemma Dca_ok : ok_ctx name T (ctx_of Dca). Proof. apply closed_sound. vmc. Qed.
Lemma same_x_ok : ok_tm name T (ctx_of Dca) same_x (eqv (eqt_ cm_ ca_) (v 11) cZa). Proof. apply ctm_sound. vmc. Qed.
(* A point over [e, x, c] whose cell to a given map gives any wanted condition. Over Pk: 8 W, 9 e, 10 x, 11 f, 12 e ≡ f ; up, 13 x ≡ f ; down, 14 c, 15 the wanted condition *)
Definition pm := subst_tm (tm em) (list_sub (jm (v 14) (v 0))). Definition ph6 := subst_tm (pf hl6) (list_sub (jm (v 14) (v 0))). Definition ph7 := subst_tm (pf hl7) (list_sub (jm (v 14) (v 0))).
Definition kup f e k := eqn (v 8) (v 0) (v e) (tm (cmp (mp (v 8) jP f) jup)) k. Definition kdn f x k := eqn (v 8) (v 3) (v x) (tm (cmp (mp (v 8) jP f) jdn)) k.
Definition kM M := eqn (v 8) jP pm (v 11) M.
Definition RAg W f (ue ux : eq_ (K := name)) := ls (ARg (aw W jP f f (v 0)) (lde W (v 0) (v 0) (v 0) (turn ue) (turn ue) (v 0)) (lde W (v 3) (v 0) (v 0) (turn ux) (turn ux) (v 0))).
Definition kRm := RAg (v 8) pm (kup pm 9 ph6) (kdn pm 10 ph7). Definition kRa := RAg (v 8) (v 11) (kup (v 11) 9 (v 12)) (kdn (v 11) 10 (v 13)).
Definition kkc := hcs (v 14). Definition kkh := hcs cSt.
Definition pq1 := subst_tm (jne hc lsF (turn (RA (tm em) hl6 hl7)) (ls_ (Row 0 5) hsg) (asq_RA em hl6 hl7)) (list_sub (jm (v 14) (v 0))).
Definition pq3 := subst_tm (asq_RA hf_ hue hux) (list_sub (jm (v 14) (v 0))).
Definition aX M w6 w7 := Row 0 5 ++ [v 8; v 9; v 10; pm; v 11; M; ph6; ph7; v 12; v 13; w6; w7].
Definition is_pt X M w6 w7 x t := (ok_tm name T Pk M (eqv (hom (v 8) jP) pm (v 11)) * ok_tm name T Pk w6 (eqt_ (post_ (kM M) jup) (path (turn (kup pm 9 ph6)) [kup (v 11) 9 (v 12)])) *
  ok_tm name T Pk w7 (eqt_ (post_ (kM M) jdn) (path (turn (kdn pm 10 ph7)) [kdn (v 11) 10 (v 13)])) * ok_tm name T Pk x (eqt_ kRm kRa) *
  ok_tm name T Pk t (eqv (eqt_ kkc kkh) (KtY kkc kRm kRa kkh pq1 pq3 x) (v 15)) * (x = sub_ X (aX M w6 w7)))%type.
Lemma pq_ok : ok_tm name T Pk pm (hom (v 8) jP) * ok_tm name T Pk ph6 (eq_ty (kup pm 9 ph6)) * ok_tm name T Pk ph7 (eq_ty (kdn pm 10 ph7)) * ok_tm name T Pk pq1 (eqt_ kkc (turn kRm)) * ok_tm name T Pk pq3 (eqt_ kkh (turn kRa)).
Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma jk_ok kk : ok_tm name T Pk kk (eqv cTy (v 14) cSt) -> ok_sub name T Pk (list_sub (jm (v 14) kk)) (ctx_of PIe).
Proof. intros d. apply (args_known _ _ [12]); [vmc|]. split; [refine (ok_eq _ _ _ _ d _); vmr|exact tt]. Qed.
Definition Dcsp : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)].
Definition csp0 := csp (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6).
Lemma Dcsp_ok : ok_ctx name T (ctx_of Dcsp). Proof. apply closed_sound. vmc. Qed.
Lemma csp_ok : ok_tm name T (ctx_of Dcsp) csp0 (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 4)). Proof. apply ctm_sound. vmc. Qed.
Lemma csp_is k : csp' cSt (v 14) k = sub_ csp0 [v 8; v 1; lhs (hcs cSt); rhs (hcs cSt); cSt; v 14; k]. Proof. vmr. Qed.
Lemma compose_fold (l : list (Tm name)) s : forall r : Sub name, compose (fold_left sub_extend l r) s = fold_left sub_extend (map (fun t => subst_tm t s) l) (compose r s).
Proof. induction l as [|t l IH]; intros r; cbn [fold_left map]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma compose_list (l : list (Tm name)) s : compose (list_sub l) s = list_sub (map (fun t => subst_tm t s) l).
Proof. unfold list_sub. rewrite compose_fold. reflexivity. Qed.
Ltac each := repeat (apply (f_equal2 (@cons (Tm name))); [first [match goal with |- ?a = ?a => reflexivity end|vm_compute; reflexivity]|]); reflexivity.
Lemma aX_of kk : let s := list_sub (jm (v 14) kk) in map (fun t => subst_tm t s) aE = aX (subst_tm (pf hth) s) (subst_tm hv6 s) (subst_tm hv7 s).
Proof. intros s. unfold aE, aX. rewrite !map_app. cbn [Row map app seq List.seq Nat.add]. each. Qed.
Section P.
Context (X : Tm name) (hX : ok_tm name T Qe X Xty).
Lemma mk_pt kk t : ok_tm name T Pk kk (eqv cTy (v 14) cSt) -> ok_tm name T Pk t (eqv (eqv cTy (v 14) cSt) (subst_tm (KtX (XP X)) (list_sub (jm (v 14) kk))) (v 15)) ->
  let s := list_sub (jm (v 14) kk) in is_pt X (subst_tm (pf hth) s) (subst_tm hv6 s) (subst_tm hv7 s) (subst_tm (XP X) s) t.
Proof.
  intros dk dt s. pose proof (jk_ok kk dk) as w. unfold is_pt. repeat split.
  - refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ PIe_ok w point_is) _). clear. vmr.
  - refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ PIe_ok w point_is_up) _). clear. vmr.
  - refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ PIe_ok w point_is_down) _). clear. vmr.
  - refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ PIe_ok w (XP_ok X hX)) _). clear. vmr.
  - refine (ok_eq _ _ _ _ dt _). generalize (XP X). clear. intros x. vmr.
  - unfold XP, sub_. rewrite (proj1 (proj2 Syntax.assoc)); [|exact (tm_scope name T Qe _ _ hX)]. refine (f_equal (subst_tm X) _). rewrite compose_list. exact (f_equal (@list_sub name) (aX_of kk)).
Qed.
Theorem point_for : {M : Tm name & {w6 : Tm name & {w7 : Tm name & {x : Tm name & {t : Tm name & is_pt X M w6 w7 x t}}}}}.
Proof.
  pose proof (KtX_at _ (XP_ok X hX)) as h. do 5 eexists. refine (mk_pt (csp' cSt (v 14) (K1b_ (KtX (XP X)))) _ _ (third__ok _ h)).
  pose proof (K1b__ok _ h) as k. revert k. generalize (K1b_ (KtX (XP X))). clear. intros k d.
  rewrite csp_is. refine (puts _ _ [v 8; v 1; lhs (hcs cSt); rhs (hcs cSt); cSt; v 14; k] _ _ _ Dcsp_ok _ csp_ok _); [apply (args_known _ _ [6]); [vmc|]; split; [refine (ok_eq _ _ _ _ d _); vmr|exact tt]|vmr].
Qed.
End P.
