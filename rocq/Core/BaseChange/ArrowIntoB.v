(* An arrow a → b into the base change P from its components α (in E), β (in X) and κ (over S), and its components computed. *)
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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints Core.PullUnit.
From CaTTExp Require Import Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
(* The arrow. 0-4 E S p X i; 5 W, 6 a, 7 b, 8 α, 9 β, 10 V, 11 s, 12 t, 13 i : s → t, 14 hE, 15 hY, 16 C : hE ; p ≡ hY ; i, 17 L : V → P, 18 19 its components, 20 its cell,
   21 22 s ; hE ≡ a ; up and t ; hE ≡ b ; up, 23 i ▹ hE is α, 24 25 26 the same for hY and β, 27 28 what C is along s and t *)
Definition bg j := mpv 5 10 (11 + j). Definition bz j := mp (v 5) jP (v (6 + j)). Definition bhE := mpv 10 0 14. Definition bhY := mpv 10 3 15. Definition bL := mp (v 10) jP (v 17).
Definition bC : eq_ (K := name) := eqn (v 10) (v 1) (tm (cmp bhE dp)) (tm (cmp bhY di)) (v 16).
Definition bU : eq_ (K := name) := eqn (v 10) (v 0) (v 14) (tm (cmp bL jup)) (v 18). Definition bD : eq_ (K := name) := eqn (v 10) (v 3) (v 15) (tm (cmp bL jdn)) (v 19).
Definition bCR := path (post_ bU dp) [assoc bL jup dp; pre_ bL jcl; turn (assoc bL jdn di); turn (post_ bD di)].
Definition blE j : eq_ (K := name) := eqn (v 5) (v 0) (tm (cmp (bg j) bhE)) (tm (cmp (bz j) jup)) (v (21 + j)).
Definition blX j : eq_ (K := name) := eqn (v 5) (v 3) (tm (cmp (bg j) bhY)) (tm (cmp (bz j) jdn)) (v (24 + j)).
Definition bCg j := path (turn (assoc (bg j) bhE dp)) [post_ (blE j) dp; mce (bz j); turn (post_ (blX j) di); assoc (bg j) bhY di].
Definition wi_ (Z h : Tm name) := whisker (v 5) (v 10) (v 11) (v 12) (v 13) Z h.
Definition bal := arr (hom (v 5) (v 0)) (tm (cmp (bz 0) jup)) (tm (cmp (bz 1) jup)). Definition bbe := arr (hom (v 5) (v 3)) (tm (cmp (bz 0) jdn)) (tm (cmp (bz 1) jdn)).
Definition bcE := cd_ (v 5) (v 0) (lhs (blE 0)) (lhs (blE 1)) (wi_ (v 0) (v 14)) (rhs (blE 0)) (v 21) (rhs (blE 1)) (v 22).
Definition bcY := cd_ (v 5) (v 3) (lhs (blX 0)) (lhs (blX 1)) (wi_ (v 3) (v 15)) (rhs (blX 0)) (v 24) (rhs (blX 1)) (v 25).
Definition BMl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star; hom (v 5) jP; hom (v 5) jP; bal; bbe; star; ob 5 10; ob 5 10; cl 5 10 11 12; ob 10 0; ob 10 3; eq_ty bC; hom (v 10) jP; eq_ty bU; eq_ty bD; eqt_ bC bCR;
  eq_ty (blE 0); eq_ty (blE 1); eqv bal bcE (v 8); eq_ty (blX 0); eq_ty (blX 1); eqv bbe bcY (v 9); eqt_ (pre_ (bg 0) bC) (bCg 0); eqt_ (pre_ (bg 1) bC) (bCg 1)].
Definition BM := ctx_of BMl.
Lemma BM_ok : ok_ctx name T BM. Proof. apply closed_sound. vmc. Qed.
Lemma DA_ok' : ok_ctx name T DA. Proof. exact DA_ok. Qed.
Definition aDA j := Row 0 5 ++ [v 5; v 10; v (11 + j); v (6 + j); v 14; v 15; v 16; v 17; v 18; v 19; v 20; v (21 + j); v (24 + j); v (27 + j)].
Lemma aDA_ok j : j < 2 -> ok_sub name T BM (list_sub (aDA j)) DA.
Proof. intros h. destruct j as [|[|j]]; [| |lia]; (apply (args_known _ _ []); [vmc|exact tt]). Qed.
Definition bxi j : eq_ (K := name) := eqn (v 5) jP (tm (cmp (bg j) bL)) (v (6 + j)) (sub_ xi_ (aDA j)).
Definition bdu j := path (assoc (bg j) bL jup) [turn (pre_ (bg j) bU); blE j]. Definition bdd j := path (assoc (bg j) bL jdn) [turn (pre_ (bg j) bD); blX j].
(* over BM with ξ0, ξ1 and their values: 29 ξ0, 30 31 its values, 32 ξ1, 33 34 its values *)
Definition vx j : eq_ (K := name) := eqn (v 5) jP (tm (cmp (bg j) bL)) (v (6 + j)) (v (29 + 3 * j)).
Definition vxT j := [eq_ty (vx j); eqt_ (post_ (vx j) jup) (bdu j); eqt_ (post_ (vx j) jdn) (bdd j)].
Definition BXl := BMl ++ vxT 0 ++ vxT 1. Definition BX := ctx_of BXl.
Lemma BX_ok : ok_ctx name T BX. Proof. apply closed_sound. vmc. Qed.
(* the types of these entries see only ξ0 and ξ1 *)
Definition vo := v 0. Definition r29 := Row 0 29.
Definition ty29 := typ BX 29 r29. Definition ty30 x := typ BX 30 (r29 ++ [x]). Definition ty31 x := typ BX 31 (r29 ++ [x; vo]).
Definition ty32 := typ BX 32 (r29 ++ [vo; vo; vo]). Definition ty33 y := typ BX 33 (r29 ++ [vo; vo; vo; y]). Definition ty34 y := typ BX 34 (r29 ++ [vo; vo; vo; y; vo]).
Definition fills x xu xd y yu yd := r29 ++ [x; xu; xd; y; yu; yd].
Lemma fills_ok x xu xd y yu yd : ok_tm name T BM x ty29 -> ok_tm name T BM xu (ty30 x) -> ok_tm name T BM xd (ty31 x) -> ok_tm name T BM y ty32 -> ok_tm name T BM yu (ty33 y) -> ok_tm name T BM yd (ty34 y) ->
  ok_sub name T BM (list_sub (fills x xu xd y yu yd)) BX.
Proof.
  intros a b c a' b' c'. apply (args_known _ _ [29; 30; 31; 32; 33; 34]); [vmc|].
  assert (e30 : typ BX 30 (fills x xu xd y yu yd) = ty30 x) by (vm_compute; reflexivity). assert (e31 : typ BX 31 (fills x xu xd y yu yd) = ty31 x) by (vm_compute; reflexivity).
  assert (e33 : typ BX 33 (fills x xu xd y yu yd) = ty33 y) by (vm_compute; reflexivity). assert (e34 : typ BX 34 (fills x xu xd y yu yd) = ty34 y) by (vm_compute; reflexivity).
  rewrite <- e30 in b. rewrite <- e31 in c. rewrite <- e33 in b'. rewrite <- e34 in c'. exact (a, (b, (c, (a', (b', (c', tt)))))).
Qed.
Definition X0 := sub_ xi_ (aDA 0). Definition X1 := sub_ xi_ (aDA 1).
Lemma ex_ t A j B : ok_tm name T DA t A -> j < 2 -> same_ty (subst_ty A (list_sub (aDA j))) B = true -> ok_tm name T BM (sub_ t (aDA j)) B.
Proof. intros d h e. exact (put _ _ _ _ _ _ DA_ok (aDA_ok j h) d e). Qed.
Lemma e29 : ok_tm name T BM X0 ty29. Proof. refine (ex_ _ _ 0 _ xi_ok _ _); [lia|vmc]. Qed.
Lemma e32 : ok_tm name T BM X1 ty32. Proof. refine (ex_ _ _ 1 _ xi_ok _ _); [lia|vmc]. Qed.
Lemma e30 : ok_tm name T BM (sub_ xiu (aDA 0)) (ty30 X0). Proof. refine (ex_ _ _ 0 _ xiu_ok _ _); [lia|vmc]. Qed.
Lemma e31 : ok_tm name T BM (sub_ xid (aDA 0)) (ty31 X0). Proof. refine (ex_ _ _ 0 _ xid_ok _ _); [lia|vmc]. Qed.
Lemma e33 : ok_tm name T BM (sub_ xiu (aDA 1)) (ty33 X1). Proof. refine (ex_ _ _ 1 _ xiu_ok _ _); [lia|vmc]. Qed.
Lemma e34 : ok_tm name T BM (sub_ xid (aDA 1)) (ty34 X1). Proof. refine (ex_ _ _ 1 _ xid_ok _ _); [lia|vmc]. Qed.
Definition aBX := fills X0 (sub_ xiu (aDA 0)) (sub_ xid (aDA 0)) X1 (sub_ xiu (aDA 1)) (sub_ xid (aDA 1)).
Lemma aBX_ok : ok_sub name T BM (list_sub aBX) BX. Proof. exact (fills_ok _ _ _ _ _ _ e29 e30 e31 e32 e33 e34). Qed.
Definition Lam := cd_ (v 5) jP (tm (cmp (bg 0) bL)) (tm (cmp (bg 1) bL)) (wi_ jP (v 17)) (v 6) (v 29) (v 7) (v 32).
Definition sve j := slv (assoc (bg j) bL jup) (pre_ (bg j) bU) (blE j) (post_ (vx j) jup) (v (30 + 3 * j)).
Definition svx j := slv (assoc (bg j) bL jdn) (pre_ (bg j) bD) (blX j) (post_ (vx j) jdn) (v (31 + 3 * j)).
Definition Lup := trv [v 5; v 10; jP; v 0; v 11; v 12; v 13; v 17; tm jup; v 6; v 29; v 7; v 32; v 14; v 18; v 21; sve 0; v 22; sve 1; v 8; v 23].
Definition Ldn := trv [v 5; v 10; jP; v 3; v 11; v 12; v 13; v 17; tm jdn; v 6; v 29; v 7; v 32; v 15; v 19; v 24; svx 0; v 25; svx 1; v 9; v 26].
Lemma Lam_ok : ok_tm name T BX Lam (arr (hom (v 5) jP) (v 6) (v 7)). Proof. apply ctm_sound. vmc. Qed.
Lemma Lup_ok : ok_tm name T BX Lup (eqv bal (whisker (v 5) jP (v 6) (v 7) Lam (v 0) (tm jup)) (v 8)). Proof. apply ctm_sound. vmc. Qed.
Lemma Ldn_ok : ok_tm name T BX Ldn (eqv bbe (whisker (v 5) jP (v 6) (v 7) Lam (v 3) (tm jdn)) (v 9)). Proof. apply ctm_sound. vmc. Qed.
