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
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Section Control.
Context (lam ds : Tm name) (hlam : ok_tm name T AL lam (arr (hom (v 5) jP) (v 6) (v 7))) (hds : ok_tm name T AL ds (lty (Dof lam ds))).
Definition Lq q := subst_tm lam (list_sub q). Definition dq q := subst_tm ds (list_sub q).
(* the components of λ, and the given ones *)
Definition q0 := let x := lup (v 8) in let y := ldn (v 8) in Row 0 8 ++ [x; y; kn (v 8) x y (refl_ n_cell Ta x) (refl_ n_cell Tb y)].
Definition q1 := Row 0 8 ++ [v 9; v 11; v 13].
Definition DzL := Row 0 9 ++ [Lq q0; Lq q1; v 11; v 15; dq q1; dq q0; v 12].
Definition A1 := subst_ty HA (list_sub (firstn 11 DzL)). Definition S1 := subst_ty SG (list_sub DzL).
Lemma scl : tm_in 11 lam = true. Proof. exact (tm_scope name T AL _ _ hlam). Qed.
Lemma scd : tm_in 11 ds = true. Proof. exact (tm_scope name T AL _ _ hds). Qed.
Lemma Lq_sub q s : length q = 11 -> subst_tm (Lq q) s = Lq (map (fun t => subst_tm t s) q).
Proof. intros h. unfold Lq. rewrite (proj1 (proj2 Syntax.assoc)) by (rewrite list_sub_len, h; exact scl). now rewrite compose_list. Qed.
Lemma dq_sub q s : length q = 11 -> subst_tm (dq q) s = dq (map (fun t => subst_tm t s) q).
Proof. intros h. unfold dq. rewrite (proj1 (proj2 Syntax.assoc)) by (rewrite list_sub_len, h; exact scd). now rewrite compose_list. Qed.
Lemma ty_list (A : Ty name) (l : list (Tm name)) (s : Sub name) : ty_in (length l) A = true -> subst_ty (subst_ty A (list_sub l)) s = subst_ty A (list_sub (map (fun t => subst_tm t s) l)).
Proof. intros h. rewrite (proj1 Syntax.assoc) by (rewrite list_sub_len; exact h). now rewrite compose_list. Qed.
Lemma q0_ok : ok_sub name T AS (list_sub q0) AL. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma q1_ok : ok_sub name T CG (list_sub q1) AL. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma row_CG : ok_sub name T CG (list_sub (Row 0 9)) AS. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma q0C_ok : ok_sub name T CG (list_sub q0) AL.
Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma Lq0_ok : ok_tm name T CG (Lq q0) H_ * ok_tm name T CG (Lq q1) H_ * ok_tm name T CG (dq q0) (eqv Tb (ldn (Lq q0)) (ldn (v 8))) * ok_tm name T CG (dq q1) (eqv Tb (ldn (Lq q1)) (v 11)).
Proof.
  repeat split.
  - refine (puts _ _ _ _ _ _ AL_ok q0C_ok hlam _). vmr.
  - refine (puts _ _ _ _ _ _ AL_ok q1_ok hlam _). vmr.
  - refine (puts _ _ _ _ _ _ AL_ok q0C_ok hds _). unfold Lq. generalize lam. intros l. vmr.
  - refine (puts _ _ _ _ _ _ AL_ok q1_ok hds _). unfold Lq. generalize lam. intros l. vmr.
Qed.
Lemma HA_ty : ok_ty name T (ctx_of (firstn 11 DGl)) HA. Proof. assert (h : ok_ctx name T (extend (ctx_of (firstn 11 DGl)) HA)) by (apply closed_sound; vmc). now inversion h. Qed.
Lemma SG_ty : ok_ty name T (ctx_of DGl) SG. Proof. pose proof SG_ok as h. now inversion h. Qed.
Lemma A1_ty : ok_ty name T CG A1.
Proof.
  destruct Lq0_ok as [[[a b] _] _]. refine (ty_subst name T _ _ _ (_ : ok_sub name T CG (list_sub (firstn 11 DzL)) (ctx_of (firstn 11 DGl))) _ _ HA_ty); [|vmc].
  apply (args_known _ _ [9; 10]); [clear; vmc|]. refine (ok_eq _ _ _ _ a _, (ok_eq _ _ _ _ b _, tt)); clear; vmr.
Qed.
Lemma CGA_ok : ok_ctx name T (extend CG A1). Proof. constructor; [exact CG_ok|exact A1_ty]. Qed.
Lemma up_ t A : ok_tm name T CG t A -> ok_tm name T (extend CG A1) t A. Proof. exact (wk_tm T CG A1 t A CG_ok). Qed.
Lemma DzL_ok : ok_sub name T (extend CG A1) (list_sub DzL) (ctx_of DGl).
Proof.
  destruct Lq0_ok as [[[a b] c] d]. apply (args_known _ _ [9; 10; 12; 13; 14]); [clear; vmc|].
  assert (p : ok_tm name T (extend CG A1) (v 15) A1) by exact (last_ok T CG A1).
  refine (ok_eq _ _ _ _ (up_ _ _ a) _, (ok_eq _ _ _ _ (up_ _ _ b) _, (ok_eq _ _ _ _ p _, (ok_eq _ _ _ _ (up_ _ _ d) _, (ok_eq _ _ _ _ (up_ _ _ c) _, tt))))); clear; vmr.
Qed.
Lemma S1_ty : ok_ty name T (extend CG A1) S1. Proof. refine (ty_subst name T _ _ _ DzL_ok _ _ SG_ty). vmc. Qed.
Lemma scA : ty_in 15 A1 = true. Proof. exact (ty_scope name T CG _ A1_ty). Qed.
Lemma scS : ty_in 16 S1 = true. Proof. exact (ty_scope name T _ _ S1_ty). Qed.
Lemma snoc_sub (l : list (Tm name)) t : list_sub (l ++ [t]) = sub_extend (list_sub l) t. Proof. unfold list_sub. now rewrite fold_left_app. Qed.
(* the pair of terms at 15 arguments z *)
Definition claim G z := {p : Tm name & {q : Tm name & (ok_tm name T G p (subst_ty A1 (list_sub z)) * ok_tm name T G q (subst_ty S1 (list_sub (z ++ [p]))))%type}}.
Lemma not_star (A : Ty name) l : is_star (subst_ty A l) = is_star A. Proof. now destruct A. Qed.
Lemma step P B a zs kl m : m = len (jD P B a zs) -> length kl = 15 -> forallb (tm_in m) kl = true ->
  ok_ctx name T (ctx_of P) -> ok_ty name T (ctx_of P) B -> ok_tm name T (ctx_of P) a B -> last_gaps B = true -> ok_ctx name T (jD P B a zs) -> ok_sub name T (jD P B a zs) (list_sub kl) CG ->
  claim (jB P B a zs) (map (fun t => subst_tm t (later_kap n_cell (ctx_of P) B a (rev zs))) kl) ->
  forall G s, ok_sub name T G s (jD P B a zs) -> claim G (map (fun t => subst_tm t s) kl).
Proof.
  intros em lk ik wP dB da lB wD hk [d [e [hd he]]] G s hs. set (kp := later_kap n_cell (ctx_of P) B a (rev zs)) in *. set (D := jD P B a zs) in *.
  set (A := subst_ty A1 (list_sub kl)). set (S := subst_ty S1 (list_sub (kl ++ [v m]))).
  assert (dA : ok_ty name T D A) by exact (ty_subst name T _ _ _ hk (ctx_scope name T _ CG_ok) _ A1_ty).
  assert (wDA : ok_ctx name T (extend D A)) by now constructor.
  assert (hk' : ok_sub name T (extend D A) (list_sub (kl ++ [v m])) (extend CG A1)).
  { rewrite snoc_sub. constructor; [exact (wk_sub_any T D A _ _ wD CG_ok hk)|]. rewrite em. exact (last_ok T D A). }
  assert (dS : ok_ty name T (extend D A) S) by exact (ty_subst name T _ _ _ hk' (ctx_scope name T _ CGA_ok) _ S1_ty).
  assert (into : forall r p, sub_len r = m -> map (fun t => subst_tm t (sub_extend r p)) (kl ++ [v m]) = map (fun t => subst_tm t r) kl ++ [p]).
  { intros r p lr. rewrite map_app. f_equal.
    - apply map_ext_in. intros t ht. rewrite forallb_forall in ik. apply (proj1 (proj2 unused)). rewrite lr. exact (ik t ht).
    - cbn [map subst_tm]. f_equal. rewrite <- lr. now apply sub_last. }
  assert (atA : forall r, subst_ty A r = subst_ty A1 (list_sub (map (fun t => subst_tm t r) kl))) by (intros r; apply ty_list; rewrite lk; exact scA).
  assert (atS : forall r p, sub_len r = m -> subst_ty S (sub_extend r p) = subst_ty S1 (list_sub (map (fun t => subst_tm t r) kl ++ [p]))).
  { intros r p lr. unfold S. rewrite ty_list by (rewrite length_app, lk; exact scS). now rewrite into. }
  assert (lkp : sub_len kp = m) by (unfold kp; rewrite later_kap_len, em; unfold D; now rewrite <- jD_is).
  assert (l1 : last_gaps A1 = true) by (unfold A1; now rewrite last_subst). assert (l2 : last_gaps S1 = true) by (unfold S1; now rewrite last_subst).
  assert (lA : last_gaps A = true) by (unfold A; now rewrite last_subst). assert (lS : last_gaps S = true) by (unfold S; now rewrite last_subst).
  assert (zA : is_star A = false) by reflexivity. assert (zS : is_star S = false) by reflexivity.
  destruct (J_pair P B a zs A S d e wP dB da lB wD zA dA lA zS dS lS) with (G := G) (s := s) as [p [q [hp hq]]]; [unfold jA; fold kp; now rewrite atA|fold kp; now rewrite atS|exact hs|].
  exists p, q. rewrite atA in hp. rewrite atS in hq by (rewrite em; exact (sub_length T _ _ _ hs)). split; assumption.
Qed.
Definition rx := refl_ n_cell Ta (lup (v 8)). Definition ry := refl_ n_cell Tb (ldn (v 8)).
Definition kz := kn (v 8) (lup (v 8)) (ldn (v 8)) rx ry. Definition Tz := Tk (lup (v 8)) (ldn (v 8)).
Definition zs1 := skipn 11 CGl.
Definition zs2 := [Tk (lup (v 8)) (v 9); eqv (Tk (lup (v 8)) (v 9)) (kn (v 8) (lup (v 8)) (v 9) rx (v 10)) (v 11)].
Definition kl2 := Row 0 9 ++ [lup (v 8); rx; v 9; v 10; v 11; v 12]. Definition kl3 := Row 0 9 ++ [lup (v 8); rx; ldn (v 8); ry; v 9; v 10].
Definition kl4 := Row 0 9 ++ [lup (v 8); rx; ldn (v 8); ry; kz; refl_ n_cell Tz kz].
Definition ctxs := (jD ASl Ta (lup (v 8)) zs1, jD ASl Tb (ldn (v 8)) zs2, jD ASl Tz kz []).
Lemma ctxs_ok : ok_ctx name T (jD ASl Ta (lup (v 8)) zs1) * ok_ctx name T (jD ASl Tb (ldn (v 8)) zs2) * ok_ctx name T (jD ASl Tz kz []). Proof. repeat split; apply closed_sound; vmc. Qed.
Lemma ends_ok : ok_tm name T (ctx_of ASl) (lup (v 8)) Ta * ok_tm name T (ctx_of ASl) (ldn (v 8)) Tb * ok_tm name T (ctx_of ASl) kz Tz. Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma tys_ok : ok_ty name T (ctx_of ASl) Ta * ok_ty name T (ctx_of ASl) Tb * ok_ty name T (ctx_of ASl) Tz.
Proof. destruct ends_ok as [[a b] c]. repeat split; [exact (typed_type name T _ _ _ AS_ok a)|exact (typed_type name T _ _ _ AS_ok b)|exact (typed_type name T _ _ _ AS_ok c)]. Qed.
Lemma kls_ok : ok_sub name T (jD ASl Ta (lup (v 8)) zs1) (list_sub (Row 0 15)) CG * ok_sub name T (jD ASl Tb (ldn (v 8)) zs2) (list_sub kl2) CG * ok_sub name T (jD ASl Tz kz []) (list_sub kl3) CG.
Proof. repeat split; apply (args_known _ _ []); [vmc|exact tt|vmc|exact tt|vmc|exact tt]. Qed.
Lemma bases : jB ASl Ta (lup (v 8)) zs1 = jD ASl Tb (ldn (v 8)) zs2 /\ jB ASl Tb (ldn (v 8)) zs2 = jD ASl Tz kz [] /\ jB ASl Tz kz [] = AS. Proof. split; [|split]; vmr. Qed.
Lemma kaps : map (fun t => subst_tm t (later_kap n_cell (ctx_of ASl) Ta (lup (v 8)) (rev zs1))) (Row 0 15) = map (fun t => subst_tm t (list_sub (Row 0 13))) kl2 /\
  map (fun t => subst_tm t (later_kap n_cell (ctx_of ASl) Tb (ldn (v 8)) (rev zs2))) kl2 = map (fun t => subst_tm t (list_sub (Row 0 11))) kl3 /\
  map (fun t => subst_tm t (later_kap n_cell (ctx_of ASl) Tz kz (rev []))) kl3 = kl4. Proof. split; [|split]; vmr. Qed.
Lemma idl : ok_sub name T (jD ASl Tb (ldn (v 8)) zs2) (list_sub (Row 0 13)) (jD ASl Tb (ldn (v 8)) zs2) * ok_sub name T (jD ASl Tz kz []) (list_sub (Row 0 11)) (jD ASl Tz kz []).
Proof. split; apply (args_known _ _ []); [vmc|exact tt|vmc|exact tt]. Qed.
End Control.
