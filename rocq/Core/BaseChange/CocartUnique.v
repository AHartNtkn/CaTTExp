(* Two solutions of a factorisation problem over a cocartesian arrow are joined by a cell with a chosen image in the base (`factorisations_agree` in CocartFactorisations.v). *)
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
From CaTTExp Require Import Core.BaseChange.SolveCoherences Core.BaseChange.CocartSolve.
Ltac vmr := vm_compute; reflexivity.
Lemma puts G D l t A B : ok_ctx name T D -> ok_sub name T G (list_sub l) D -> ok_tm name T D t A -> subst_ty A (list_sub l) = B -> ok_tm name T G (sub_ t l) B.
Proof. intros w s d <-. exact (Kernel.kernel_subst _ _ D G _ _ _ w s d). Qed.
Lemma ok_eq G t A B : ok_tm name T G t A -> A = B -> ok_tm name T G t B. Proof. now intros h <-. Qed.
(* Uniqueness of the solution at the universal point of L: the solution of the problem of w_L is w_L *)
Definition qe l := under [star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); ob 0 2; ob 1 2; eqv (ob 0 2) (v 6) (comp (v 0) (v 1) (v 3) (v 2) (v 7))] (ob 0 2) (v 6) (comp (v 0) (v 1) (v 4) (v 2) (v 7)) l.
Definition uq n : list (Ty name) := let Q y := eqv (ob 0 2) (v n) (comp (v 0) (v 1) (v y) (v 2) (v (n + 1))) in [ob 0 2; ob 1 2; Q 3; Q 4; eqv (Q 4) (v (n + 3)) (qe [v 0; v 1; v 2; v 3; v 4; v 5; v n; v (n + 1); v (n + 2)])].
Definition ucy y q q' m := let o i := comp (v 0) (v 1) (v y) (v 2) (v i) in carry (v 0) (v 2) (v 6) (v 11) (o 7) (o 12) (v q) (v q') (lwhisker (v 0) (v 1) (v y) (v 2) (v 7) (v 12) m).
Definition Duw : list (Ty name) := [star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4)] ++ uq 6 ++ uq 11 ++ [cl 1 2 7 12; cl 0 2 6 11; eqv (cl 0 2 6 11) (v 17) (ucy 4 9 14 (v 16))].
Definition Uu l := under Duw (cl 0 2 6 11) (ucy 3 8 13 (v 16)) (v 17) l.
Definition GHl : list (Ty name) := [star; star; ob 0 1; eqv star (v 0) (v 1); eqv (ob 0 1) (ar star (v 0) (v 1) (v 3)) (v 2); star; ob 0 5; ob 1 5; eqv (ob 0 5) (v 6) (comp (v 0) (v 1) (v 2) (v 5) (v 7))].
Definition u0_ := unit_ star (v 0).
Definition hyU := subst_tm hy (list_sub [v 0; v 0; v 1; v 2; v 2; v 3; v 4]).
Definition h4U l := subst_tm (h4' [v 0; v 0; v 1; v 2; v 2; v 3; v 4; v 5; v 6; v 7; v 6; v 8; v 8]) (list_sub l).
Definition eU l := under (firstn 5 GHl) (ob 0 0) hyU u0_ l.
Definition qU l := under [star; star; ob 0 1] (ob 0 1) (v 2) (comp (v 0) (v 0) u0_ (v 1) (v 2)) l.
Definition hqU l := under GHl (eqv (ob 0 5) (v 6) (comp (v 0) (v 0) u0_ (v 5) (v 6))) (qU [v 0; v 5; v 6]) (qe [v 0; v 0; v 5; hyU; u0_; eU (map v (seq 0 5)); v 6; v 6; h4U (map v (seq 0 9))]) l.
Definition wU l := let o i := comp (v 0) (v 0) u0_ (v 1) (v i) in
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3] (cl 0 1 2 3) (v 4) (carry (v 0) (v 1) (v 2) (v 3) (o 2) (o 3) (qU [v 0; v 1; v 2]) (qU [v 0; v 1; v 3]) (lwhisker (v 0) (v 0) u0_ (v 1) (v 2) (v 3) (v 4))) l.
Definition PA := ctx_of (firstn 9 PQl).
Definition tvL := rtc gR Lx tL 5.

(* the solution of the problem of w_L *)
Definition U0a T := let x := nt T 0 in let q := nt T 3 in [x; x; h4U [Lx; Rx; tm ch; v 7; v 8; v 0; x; nt T 1; q]; qU [Lx; v 0; x]; hqU [Lx; Rx; tm ch; v 7; v 8; v 0; x; nt T 1; q]].
Definition U0 := Uu ([Lx; Lx; v 0; yy sL; unit_ star Lx; eU [Lx; Rx; tm ch; v 7; v 8]] ++ U0a (tpN sL 5) ++ U0a (tpE sL) ++ [wL; wL; wU [Lx; v 0; tvL; eL; wL]]).
Definition U0T := eqv (arr (hom Lx (v 0)) tvL eL) (sw sL) wL.
(* The solution is natural in W *)
Definition nt_ (sg ta hs : list (Tm name)) := after_c (nt sg 0) (v 3) (nt sg 1) (nt ta 0) (nt hs 0) (nt ta 1) (v 0) (v 5) (endn 3 out_sig 1 0 1 sg ta hs gL).
Definition ne_ sg ta hs := endn 3 out_sig 1 0 2 sg ta hs gL.
Definition tv_ (sg : list (Tm name)) := rtc gR (nt sg 0) (nt sg 1) 5.
Definition along3 sg ta hs m := let W := nt sg 0 in let V := nt ta 0 in let h := nt hs 0 in
  carry W (v 0) (tv_ sg) (nt sg 2) (comp W V h (v 0) (tv_ ta)) (comp W V h (v 0) (nt ta 2)) (nt_ sg ta hs) (ne_ sg ta hs) (lwhisker W V h (v 0) (tv_ ta) (nt ta 2) m).
Definition swc sg := sw (chi_of sg).
Definition CN sg ta hs := eqv (arr (hom (nt sg 0) (v 0)) (tv_ sg) (nt sg 2)) (swc sg) (along3 sg ta hs (swc ta)).
Definition o3 sg := onesn 3 out_sig sg gL.
Definition baseN sg := let W := nt sg 0 in base_m [W; v 0; tv_ sg; nt sg 2; swc sg; nt_ sg sg (o3 sg); base_c W (v 3) (v 0) (v 5) (nt sg 1) (endn 3 out_sig 1 0 1 sg sg (o3 sg) gL) (endb 3 out_sig 1 0 1 sg gL); ne_ sg sg (o3 sg); endb 3 out_sig 1 0 2 sg gL].
Definition Nn sg ta hs := former (n_st (mk_st s_nat true 3 0)) (d_ctx out_sig [] (d_ctx PA [] (d_sub (list_sub gL) (d_ty (CN (map v (seq 9 4)) (map v (seq 13 4)) (map v (seq 17 4))) d_nil)))) (list_sub (map v (seq 0 9) ++ sg ++ ta ++ hs ++ [baseN sg])).
Definition PWl := firstn 9 PQl ++ [star; ob 9 3; ob 9 0; arr (ob 9 0) (rtc gR (v 9) (v 10) 5) (v 11)]. Definition PW := ctx_of PWl.
Definition gw := map v (seq 9 4). Definition hw := last_lifts n_st 3 out_sig gL gw.
Definition cw := cell_n 3 out_sig 1 0 2 gw Lall hw gL.
(* The solution of the problem of w is w *)
Definition Dj : list (Ty name) := [star; star; star; ob 0 1] ++ tri 4 2 ++ tri 7 2 ++ [cl 1 2 5 8; cl 1 2 5 8; eqv (cl 1 2 5 8) (v 10) (v 11); cl 0 2 4 7; eqv (cl 0 2 4 7) (v 13) (cyo 2 4 7 (v 6) (v 9) (v 10)); cl 0 2 4 7; eqv (cl 0 2 4 7) (v 15) (cyo 2 4 7 (v 6) (v 9) (v 11))].
Definition U1 := under Dj (cl 0 2 4 7) (v 13) (v 15) [v 9; Lx; v 0; nt hw 0; tv_ gw; tvL; nt_ gw Lall hw; v 11; eL; ne_ gw Lall hw; swc Lall; wL; U0; swc gw; Nn gw Lall hw; v 12; cw].
Definition U1T := eqv (arr (hom (v 9) (v 0)) (tv_ gw) (v 11)) (swc gw) (v 12).
Lemma PA_ok : ok_ctx name T PA. Proof. apply closed_sound. vmc. Qed.
Lemma PW_ok : ok_ctx name T PW. Proof. apply closed_sound. vmc. Qed.
Lemma U0_ok : ok_tm name T PA U0 U0T. Proof. apply ctm_sound. vmc. Qed.
Definition cwT := eqv (arr (hom (v 9) (v 0)) (tv_ gw) (v 11)) (v 12) (along3 gw Lall hw wL).
Lemma cw_ok : ok_tm name T PW cw cwT. Proof. apply ctm_sound. vmc. Qed.


Lemma U0_w : ok_tm name T PW U0 U0T.
Proof.
  assert (h : ok_sub name T PW (list_sub (Row 0 9)) PA) by (apply (args_known _ _ []); [vmc|exact tt]).
  pose proof (Kernel.kernel_subst _ _ PA PW _ _ _ PA_ok h U0_ok) as d. assert (e1 : subst_tm U0 (list_sub (Row 0 9)) = U0) by vmr. assert (e2 : subst_ty U0T (list_sub (Row 0 9)) = U0T) by vmr. now rewrite e1, e2 in d.
Qed.
Lemma Nn_ok : ok_tm name T PW (Nn gw Lall hw) (CN gw Lall hw). Proof. apply ctm_sound. vmc. Qed.
Definition U1l := [v 9; Lx; v 0; nt hw 0; tv_ gw; tvL; nt_ gw Lall hw; v 11; eL; ne_ gw Lall hw; swc Lall; wL; U0; swc gw; Nn gw Lall hw; v 12; cw].
Lemma U1_ok : ok_tm name T PW U1 U1T.
Proof.
  assert (w : ok_ctx name T (ctx_of Dj)) by (apply closed_sound; vmc).
  assert (d : ok_tm name T (ctx_of Dj) (under Dj (cl 0 2 4 7) (v 13) (v 15) (Row 0 17)) (eqv (cl 0 2 4 7) (v 13) (v 15))) by (apply ctm_sound; vmc).
  assert (e : sub_ (under Dj (cl 0 2 4 7) (v 13) (v 15) (Row 0 17)) U1l = U1) by vmr. rewrite <- e. refine (puts _ _ _ _ _ _ w _ d _); [|unfold U1T; vmr]. clear e. unfold U1l.
  apply (args_known _ _ [12; 14; 16]); [vmc|]. refine (ok_eq _ _ _ _ U0_w _, (ok_eq _ _ _ _ Nn_ok _, (ok_eq _ _ _ _ cw_ok _, tt))); vmr.
Qed.
