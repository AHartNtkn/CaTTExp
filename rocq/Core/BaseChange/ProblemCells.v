(* Factorisation problems (W, t, e, m, k, r) over an arrow a, and the coherences that solve them (used in CocartSolve.v). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv.
From CaTTExp Require Import Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps.
From CaTTExp Require Import Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ.
From CaTTExp Require Import Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops.
From CaTTExp Require Import Core.BaseChangeArrow Core.OverIdentity.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
Local Notation ar := (arrow_of n_cell).
(* The cells k and r of a morphism h : σ → τ of the points (W, t, e, m, k, r) of R(a), as those of Core/OverIdentity.v for t, e, m *)
Definition RS := cocart_sig (K := name).
Notation star2 := (comp (v 0) (v 1)).
(* W, V, E, X, p, h, n, n′, q, e, e′, q′, m, m′, m ≡ h ◃ m′ : then m ▹ p ≡ h ◃ (m′ ▹ p) *)
Definition DM : list (Ty name) := [star; star; star; star; ob 2 3; ob 0 1; ob 0 2; ob 1 2; eqv (ob 0 2) (v 6) (comp (v 0) (v 1) (v 5) (v 2) (v 7)); ob 0 2; ob 1 2; eqv (ob 0 2) (v 9) (comp (v 0) (v 1) (v 5) (v 2) (v 10));
  cl 0 2 6 9; cl 1 2 7 10; eqv (cl 0 2 6 9) (v 12) (carry (v 0) (v 2) (v 6) (v 9) (comp (v 0) (v 1) (v 5) (v 2) (v 7)) (comp (v 0) (v 1) (v 5) (v 2) (v 10)) (v 8) (v 11) (lwhisker (v 0) (v 1) (v 5) (v 2) (v 7) (v 10) (v 13)))].
Definition cP W V E X p h n n' q e e' q' m' := let o x x' q := after_c W E x V h x' X p q in let xp Z x := comp Z E x X p in
  carry W X (xp W n) (xp W e) (comp W V h X (xp V n')) (comp W V h X (xp V e')) (o n n' q) (o e e' q') (lwhisker W V h X (xp V n') (xp V e') (whisker V E n' e' m' X p)).
Definition CM l := under DM (arr (ob 0 3) (comp (v 0) (v 2) (v 6) (v 3) (v 4)) (comp (v 0) (v 2) (v 9) (v 3) (v 4))) (whisker (v 0) (v 2) (v 6) (v 9) (v 12) (v 3) (v 4))
  (cP (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 13)) l.
(* W, V, X, h, three maps x ≡ h ; x′, and M, A, k with M′ ≡ A′ ; k′ : then M ≡ A ; k *)
Definition co3 i i' q j j' q' m' := let o i := comp (v 0) (v 1) (v 3) (v 2) (v i) in carry (v 0) (v 2) (v i) (v j) (o i') (o j') (v q) (v q') (lwhisker (v 0) (v 1) (v 3) (v 2) (v i') (v j') (v m')).
Definition Dr : list (Ty name) := let q i i' := eqv (ob 0 2) (v i) (comp (v 0) (v 1) (v 3) (v 2) (v i')) in
  [star; star; star; ob 0 1; ob 0 2; ob 1 2; q 4 5; ob 0 2; ob 1 2; q 7 8; ob 0 2; ob 1 2; q 10 11;
   cl 0 2 4 10; cl 1 2 5 11; eqv (cl 0 2 4 10) (v 13) (co3 4 5 6 10 11 12 14); cl 0 2 4 7; cl 1 2 5 8; eqv (cl 0 2 4 7) (v 16) (co3 4 5 6 7 8 9 17); cl 0 2 7 10; cl 1 2 8 11; eqv (cl 0 2 7 10) (v 19) (co3 7 8 9 10 11 12 20);
   eqv (cl 1 2 5 11) (v 14) (comp2 (v 1) (v 2) (v 5) (v 8) (v 17) (v 11) (v 20))].
Definition CR l := under Dr (cl 0 2 4 10) (v 13) (comp2 (v 0) (v 2) (v 4) (v 7) (v 16) (v 10) (v 19)) l.
(* at 1 *)
Definition qb i := eqv (ob 0 1) (v i) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v i)).
Definition hb i j := eqv (qb i) (v j) (unit_r (v 0) (v 1) (v i)).
Definition cb i j qi qj m := let o i := comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v i) in carry (v 0) (v 1) (v i) (v j) (o i) (o j) (v qi) (v qj) (lwhisker (v 0) (v 0) (unit_ star (v 0)) (v 1) (v i) (v j) (v m)).
Definition bm i qi hi j qj hj m := base_m (map v [0; 1; i; j; m; qi; hi; qj; hj]).
Definition Db : list (Ty name) := let c i j qi qj m := eqv (cl 0 1 i j) (v m) (cb i j qi qj m) in
  [star; star; ob 0 1; qb 2; hb 2 3; ob 0 1; qb 5; hb 5 6; ob 0 1; qb 8; hb 8 9;
   cl 0 1 2 8; c 2 8 3 9 11; eqv (c 2 8 3 9 11) (v 12) (bm 2 3 4 8 9 10 11); cl 0 1 2 5; c 2 5 3 6 14; eqv (c 2 5 3 6 14) (v 15) (bm 2 3 4 5 6 7 14); cl 0 1 5 8; c 5 8 6 9 17; eqv (c 5 8 6 9 17) (v 18) (bm 5 6 7 8 9 10 17);
   eqv (cl 0 1 2 8) (v 11) (comp2 (v 0) (v 1) (v 2) (v 5) (v 14) (v 8) (v 17))].
Definition Bb := eqv (cl 0 1 2 8) (v 11) (comp2 (v 0) (v 1) (v 2) (v 5) (v 14) (v 8) (v 17)).
Definition Crb := CR [v 0; v 0; v 1; unit_ star (v 0); v 2; v 2; v 3; v 5; v 5; v 6; v 8; v 8; v 9; v 11; v 11; v 12; v 14; v 14; v 15; v 17; v 17; v 18; v 20].
Definition Bcr l := under Db Bb (v 20) Crb l.
Definition t1 := under Dr (cl 0 2 4 10) (v 13) (comp2 (v 0) (v 2) (v 4) (v 7) (v 16) (v 10) (v 19)) (map v (seq 0 23)).
Lemma CM_ok : ok_tm name T (ctx_of DM) (CM (map v (seq 0 15))) (eqv (arr (ob 0 3) (comp (v 0) (v 2) (v 6) (v 3) (v 4)) (comp (v 0) (v 2) (v 9) (v 3) (v 4))) (whisker (v 0) (v 2) (v 6) (v 9) (v 12) (v 3) (v 4))
  (cP (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 13))). Proof. apply ctm_sound. vmc. Qed.
Lemma CR_ok : ok_tm name T (ctx_of Dr) t1 (eqv (cl 0 2 4 10) (v 13) (comp2 (v 0) (v 2) (v 4) (v 7) (v 16) (v 10) (v 19))). Proof. apply ctm_sound. vmc. Qed.
Lemma Db_ok : ok_ctx name T (ctx_of Db). Proof. apply closed_sound. vmc. Qed.
Lemma Crb_ok : ok_tm name T (ctx_of Db) Crb Bb. Proof. apply ctm_sound. vmc. Qed.
Lemma Bcr_ok : ok_tm name T (ctx_of Db) (Bcr (map v (seq 0 21))) (eqv Bb (v 20) Crb). Proof. apply ctm_sound. vmc. Qed.
(* The statements over (7 parameters), σ, τ, h, with σ at i0, τ at i0 + 6, h = hs *)
Section RCells.
Variables sg ta hs ps : list (Tm name). Variables et ee cm ck_ : Tm name. (* the cells of h at t, e, m, k *)
Let W := nt sg 0. Let V := nt ta 0. Let H := nt hs 0. Let P i := nt ps i.
Let t := nt sg 1. Let t' := nt ta 1. Let e := nt sg 2. Let e' := nt ta 2.
Definition rN c := after_c W (P 3) t V H t' (P 0) (P c) et.
Definition rtc Z s c := comp Z (P 3) s (P 0) (P c).
Definition rwh Z x y m := whisker Z (P 0) x y m (P 1) (P 2).
Definition rlw Z s := lwhisker Z (P 3) s (P 0) (P 4) (P 5) (P 6).
Definition rX Z x := comp Z (P 0) x (P 1) (P 2).
Definition rpX x x' q := after_c W (P 0) x V H x' (P 1) (P 2) q.
Definition rx0 := rX W (rtc W t 4). Definition rx0' := rX V (rtc V t' 4). Definition rp0 := rpX (rtc W t 4) (rtc V t' 4) (rN 4).
Definition rx1 := rX W (rtc W t 5). Definition rx1' := rX V (rtc V t' 5). Definition rp1 := rpX (rtc W t 5) (rtc V t' 5) (rN 5).
Definition rx2 := rX W e. Definition rx2' := rX V e'. Definition rp2 := rpX e e' ee.
Definition hof x' := comp W V H (P 1) x'.
Definition k_ty := eqv (arr (hom W (P 1)) rx1 rx2) (nt sg 4) (carry W (P 1) rx1 rx2 (hof rx1') (hof rx2') rp1 rp2 (lwhisker W V H (P 1) rx1' rx2' (nt ta 4))).
(* t ◃ a *)
Definition ra := under [star; star; star; star; ob 0 1; ob 0 2; ob 1 2; eqv (ob 0 2) (v 5) (comp (v 0) (v 1) (v 4) (v 2) (v 6)); ob 2 3; ob 2 3; cl 2 3 8 9]
  (arr (ob 0 3) (comp (v 0) (v 2) (v 5) (v 3) (v 8)) (comp (v 0) (v 2) (v 5) (v 3) (v 9))) (lwhisker (v 0) (v 2) (v 5) (v 3) (v 8) (v 9) (v 10))
  (let n i := comp (v 1) (v 2) (v 6) (v 3) (v i) in let q i := after_c (v 0) (v 2) (v 5) (v 1) (v 4) (v 6) (v 3) (v i) (v 7) in
   carry (v 0) (v 3) (comp (v 0) (v 2) (v 5) (v 3) (v 8)) (comp (v 0) (v 2) (v 5) (v 3) (v 9)) (comp (v 0) (v 1) (v 4) (v 3) (n 8)) (comp (v 0) (v 1) (v 4) (v 3) (n 9)) (q 8) (q 9) (lwhisker (v 0) (v 1) (v 4) (v 3) (n 8) (n 9) (lwhisker (v 1) (v 2) (v 6) (v 3) (v 8) (v 9) (v 10))))
  [W; V; P 3; P 0; H; t; t'; et; P 4; P 5; P 6].
Definition rcM := CM [W; V; P 0; P 1; P 2; H; rtc W t 4; rtc V t' 4; rN 4; e; e'; ee; nt sg 3; nt ta 3; cm].
Definition rcA := CM [W; V; P 0; P 1; P 2; H; rtc W t 4; rtc V t' 4; rN 4; rtc W t 5; rtc V t' 5; rN 5; rlw W t; rlw V t'; ra].
Definition rM := rwh W (rtc W t 4) e (nt sg 3). Definition rM' := rwh V (rtc V t' 4) e' (nt ta 3).
Definition rA := rwh W (rtc W t 4) (rtc W t 5) (rlw W t). Definition rA' := rwh V (rtc V t' 4) (rtc V t' 5) (rlw V t').
Definition r_args := [W; V; P 1; H; rx0; rx0'; rp0; rx1; rx1'; rp1; rx2; rx2'; rp2; rM; rM'; rcM; rA; rA'; rcA; nt sg 4; nt ta 4; ck_; nt ta 5].
Definition r_ty := eqv (eqv (arr (hom W (P 1)) rx0 rx2) rM (comp2 W (P 1) rx0 rx1 rA rx2 (nt sg 4))) (nt sg 5) (CR r_args).
End RCells.
(* the four cells of a morphism *)
Definition q7 := cell_n 7 RS 0 3 4.
Section KR.
Variables sg ta hs ps : list (Tm name).
Definition e1 := endn 7 RS 0 3 1. Definition e2 := endn 7 RS 0 3 2.
Definition gg i := map v (seq i 6).
Definition o6 sg ps := onesn 7 RS sg ps.
Definition p7 := map v (seq 0 7).
Definition Ck : Ty name := k_ty (gg 7) (gg 13) (gg 19) p7 (e1 (gg 7) (gg 13) (gg 19) p7) (e2 (gg 7) (gg 13) (gg 19) p7).
(* after_c twice at 1 *)
Definition bN sg ps c := let et := e1 sg sg (o6 sg ps) ps in base_c (nt sg 0) (nt ps 3) (nt ps 0) (nt ps c) (nt sg 1) et (endb 7 RS 0 3 1 sg ps).
Definition bX sg ps x q hq := base_c (nt sg 0) (nt ps 0) (nt ps 1) (nt ps 2) x q hq.
Section Base.
Variables s ps0 : list (Tm name).
Let W := nt s 0. Let P i := nt ps0 i. Let o := o6 s ps0.
Let et := e1 s s o ps0. Let ee := e2 s s o ps0.
Let nN c := rN s s o ps0 et c.
Definition bt c := rtc ps0 W (nt s 1) c.
Definition b0 c := [rX ps0 W (bt c); rpX s s o ps0 (bt c) (bt c) (nN c); bX s ps0 (bt c) (nN c) (bN s ps0 c)].
Definition be := [rX ps0 W (nt s 2); rpX s s o ps0 (nt s 2) (nt s 2) ee; bX s ps0 (nt s 2) ee (endb 7 RS 0 3 2 s ps0)].
Definition bk_ := base_m ([W; P 1; nt (b0 5) 0; nt be 0; nt s 4] ++ skipn 1 (b0 5) ++ skipn 1 be).
End Base.
Definition cell_k := Cn 7 RS Ck sg ta hs ps (bk_ sg ps).
End KR.
Definition cell_kb sg ps := Cb 7 RS Ck sg ps (bk_ sg ps).
Definition GM := gen_mor 7 RS.
Lemma GM_ok : ok_ctx name T GM. Proof. apply closed_sound. vmc. Qed.
Lemma cell_k_ok : ok_tm name T GM (cell_k (gg 7) (gg 13) (gg 19) p7) Ck. Proof. apply ctm_sound. vmc. Qed.
(* CM and t ◃ a at 1 *)
Definition DN : list (Ty name) := let q i := eqv (ob 0 1) (v i) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v i)) in let c := cb 4 7 5 8 10 in
  [star; star; star; ob 1 2; ob 0 1; q 4; eqv (q 4) (v 5) (unit_r (v 0) (v 1) (v 4)); ob 0 1; q 7; eqv (q 7) (v 8) (unit_r (v 0) (v 1) (v 7)); cl 0 1 4 7; eqv (cl 0 1 4 7) (v 10) c; eqv (eqv (cl 0 1 4 7) (v 10) c) (v 11) (bm 4 5 6 7 8 9 10)].
Definition xN i := comp (v 0) (v 1) (v i) (v 2) (v 3).
Definition LN := CM [v 0; v 0; v 1; v 2; v 3; unit_ star (v 0); v 4; v 4; v 5; v 7; v 7; v 8; v 10; v 10; v 11].
Definition mN := whisker (v 0) (v 1) (v 4) (v 7) (v 10) (v 2) (v 3).
Definition qN i j := after_c (v 0) (v 1) (v i) (v 0) (unit_ star (v 0)) (v i) (v 2) (v 3) (v j).
Definition RN := base_m [v 0; v 2; xN 4; xN 7; mN; qN 4 5; base_c (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6); qN 7 8; base_c (v 0) (v 1) (v 2) (v 3) (v 7) (v 8) (v 9)].
Definition TN := let o i := comp (v 0) (v 0) (unit_ star (v 0)) (v 2) (xN i) in eqv (arr (ob 0 2) (xN 4) (xN 7)) mN (carry (v 0) (v 2) (xN 4) (xN 7) (o 4) (o 7) (qN 4 5) (qN 7 8) (lwhisker (v 0) (v 0) (unit_ star (v 0)) (v 2) (xN 4) (xN 7) mN)).
Definition hN l := under DN TN LN RN l.
Definition DA : list (Ty name) := let q := eqv (ob 0 1) (v 3) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 3)) in
  [star; star; star; ob 0 1; q; eqv q (v 4) (unit_r (v 0) (v 1) (v 3)); ob 1 2; ob 1 2; cl 1 2 6 7].
Definition psA := [v 2; v 0; v 0; v 1; v 6; v 7; v 8].
Definition LA_ := ra [v 0; v 3] [v 0; v 3] [unit_ star (v 0)] psA (v 4).
Definition nA c := comp (v 0) (v 1) (v 3) (v 2) (v c).
Definition qA c := after_c (v 0) (v 1) (v 3) (v 0) (unit_ star (v 0)) (v 3) (v 2) (v c) (v 4).
Definition hqA c := base_c (v 0) (v 1) (v 2) (v c) (v 3) (v 4) (v 5).
Definition tA := lwhisker (v 0) (v 1) (v 3) (v 2) (v 6) (v 7) (v 8).
Definition TA := let o c := comp (v 0) (v 0) (unit_ star (v 0)) (v 2) (nA c) in eqv (arr (ob 0 2) (nA 6) (nA 7)) tA (carry (v 0) (v 2) (nA 6) (nA 7) (o 6) (o 7) (qA 6) (qA 7) (lwhisker (v 0) (v 0) (unit_ star (v 0)) (v 2) (nA 6) (nA 7) tA)).
Definition hA_ l := under DA TA LA_ (base_m [v 0; v 2; nA 6; nA 7; tA; qA 6; hqA 6; qA 7; hqA 7]) l.
Definition Cr : Ty name := let G F := F (gg 7) (gg 13) (gg 19) p7 in r_ty (gg 7) (gg 13) (gg 19) p7 (G e1) (G e2) (G q7) (G cell_k).
Section RBase.
Variables s ps : list (Tm name).
Let W := nt s 0. Let P i := nt ps i. Let o := o6 s ps.
Let et := e1 s s o ps. Let ee := e2 s s o ps. Let tt_ c := rtc ps W (nt s 1) c.
Let hs1 := endb 7 RS 0 3 1 s ps. Let hs2 := endb 7 RS 0 3 2 s ps.
Let ga i := map v (seq i 6).
Definition q7b := Cb 7 RS (Cm 7 RS 0 3 4) s ps (base_m [W; P 0; tt_ 4; nt s 2; nt s 3; rN s s o ps et 4; bN s ps 4; ee; hs2]).
Definition cm1 := q7 s s o ps. Definition ck1 := cell_k s s o ps.
Definition hM := hN [W; P 0; P 1; P 2; tt_ 4; rN s s o ps et 4; bN s ps 4; nt s 2; ee; hs2; nt s 3; cm1; q7b].
Definition ra1 := ra s s o ps et.
Definition hra := hA_ [W; P 3; P 0; nt s 1; et; hs1; P 4; P 5; P 6].
Definition hA1 := hN [W; P 0; P 1; P 2; tt_ 4; rN s s o ps et 4; bN s ps 4; tt_ 5; rN s s o ps et 5; bN s ps 5; rlw ps W (nt s 1); ra1; hra].
Definition br_ := Bcr ([W; P 1] ++ b0 s ps 4 ++ b0 s ps 5 ++ be s ps ++ [rM s ps; rcM s s o ps et ee cm1; hM; rA s ps; rcA s s o ps et; hA1; nt s 4; ck1; cell_kb s ps; nt s 5]).
End RBase.
Definition cell_r sg ta hs ps := Cn 7 RS Cr sg ta hs ps (br_ sg ps).
Lemma hN_ok : ok_tm name T (ctx_of DN) (hN (map v (seq 0 13))) (eqv TN LN RN). Proof. apply ctm_sound. vmc. Qed.
Lemma hA_ok : ctm (ctx_of DA) (hA_ (map v (seq 0 9))) (eqv TA LA_ (base_m [v 0; v 2; nA 6; nA 7; tA; qA 6; hqA 6; qA 7; hqA 7])) = true. Proof. vmc. Qed.
Lemma Cr_ok : ok_tm name T (extend GM Cr) (v 25) Cr. Proof. apply ctm_sound. vmc. Qed.
Lemma cell_r_ok : ok_tm name T GM (cell_r (gg 7) (gg 13) (gg 19) p7) Cr. Proof. apply ctm_sound. vmc. Qed.
