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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
(* The cell C : hE ; p ≡ hY ; i made from F1 : hE ; p ≡ T and F2 : hY ; i ≡ T, read along g.
   0 W, 1 V, 2 E, 3 S, 4 X, 5 g : W → V, 6 hE, 7 p, 8 hY, 9 i, 10 T, 11 F1, 12 F2, 13 e, 14 g ; hE ≡ e, 15 y, 16 g ; hY ≡ y, 17 m : e ; p ≡ y ; i, 18 g ; T ≡ e ; p, 19 20 what F1 and F2 are along g *)
Definition gg := mpv 0 1 5. Definition ghE := mpv 1 2 6. Definition gp_ := mpv 2 3 7. Definition ghY := mpv 1 4 8. Definition gi_ := mpv 4 3 9.
Definition ge := mpv 0 2 13. Definition gy := mpv 0 4 15.
Definition gF1 : eq_ (K := name) := eqn (v 1) (v 3) (tm (cmp ghE gp_)) (v 10) (v 11). Definition gF2 : eq_ (K := name) := eqn (v 1) (v 3) (tm (cmp ghY gi_)) (v 10) (v 12).
Definition glE : eq_ (K := name) := eqn (v 0) (v 2) (tm (cmp gg ghE)) (v 13) (v 14). Definition glY : eq_ (K := name) := eqn (v 0) (v 4) (tm (cmp gg ghY)) (v 15) (v 16).
Definition gm : eq_ (K := name) := eqn (v 0) (v 3) (tm (cmp ge gp_)) (tm (cmp gy gi_)) (v 17). Definition glT : eq_ (K := name) := eqn (v 0) (v 3) (comp (v 0) (v 1) (v 5) (v 3) (v 10)) (tm (cmp ge gp_)) (v 18).
Definition grf (f : map_ (K := name)) : eq_ (K := name) := eqn (dom f) (cod_ f) (tm f) (tm f) (refl_ n_cell (hom (dom f) (cod_ f)) (tm f)).
Definition gR1 := path (turn (assoc gg ghE gp_)) [post_ glE gp_; grf (cmp ge gp_); turn glT].
Definition gR2 := path (turn (assoc gg ghY gi_)) [post_ glY gi_; turn gm; turn glT].
Definition GCl : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 1 4; ob 4 3; ob 1 3; eq_ty gF1; eq_ty gF2; ob 0 2; eq_ty glE; ob 0 4; eq_ty glY; eq_ty gm; eq_ty glT; eqt_ (pre_ gg gF1) gR1; eqt_ (pre_ gg gF2) gR2].
Definition GC := ctx_of GCl.
Definition gC := path gF1 [turn gF2].
Definition gCg := path (turn (assoc gg ghE gp_)) [post_ glE gp_; gm; turn (post_ glY gi_); assoc gg ghY gi_].
Definition along_ : Tm name := calc [(0, true, assoc gg ghE gp_); (0, true, post_ glE gp_); (2, true, gm); (3, false, post_ glY gi_); (4, true, assoc gg ghY gi_); (2, false, glT)]
  [(2, 2, grf (cmp ge gp_), (fun g s => path (g 2) [turn (g 2)]), rfc gm);
   (1, 6, pre_ gg gF1, (fun g s => path (turn (g 0)) [g 1; s 0; turn (g 5)]), v 19);
   (5, 6, pre_ gg gF2, (fun g s => path (turn (g 4)) [g 3; turn (g 2); turn (g 5)]), v 20);
   (6, 5, pre_ gg (turn gF2), (fun g s => turn (s 2)), preT gg gF2);
   (1, 5, pre_ gg gC, (fun g s => path (s 1) [s 3]), preN gg [gF1; turn gF2])]
  (fun g s => s 4) (fun g s => path (turn (g 0)) [g 1; g 2; turn (g 3); g 4]).
Lemma GC_ok : ok_ctx name T GC. Proof. apply closed_sound. vmc. Qed.
Lemma along_ok : ok_tm name T GC along_ (eqt_ (pre_ gg gC) gCg). Proof. apply ctm_sound. vmc. Qed.
(* An arrow a → b into P from its two components. 0-4 E S p X i; 5 W, 6 a, 7 b : W → P, 8 α : a ; up → b ; up, 9 β : a ; down → b ; down,
   10 κ : β ▹ i carried along the cells of a and b is α ▹ p *)
Definition la_ := mp (v 5) jP (v 6). Definition lb_ := mp (v 5) jP (v 7).
Definition wh_ (W A a b c : Tm name) (h : map_ (K := name)) := whisker W A a b c (cod_ h) (tm h).
Definition au_ := tm (cmp la_ jup). Definition bu_ := tm (cmp lb_ jup). Definition ad_ := tm (cmp la_ jdn). Definition bd_ := tm (cmp lb_ jdn).
Definition lp := mpv 0 1 2. Definition li_ := mpv 3 1 4.
Definition apS := comp (v 5) (v 0) au_ (v 1) (v 2). Definition bpS := comp (v 5) (v 0) bu_ (v 1) (v 2).
Definition us1_ i := grf (cmp (mp (v 5) (v 0) (if Nat.eqb i 0 then au_ else bu_)) lp).
Definition us2_ i := turn (mce (if Nat.eqb i 0 then la_ else lb_)).
Definition apc := whisker (v 5) (v 0) au_ bu_ (v 8) (v 1) (v 2). Definition bic := whisker (v 5) (v 3) ad_ bd_ (v 9) (v 1) (v 4).
Definition Tka := eqv (arr (hom (v 5) (v 1)) apS bpS) (cd_ (v 5) (v 1) (lhs (us2_ 0)) (lhs (us2_ 1)) bic apS (pf (us2_ 0)) bpS (pf (us2_ 1))) apc.
Definition ALl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star; hom (v 5) jP; hom (v 5) jP; arr (hom (v 5) (v 0)) au_ bu_; arr (hom (v 5) (v 3)) ad_ bd_; Tka].
Definition AL := ctx_of ALl.
Lemma AL_ok : ok_ctx name T AL. Proof. apply closed_sound. vmc. Qed.
(* the maps out of the cylinder on W *)
Definition ps5 := [v 5].
Definition sgE := [v 0; au_; bu_; v 8]. Definition sgX := [v 3; ad_; bd_; v 9]. Definition sgS := [v 1; apS; bpS; apc].
(* carrying along refl *)
Definition K1r := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3] (cl 0 1 2 3) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 2) (refl_ n_cell (ob 0 1) (v 2)) (v 3) (refl_ n_cell (ob 0 1) (v 3))) (v 4) [v 5; v 1; apS; bpS; apc].
Definition argF1 := ps5 ++ sgE ++ sgS ++ [v 2; pf (us1_ 0); pf (us1_ 1); K1r].
Definition argF2 := ps5 ++ sgX ++ sgS ++ [v 4; pf (us2_ 0); pf (us2_ 1); v 10].
Lemma F1a_ok : ok_sub name T AL (list_sub argF1) MY. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma F2a_ok : ok_sub name T AL (list_sub argF2) MY. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* g ; L ≡ a from the components, with its values. Over DA *)
Definition argS := Row 0 5 ++ [v 5; tm dgL; v 8; pf deu; pf ded; agr].
Lemma argS_ok : ok_sub name T DA (list_sub argS) S0. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition xi_ := sub_ (pf mth0) argS. Definition xiu := sub_ mup0 argS. Definition xid := sub_ mdn0 argS.
Definition xiE : eq_ (K := name) := eqn (v 5) jP (tm dgL) (v 8) xi_.
Lemma xi_ok : ok_tm name T DA xi_ (eq_ty xiE). Proof. refine (put _ _ _ _ _ _ S0_ok argS_ok (fst (fst same_components)) _). vmc. Qed.
Lemma xiu_ok : ok_tm name T DA xiu (eqt_ (post_ xiE jup) deu). Proof. refine (put _ _ _ _ _ _ S0_ok argS_ok (snd (fst same_components)) _). vmc. Qed.
Lemma xid_ok : ok_tm name T DA xid (eqt_ (post_ xiE jdn) ded). Proof. refine (put _ _ _ _ _ _ S0_ok argS_ok (snd same_components) _). vmc. Qed.
(* from x ≡ a · u⁻¹ · l to l ≡ u · a⁻¹ · x *)
Definition Dsv : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 5) (v 3); ob 0 1; eqv (ob 0 1) (v 5) (v 7); eqv (ob 0 1) (v 2) (v 7);
  eqv (eqv (ob 0 1) (v 2) (v 7)) (v 9) (pf (path (eqn (v 0) (v 1) (v 2) (v 3) (v 4)) [turn (eqn (v 0) (v 1) (v 5) (v 3) (v 6)); eqn (v 0) (v 1) (v 5) (v 7) (v 8)]))].
Definition slv_ := under Dsv (eqv (ob 0 1) (v 5) (v 7)) (v 8) (pf (path (eqn (v 0) (v 1) (v 5) (v 3) (v 6)) [turn (eqn (v 0) (v 1) (v 2) (v 3) (v 4)); eqn (v 0) (v 1) (v 2) (v 7) (v 9)])).
Definition slv (a u l x : eq_ (K := name)) w := slv_ [from l; to l; lhs a; rhs a; pf a; lhs l; pf u; rhs l; pf l; pf x; w].
(* (c carried along ξ and ζ) ▹ u, when ξ ▹ u and ζ ▹ u are known: 0 W, 1 V, 2 P, 3 E, 4 5 s, t : W → V, 6 i, 7 L, 8 u, 9 a, 10 ξ, 11 b, 12 ζ, 13 hE, 14 U : hE ≡ L ; u,
   15 s ; hE ≡ a ; u, 16 it is s ◃ U · assoc⁻¹ · ξ ▹ u, 17 18 the same for t, 19 α, 20 i ▹ hE carried is α *)
Definition tL := mpv 1 2 7. Definition tu := mpv 2 3 8. Definition tU : eq_ (K := name) := eqn (v 1) (v 3) (v 13) (tm (cmp tL tu)) (v 14).
Definition tg i := mpv 0 1 (4 + i). Definition ta_ i := mpv 0 2 (9 + 2 * i).
Definition tx i : eq_ (K := name) := eqn (v 0) (v 2) (tm (cmp (tg i) tL)) (v (9 + 2 * i)) (v (10 + 2 * i)).
Definition tl_ i : eq_ (K := name) := eqn (v 0) (v 3) (comp (v 0) (v 1) (v (4 + i)) (v 3) (v 13)) (tm (cmp (ta_ i) tu)) (v (15 + 2 * i)).
Definition tr_ i := path (pre_ (tg i) tU) [turn (assoc (tg i) tL tu); post_ (tx i) tu].
Definition tal := arr (ob 0 3) (tm (cmp (ta_ 0) tu)) (tm (cmp (ta_ 1) tu)).
Definition tcd := cd_ (v 0) (v 3) (lhs (tl_ 0)) (lhs (tl_ 1)) (whisker (v 0) (v 1) (v 4) (v 5) (v 6) (v 3) (v 13)) (rhs (tl_ 0)) (v 15) (rhs (tl_ 1)) (v 17).
Definition Dtr : list (Ty name) := [star; star; star; star; ob 0 1; ob 0 1; cl 0 1 4 5; ob 1 2; ob 2 3; ob 0 2; eq_ty (tx 0); ob 0 2; eq_ty (tx 1); ob 1 3; eq_ty tU; eq_ty (tl_ 0); eqt_ (tl_ 0) (tr_ 0); eq_ty (tl_ 1); eqt_ (tl_ 1) (tr_ 1); tal; eqv tal tcd (v 19)].
Definition tLa := cd_ (v 0) (v 2) (lhs (tx 0)) (lhs (tx 1)) (whisker (v 0) (v 1) (v 4) (v 5) (v 6) (v 2) (v 7)) (v 9) (v 10) (v 11) (v 12).
Definition tval := whisker (v 0) (v 2) (v 9) (v 11) tLa (v 3) (v 8).
Definition trv := under Dtr tal tval (v 19).
Lemma Dtr_ok : ok_ctx name T (ctx_of Dtr). Proof. apply closed_sound. vmc. Qed.
Lemma tLa_ok : ok_tm name T (ctx_of Dtr) tLa (arr (ob 0 2) (v 9) (v 11)). Proof. apply ctm_sound. vmc. Qed.
Lemma trv_ok : ok_tm name T (ctx_of Dtr) (trv (Row 0 21)) (eqv tal tval (v 19)). Proof. apply ctm_sound. vmc. Qed.
