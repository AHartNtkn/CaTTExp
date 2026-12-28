(* A factorisation problem over a cocartesian arrow has a solution, with its cell over the base. *)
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
From CaTTExp Require Import Core.BaseChange.SolveCoherences.
Ltac vmr := vm_compute; reflexivity.
(* The solution of a factorisation problem σ = (W, t, e, m, k, r) over a cocartesian a : 0–6 E X p T u v a, 7 8 the inverse of χ(a) *)
Section Solve.
Variable s : list (Tm name).
Let W := nt s 0.
Definition sL := chi_of Lall.
Definition hsv := last_lifts n_st 7 cocart_sig gR s. Definition hsc := last_lifts n_st 7 cocart_sig gR sL.
Definition ets := e1 s Rall hsv gR. Definition ees := e2 s Rall hsv gR. Definition etc := e1 sL Rall hsc gR. Definition eec := e2 sL Rall hsc gR.
Definition tL := nt Lall 1. Definition eL := nt Lall 2. Definition wL := nt Lall 3.
Definition g0 := [W; Lx; Rx; toR s; tm ch; v 7; v 8].
Definition tpN c := [rtc gR W (nt s 1) c; rtc gR Rx (nt Rall 1) c; rtc gR Lx tL c; rN s Rall hsv gR ets c; rN sL Rall hsc gR etc c].
Definition tpE := [nt s 2; nt Rall 2; eL; ees; eec].
Definition xT (T : list (Tm name)) := [rX gR W (nt T 0); rX gR Rx (nt T 1); rX gR Lx (nt T 2); rpX s Rall hsv gR (nt T 0) (nt T 1) (nt T 3); rpX sL Rall hsc gR (nt T 2) (nt T 1) (nt T 4)].
Definition cf_ Z T T' c := f3' (g0 ++ [Z] ++ T ++ T' ++ c).
Definition cm_ := [nt s 3; nt Rall 3; nt sL 3; q7 s Rall hsv gR; q7 sL Rall hsc gR].
Definition ca_ := [rlw gR W (nt s 1); rlw gR Rx (nt Rall 1); rlw gR Lx tL; ra s Rall hsv gR ets; ra sL Rall hsc gR etc].
Definition ck_ := [nt s 4; nt Rall 4; nt sL 4; cell_k s Rall hsv gR; cell_k sL Rall hsc gR].
Definition yy := subst_tm hy (list_sub g0).
Definition hE T := h4' (g0 ++ [v 0] ++ T). Definition hX T := h4' (g0 ++ [v 1] ++ xT T). Definition hX5 T := h5' (g0 ++ [v 0] ++ T ++ [v 1; v 2]).
Definition t3 (T : list (Tm name)) := [nt T 0; nt T 2; hE T].
(* the solution, and its two cells *)
Definition sw := carry W (v 0) (rtc gR W (nt s 1) 5) (nt s 2) (comp W Lx yy (v 0) (rtc gR Lx tL 5)) (comp W Lx yy (v 0) eL) (hE (tpN 5)) (hE tpE) (lwhisker W Lx yy (v 0) (rtc gR Lx tL 5) eL wL).
Definition smu := mu_ ([W; Lx; v 0; yy] ++ t3 (tpN 4) ++ t3 (tpN 5) ++ t3 tpE ++ [rlw gR Lx tL; rlw gR W (nt s 1); cf_ (v 0) (tpN 4) (tpN 5) ca_; wL; nt s 3; cf_ (v 0) (tpN 4) tpE cm_]).
Definition ska := ka_ ([W; Lx; v 0; yy; v 1; v 2] ++ t3 (tpN 5) ++ t3 tpE ++ [wL; hX (tpN 5); hX5 (tpN 5); hX tpE; hX5 tpE; nt s 4; cf_ (v 1) (xT (tpN 5)) (xT tpE) ck_]).
Definition srr := RR [W; v 0; v 1; v 2; rtc gR W (nt s 1) 4; rtc gR W (nt s 1) 5; nt s 2; rlw gR W (nt s 1); sw; nt s 3; smu; nt s 4; ska].
Definition cMs := [rM s gR; rM Rall gR; rM sL gR; rcM s Rall hsv gR ets ees (q7 s Rall hsv gR); rcM sL Rall hsc gR etc eec (q7 sL Rall hsc gR)].
Definition cAs := [rA s gR; rA Rall gR; rA sL gR; rcA s Rall hsv gR ets; rcA sL Rall hsc gR etc].
Definition srho := [ (* r ≡ CR ≡ CR ≡ RR *)
  f2' (g0 ++ [v 1] ++ xT (tpN 4) ++ xT (tpN 5) ++ xT tpE ++ cMs ++ cAs ++ ck_ ++ [nt s 5; nt Rall 5; nt sL 5; cell_r s Rall hsv gR; cell_r sL Rall hsc gR]);
  rr_ [v 0];
  rh_ ([W; Lx; v 0; yy; v 1; v 2] ++ t3 (tpN 4) ++ t3 (tpN 5) ++ t3 tpE ++ [hX (tpN 4); hX5 (tpN 4); hX (tpN 5); hX5 (tpN 5); hX tpE; hX5 tpE;
    rlw gR Lx tL; rlw gR W (nt s 1); cf_ (v 0) (tpN 4) (tpN 5) ca_; wL; nt s 3; cf_ (v 0) (tpN 4) tpE cm_; nt s 4; cf_ (v 1) (xT (tpN 5)) (xT tpE) ck_; nt s 5])].
End Solve.
(* over the parameters and a generic problem at 9 *)
Definition gs := map v (seq 9 6).
Definition DPa : list (Ty name) := [star; star; ob 0 1; star; ob 3 0; ob 3 0; arr (ob 3 0) (v 4) (v 5)].
Definition PQl : list (Ty name) := let u' := rtc gR (v 9) (v 10) 4 in let v' := rtc gR (v 9) (v 10) 5 in let H := hom (v 9) (v 1) in
  firstn 7 DPa ++ [cocart1 n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6); cocart2 n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7); star; ob 9 3; ob 9 0; arr (ob 9 0) u' (v 11);
   arr H (rX gR (v 9) v') (rX gR (v 9) (v 11)); eqv (arr H (rX gR (v 9) u') (rX gR (v 9) (v 11))) (rwh gR (v 9) u' (v 11) (v 12)) (comp2 (v 9) (v 1) (rX gR (v 9) u') (rX gR (v 9) v') (rA gs gR) (rX gR (v 9) (v 11)) (v 13))].
Definition PQ := ctx_of PQl.
Lemma PQ_ok : ok_ctx name T PQ. Proof. apply closed_sound. vmc. Qed.
Definition swT := arr (ob 9 0) (rtc gR (v 9) (v 10) 5) (v 11).
Lemma sw_ok : ok_tm name T PQ (sw gs) swT. Proof. apply ctm_sound. vmc. Qed.
Lemma smu_ok : ok_tm name T PQ (smu gs) (eqv (arr (ob 9 0) (rtc gR (v 9) (v 10) 4) (v 11)) (comp2 (v 9) (v 0) (rtc gR (v 9) (v 10) 4) (rtc gR (v 9) (v 10) 5) (rlw gR (v 9) (v 10)) (v 11) (sw gs)) (v 12)). Proof. apply ctm_sound. vmc. Qed.
Lemma ska_ok : ok_tm name T PQ (ska gs) (eqv (arr (ob 9 1) (rX gR (v 9) (rtc gR (v 9) (v 10) 5)) (rX gR (v 9) (v 11))) (rwh gR (v 9) (rtc gR (v 9) (v 10) 5) (v 11) (sw gs)) (v 13)). Proof. apply ctm_sound. vmc. Qed.
