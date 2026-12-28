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
From CaTTExp Require Import Core.BaseChange.SolveCoherences Core.BaseChange.CocartSolve Core.BaseChange.CocartUnique Core.BaseChange.LaterInduction Core.BaseChange.PairInduction Core.ContractPair Core.ContractLater Core.BaseChange.CocartControlA.
(* Calculations with equations between 2-cells a ▹ p ≡ k *)
Definition H4 : Ty name := arr (ob 0 1) (v 2) (v 3).
Definition tt_ x y z p q := trans_ n_cell (v 0) (v 1) (v 2) (v 3) x y z p q.
Definition ss_ x y p := under [star; star; ob 0 1; ob 0 1; H4; H4; eqv H4 (v 4) (v 5)] H4 (v 5) (v 4) [v 0; v 1; v 2; v 3; x; y; p].
(* rotation: x y z w at 4-7, a : x ≡ y, b : y ≡ w, e : x ≡ z, d : z ≡ w, N : a·b ≡ e·d gives e⁻¹·(a·b) ≡ d *)
Definition Drt : list (Ty name) := let H := H4 in [star; star; ob 0 1; ob 0 1; H; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 7); eqv H (v 4) (v 6); eqv H (v 6) (v 7); eqv (eqv H (v 4) (v 7)) (tt_ (v 4) (v 5) (v 7) (v 8) (v 9)) (tt_ (v 4) (v 6) (v 7) (v 10) (v 11))].
Definition ab := tt_ (v 4) (v 5) (v 7) (v 8) (v 9). Definition edd := tt_ (v 4) (v 6) (v 7) (v 10) (v 11).
Definition ei m := tt_ (v 6) (v 4) (v 7) (ss_ (v 4) (v 6) (v 10)) m.
Definition cong1 := (* x z w e m m' : m ≡ m' *) under [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 4) (v 5); eqv H4 (v 4) (v 6); eqv H4 (v 4) (v 6); eqv (eqv H4 (v 4) (v 6)) (v 8) (v 9)] (eqv H4 (v 5) (v 6))
   (tt_ (v 5) (v 4) (v 6) (ss_ (v 4) (v 5) (v 7)) (v 8)) (tt_ (v 5) (v 4) (v 6) (ss_ (v 4) (v 5) (v 7)) (v 9)) [v 0; v 1; v 2; v 3; v 4; v 6; v 7; v 10; ab; edd; v 12].
Definition can1 := under [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 4) (v 5); eqv H4 (v 5) (v 6)] (eqv H4 (v 5) (v 6)) (tt_ (v 5) (v 4) (v 6) (ss_ (v 4) (v 5) (v 7)) (tt_ (v 4) (v 5) (v 6) (v 7) (v 8))) (v 8) [v 0; v 1; v 2; v 3; v 4; v 6; v 7; v 10; v 11].
Definition tw_ s t x y z p q := let E := eqv H4 (v 4) (v 5) in under [star; star; ob 0 1; ob 0 1; H4; H4; E; E; E; eqv E (v 6) (v 7); eqv E (v 7) (v 8)] E (v 6) (v 8) [v 0; v 1; v 2; v 3; s; t; x; y; z; p; q].
Definition rot_ := tw_ (v 6) (v 7) (ei ab) (ei edd) (v 11) cong1 can1.
Lemma rot_ok : ok_ctx name T (ctx_of Drt) * ok_tm name T (ctx_of Drt) rot_ (eqv (eqv H4 (v 6) (v 7)) (ei ab) (v 11)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* cancelling on the right: x y w at 4 5 6, a a' : x ≡ y, b : y ≡ w, N : a·b ≡ a'·b *)
Definition Drc : list (Ty name) := [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 4) (v 5); eqv H4 (v 4) (v 5); eqv H4 (v 5) (v 6); eqv (eqv H4 (v 4) (v 6)) (tt_ (v 4) (v 5) (v 6) (v 7) (v 9)) (tt_ (v 4) (v 5) (v 6) (v 8) (v 9))].
Definition mb i := tt_ (v 4) (v 5) (v 6) (v i) (v 9). Definition mbb m := tt_ (v 4) (v 6) (v 5) m (ss_ (v 5) (v 6) (v 9)).
Definition cong2 := under [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 5) (v 6); eqv H4 (v 4) (v 6); eqv H4 (v 4) (v 6); eqv (eqv H4 (v 4) (v 6)) (v 8) (v 9)] (eqv H4 (v 4) (v 5))
   (tt_ (v 4) (v 6) (v 5) (v 8) (ss_ (v 5) (v 6) (v 7))) (tt_ (v 4) (v 6) (v 5) (v 9) (ss_ (v 5) (v 6) (v 7))) [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 9; mb 7; mb 8; v 10].
Definition D2c := [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 4) (v 5); eqv H4 (v 5) (v 6)].
Definition can2 i := under D2c (eqv H4 (v 4) (v 5)) (tt_ (v 4) (v 6) (v 5) (tt_ (v 4) (v 5) (v 6) (v 7) (v 8)) (ss_ (v 5) (v 6) (v 8))) (v 7) [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v i; v 9].
Definition can2' i := under D2c (eqv H4 (v 4) (v 5)) (v 7) (tt_ (v 4) (v 6) (v 5) (tt_ (v 4) (v 5) (v 6) (v 7) (v 8)) (ss_ (v 5) (v 6) (v 8))) [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v i; v 9].
Definition rc_ := tw_ (v 4) (v 5) (v 7) (mbb (mb 7)) (v 8) (can2' 7) (tw_ (v 4) (v 5) (mbb (mb 7)) (mbb (mb 8)) (v 8) cong2 (can2 8)).
Lemma rc_ok : ok_ctx name T (ctx_of Drc) * ok_tm name T (ctx_of Drc) rc_ (eqv (eqv H4 (v 4) (v 5)) (v 7) (v 8)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* f1 ≡ w1, f2 ≡ w2 and f1 ≡ M ≡ f2 with their images give w1 ≡ w2 with its image. 0 W 1 E 2 X 3 p 4 x 5 y; 6 w1, 7 f1, 8 h1 : f1 ≡ w1, 9 M, 10 p1 : f1 ≡ M, 11 k, 12 K : M ▹ p ≡ k, 13 κ1; 14 its value; 15 w2, 16 f2, 17 h2, 18 p2, 19 κ2, 20 its value *)
Definition xw i := whisker (v 0) (v 1) (v 4) (v 5) (v i) (v 2) (v 3).
Definition P6 i := comp (v 0) (v 1) (v i) (v 2) (v 3).
Definition trw x y z p q := trans_ n_cell (v 0) (v 2) (P6 4) (P6 5) x y z p q.
Definition syw x y p := under [star; star; ob 0 1; ob 0 1; H4; H4; eqv H4 (v 4) (v 5)] H4 (v 5) (v 4) [v 0; v 2; P6 4; P6 5; x; y; p].
Definition wcw a b h := subst_tm (under wpD wpB (wpx 6) (wpx 7) (Row 0 9)) (list_sub [v 0; v 1; v 2; v 3; v 4; v 5; v a; v b; v h]).
Definition Hu6 := arr (ob 0 1) (v 4) (v 5).
Definition valw w f h p := (* (h ▹ p)⁻¹ · ((p ▹ p) · K) *) trw (xw w) (xw f) (v 11) (syw (xw f) (xw w) (wcw f w h)) (trw (xw f) (xw 9) (v 11) (wcw f 9 p) (v 12)).
Definition K5l : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; Hu6; Hu6; eqv Hu6 (v 7) (v 6); Hu6; eqv Hu6 (v 7) (v 9); wpB; eqv wpB (xw 9) (v 11); eqv wpB (xw 6) (v 11); eqv (eqv wpB (xw 6) (v 11)) (valw 6 7 8 10) (v 13);
  Hu6; Hu6; eqv Hu6 (v 16) (v 15); eqv Hu6 (v 16) (v 9); eqv wpB (xw 15) (v 11); eqv (eqv wpB (xw 15) (v 11)) (valw 15 16 17 18) (v 19)].
Definition u5 := under [star; star; ob 0 1; ob 0 1; H4; H4; H4; H4; H4; eqv H4 (v 5) (v 4); eqv H4 (v 5) (v 6); eqv H4 (v 7) (v 8); eqv H4 (v 7) (v 6)] H4 (v 4) (v 8) [v 0; v 1; v 4; v 5; v 6; v 7; v 9; v 16; v 15; v 8; v 10; v 17; v 18].
Definition c5 := under K5l (eqv wpB (xw 6) (v 11)) (v 13) (trw (xw 6) (xw 15) (v 11) (subst_tm (under wpD wpB (wpx 6) (wpx 7) (Row 0 9)) (list_sub [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 15; u5])) (v 19)) (Row 0 21).
Lemma K5_ok : ok_ctx name T (ctx_of K5l) * ok_tm name T (ctx_of K5l) u5 (eqv Hu6 (v 6) (v 15)) * ok_tm name T (ctx_of K5l) c5 (eqv (eqv wpB (xw 6) (v 11)) (v 13) (trw (xw 6) (xw 15) (v 11) (subst_tm (under wpD wpB (wpx 6) (wpx 7) (Row 0 9)) (list_sub [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 15; u5])) (v 19))).
Proof. split; [split|]; [apply closed_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.
(* N : e·d ≡ a·b and c : e ≡ e′ give e′⁻¹·(a·b) ≡ d *)
Definition Dr2 : list (Ty name) := let H := H4 in [star; star; ob 0 1; ob 0 1; H; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 7); eqv H (v 4) (v 6); eqv H (v 6) (v 7); eqv (eqv H (v 4) (v 7)) (tt_ (v 4) (v 6) (v 7) (v 10) (v 11)) (tt_ (v 4) (v 5) (v 7) (v 8) (v 9));
  eqv H (v 4) (v 6); eqv (eqv H (v 4) (v 6)) (v 10) (v 13)].
Definition syE s t x y p := let E := eqv H4 (v 4) (v 5) in under [star; star; ob 0 1; ob 0 1; H4; H4; E; E; eqv E (v 6) (v 7)] E (v 7) (v 6) [v 0; v 1; v 2; v 3; s; t; x; y; p].
Definition ei' m := tt_ (v 6) (v 4) (v 7) (ss_ (v 4) (v 6) (v 13)) m.
Definition cong3 := under (firstn 11 Dr2 ++ [eqv H4 (v 4) (v 6); eqv (eqv H4 (v 4) (v 6)) (v 10) (v 11)]) (eqv H4 (v 6) (v 7)) (tt_ (v 6) (v 4) (v 7) (ss_ (v 4) (v 6) (v 11)) ab) (ei ab) (Row 0 11 ++ [v 13; v 14]).
Definition rot2 := tw_ (v 6) (v 7) (ei' ab) (ei ab) (v 11) cong3 (subst_tm rot_ (list_sub (Row 0 12 ++ [syE (v 4) (v 7) edd ab (v 12)]))).
Lemma rot2_ok : ok_ctx name T (ctx_of Dr2) * ok_tm name T (ctx_of Dr2) rot2 (eqv (eqv H4 (v 6) (v 7)) (ei' ab) (v 11)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* P·K ≡ P′·K gives P ≡ P′ *)
