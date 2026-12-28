(* Four computations about maps that have a common composite, used for one piece of a pushout.

   [WA_ok]    for f : L → L with f ; k ≡ k and a square a ; i ≡ b ; j: the condition that lets the cells
              i ; f ≡ i and j ; f ≡ j be glued holds after k
   [WB_ok]    if j ≡ 1 and j ; i ≡ i ; f, then i ≡ i ; f, with the composite with k that is expected
   [WD_ok]    two cells a ; i ≡ y with the same composite with k give the same cells to y ; k
   [Dcn_ok]   t · g ≡ t · g′ gives g ≡ g′ *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover.
From CaTTExp Require Import Core.PullUnit.
From CaTTExp Require Import Core.PieceEquations.
(* e ▹ x ≡ (f ◃ k) · (e ▹ x′) · (f′ ◃ k)⁻¹ *)
Definition inter' (e k : eq_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 3) (v 4) (v 5) in let K0 := eqn (v 1) (v 2) (v 6) (v 7) (v 8) in let L := post_ E0 (mpv 1 2 6) in
  let R := path (pre_ (mpv 0 1 3) K0) [post_ E0 (mpv 1 2 7); turn (pre_ (mpv 0 1 4) K0)] in
  under [star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); ob 1 2; ob 1 2; eqv (ob 1 2) (v 6) (v 7)] (eq_ty L) (pf L) (pf R) [from e; to e; to k; lhs e; rhs e; pf e; lhs k; rhs k; pf k].
(* an endomorphism f of L with f ; k ≡ k. 0 W, 1 P, 2 Q, 3 L, 4 E; 5 a, 6 b, 7 i : P → L, 8 j : Q → L, 9 k, 10 f, 11 ζ : f ; k ≡ k, 12 c : a ; i ≡ b ; j, 13 i ; f ≡ i, 14 j ; f ≡ j, 15 16 their composites with k *)
Definition wa := mpv 0 1 5. Definition wb := mpv 0 2 6. Definition wi := mpv 1 3 7. Definition wj := mpv 2 3 8. Definition wk := mpv 3 4 9. Definition wf := mpv 3 3 10.
Definition wz : eq_ (K := name) := eqn (v 3) (v 4) (tm (cmp wf wk)) (v 9) (v 11). Definition wc : eq_ (K := name) := eqn (v 0) (v 3) (tm (cmp wa wi)) (tm (cmp wb wj)) (v 12).
Definition wB : eq_ (K := name) := eqn (v 1) (v 3) (tm (cmp wi wf)) (v 7) (v 13). Definition wC : eq_ (K := name) := eqn (v 2) (v 3) (tm (cmp wj wf)) (v 8) (v 14).
Definition wval i := path (assoc i wf wk) [pre_ i wz].
Definition wR := path (turn (pre_ wa wB)) [turn (assoc wa wi wf); post_ wc wf; assoc wb wj wf; pre_ wb wC].
Definition WAl : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 0 2; ob 1 3; ob 2 3; ob 3 4; ob 3 3; eq_ty wz; eq_ty wc; eq_ty wB; eq_ty wC; eqv (eq_ty (post_ wB wk)) (pf (post_ wB wk)) (pf (wval wi)); eqv (eq_ty (post_ wC wk)) (pf (post_ wC wk)) (pf (wval wj))].
Definition wts : Tm name := let P e := post_ e wk in let fk := cmp wf wk in let a := wa in let b := wb in let i := wi in let j := wj in
  calc [(0, true, assoc a i wk); (1, false, pre_ a (pre_ i wz)); (2, false, pre_ a (assoc i wf wk)); (3, false, assoc a (cmp i wf) wk); (2, false, assoc a i fk); (5, false, assoc (cmp a i) wf wk); (0, true, P wc);
     (7, true, assoc b j wk); (8, false, pre_ b (pre_ j wz)); (9, false, pre_ b (assoc j wf wk)); (10, false, assoc b (cmp j wf) wk); (9, false, assoc b j fk); (12, false, assoc (cmp b j) wf wk)]
   [(6, 4, P (assoc a i wf), (fun g s => path (g 5) [g 4; turn (g 2); turn (g 3)]), pn false a i wf wk);
    (4, 6, P (turn (assoc a i wf)), (fun g s => turn (s 0)), pstT (assoc a i wf) wk);
    (13, 11, P (assoc b j wf), (fun g s => path (g 12) [g 11; turn (g 9); turn (g 10)]), pn false b j wf wk);
    (5, 0, pre_ (cmp a i) wz, (fun g s => path (g 4) [g 1; turn (g 0)]), prpr true a i wz);
    (12, 7, pre_ (cmp b j) wz, (fun g s => path (g 11) [g 8; turn (g 7)]), prpr true b j wz);
    (5, 12, post_ wc fk, (fun g s => path (s 3) [g 6; turn (s 4)]), inter' wc wz);
    (6, 13, P (post_ wc wf), (fun g s => path (g 5) [s 5; turn (g 12)]), popo wc wf wk);
    (3, 1, pre_ a (wval i), (fun g s => path (g 2) [g 1]), preN a [assoc i wf wk; pre_ i wz]);
    (3, 1, pre_ a (P wB), (fun g s => s 7), pr2 a (P wB) (wval i) (v 15));
    (4, 0, P (pre_ a wB), (fun g s => path (g 3) [s 8; turn (g 0)]), popre a wB wk);
    (0, 4, P (turn (pre_ a wB)), (fun g s => turn (s 9)), pstT (pre_ a wB) wk);
    (10, 8, pre_ b (wval j), (fun g s => path (g 9) [g 8]), preN b [assoc j wf wk; pre_ j wz]);
    (10, 8, pre_ b (P wC), (fun g s => s 11), pr2 b (P wC) (wval j) (v 16));
    (11, 7, P (pre_ b wC), (fun g s => path (g 10) [s 12; turn (g 7)]), popre b wC wk);
    (0, 7, P wR, (fun g s => path (s 10) [s 1; s 6; s 2; s 13]), postN [turn (pre_ a wB); turn (assoc a i wf); post_ wc wf; assoc b j wf; pre_ b wC] wk)]
  (fun g s => s 14) (fun g s => g 6).
(* 0 W, 1 P, 2 L, 3 E, 4 i : P → L, 5 k : L → E, 6 x : W → P, 7 a : W → P, 8 θ : x ≡ a, 9 y : W → L, 10 11 g, g′ : a ; i ≡ y, 12 g ▹ k ≡ g′ ▹ k, 13 u, 14 i ; k ≡ u, 15 e, 16 e ≡ x ; u *)
Definition di := mpv 1 2 4. Definition dk := mpv 2 3 5. Definition dx := mpv 0 1 6. Definition da := mpv 0 1 7.
Definition dth : eq_ (K := name) := eqn (v 0) (v 1) (v 6) (v 7) (v 8). Definition dg n : eq_ (K := name) := eqn (v 0) (v 2) (tm (cmp da di)) (v 9) (v n).
Definition dci : eq_ (K := name) := eqn (v 1) (v 3) (tm (cmp di dk)) (v 13) (v 14). Definition dbx : eq_ (K := name) := eqn (v 0) (v 3) (v 15) (tm (cmp dx (mpv 1 3 13))) (v 16).
Definition dh n := path (post_ dth di) [dg n].
Definition dbk n := path dbx [turn (pre_ dx dci); turn (assoc dx di dk); post_ (dh n) dk].
Definition WDl : list (Ty name) := [star; star; star; star; ob 1 2; ob 2 3; ob 0 1; ob 0 1; eq_ty dth; ob 0 2; eq_ty (dg 10); eq_ty (dg 11); eqv (eq_ty (post_ (dg 10) dk)) (pf (post_ (dg 10) dk)) (pf (post_ (dg 11) dk)); ob 1 3; eq_ty dci; ob 0 3; eq_ty dbx].
Definition dt : Tm name := calc [(0, true, dbx); (1, false, pre_ dx dci); (2, false, assoc dx di dk); (3, true, post_ (post_ dth di) dk); (4, true, post_ (dg 11) dk)]
  [(4, 5, post_ (dg 10) dk, (fun g s => g 4), v 12);
   (3, 5, post_ (dh 10) dk, (fun g s => path (g 3) [s 0]), postN [post_ dth di; dg 10] dk);
   (3, 5, post_ (dh 11) dk, (fun g s => path (g 3) [g 4]), postN [post_ dth di; dg 11] dk)]
  (fun g s => path (g 0) [turn (g 1); turn (g 2); s 1]) (fun g s => path (g 0) [turn (g 1); turn (g 2); s 2]).
(* g ≡ g′ from t · g ≡ t · g′ *)
Definition Dcn : list (Ty name) := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5); eqv (ob 0 1) (v 3) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (pf (path (e 2 3 4) [e 3 5 6])) (pf (path (e 2 3 4) [e 3 5 7]))].
Definition cnc : Tm name := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in let D := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5)] in
  under D (eqv (ob 0 1) (v 3) (v 5)) (v 6) (pf (path (turn (e 2 3 4)) [path (e 2 3 4) [e 3 5 6]])) (Row 0 7).
Definition cn_t : Tm name := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in let h k := path (e 2 3 4) [e 3 5 k] in
  calc [(0, true, e 2 3 4); (1, true, e 3 5 7)] [(0, 2, h 7, (fun g s => path (g 0) [g 1]), rfl2 (h 7)); (0, 2, h 6, (fun g s => s 0), v 8); (1, 2, e 3 5 6, (fun g s => path (turn (g 0)) [s 1]), cnc)] (fun g s => s 2) (fun g s => g 1).
Definition onp (i c : map_ (K := name)) : Tm name := let I_ := mpv 0 1 3 in let C_ := mpv 1 2 4 in let I1 := mp (v 0) (v 0) (unit_ star (v 0)) in let L := post_ (one_l I_) C_ in
  under [star; star; star; ob 0 1; ob 1 2] (eq_ty L) (pf L) (pf (path (assoc I1 I_ C_) [one_l (cmp I_ C_)])) [dom i; cod_ i; cod_ c; tm i; tm c].
(* the piece: 0 P, 1 L, 2 E, 3 i : P → L, 4 k : L → E, 5 f : L → L, 6 u : P → E, 7 ci : i ; k ≡ u, 8 ζ : f ; k ≡ k, 9 j : P → P, 10 ε : j ≡ 1, 11 β : u ≡ j ; u, 12 ε ▹ u, 13 φ : j ; i ≡ i ; f, 14 φ with k *)
Definition vi := mpv 0 1 3. Definition vk := mpv 1 2 4. Definition vf := mpv 1 1 5. Definition vu := mpv 0 2 6. Definition vj := mpv 0 0 9. Definition v1_ := mp (v 0) (v 0) (unit_ star (v 0)).
Definition vci : eq_ (K := name) := eqn (v 0) (v 2) (tm (cmp vi vk)) (v 6) (v 7). Definition vz : eq_ (K := name) := eqn (v 1) (v 2) (tm (cmp vf vk)) (v 4) (v 8).
Definition ve : eq_ (K := name) := eqn (v 0) (v 0) (v 9) (unit_ star (v 0)) (v 10). Definition vb : eq_ (K := name) := eqn (v 0) (v 2) (v 6) (tm (cmp vj vu)) (v 11).
Definition vR := path (turn vb) [turn (one_l vu)].
Definition vph : eq_ (K := name) := eqn (v 0) (v 1) (tm (cmp vj vi)) (tm (cmp vi vf)) (v 13).
Definition val := path (turn vci) [turn (pre_ vi vz); turn (assoc vi vf vk)].
Definition vbk := path vb [turn (pre_ vj vci); turn (assoc vj vi vk); post_ vph vk].
Definition WBl : list (Ty name) := [star; star; star; ob 0 1; ob 1 2; ob 1 1; ob 0 2; eq_ty vci; eq_ty vz; ob 0 0; eq_ty ve; eq_ty vb; eqv (eq_ty (post_ ve vu)) (pf (post_ ve vu)) (pf vR); eq_ty vph; eqv (eq_ty vbk) (pf vbk) (pf val)].
Definition vw := path (turn vph) [post_ ve vi; one_l vi].
Definition mvs (b x y z a : eq_ (K := name)) (t : Tm name) : Tm name := let e i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 5) (v 3); ob 0 1; eqv (ob 0 1) (v 7) (v 5); ob 0 1; eqv (ob 0 1) (v 7) (v 9); eqv (ob 0 1) (v 2) (v 9);
    eqv (eqv (ob 0 1) (v 2) (v 9)) (pf (path (e 2 3 4) [turn (e 5 3 6); turn (e 7 5 8); e 7 9 10])) (v 11)]
   (eqv (ob 0 1) (v 7) (v 9)) (v 10) (pf (path (e 7 5 8) [e 5 3 6; turn (e 2 3 4); e 2 9 11]))
   [from b; to b; lhs b; rhs b; pf b; lhs x; pf x; lhs y; pf y; rhs z; pf z; pf a; t].
Definition vt : Tm name := calc [(0, true, assoc vi vf vk); (1, true, pre_ vi vz); (2, true, vci); (3, true, vb); (4, false, pre_ vj vci); (5, false, assoc vj vi vk); (3, false, one_l vu); (2, false, one_l (cmp vi vk)); (8, false, assoc v1_ vi vk)]
  [(3, 0, val, (fun g s => path (turn (g 2)) [turn (g 1); turn (g 0)]), rfl2 val);
   (6, 0, post_ vph vk, (fun g s => path (g 5) [g 4; turn (g 3); s 0]), mvs vb (pre_ vj vci) (assoc vj vi vk) (post_ vph vk) val (v 14));
   (0, 6, post_ (turn vph) vk, (fun g s => turn (s 1)), pstT vph vk);
   (4, 7, post_ ve vu, (fun g s => path (turn (g 3)) [turn (g 6)]), v 12);
   (8, 7, pre_ v1_ vci, (fun g s => path (g 7) [g 2; turn (g 6)]), LoopOverCover.un1 vci);
   (6, 9, post_ (post_ ve vi) vk, (fun g s => path (g 5) [g 4; s 3; turn (s 4); turn (g 8)]), l7_ ve vi vk vu vci);
   (9, 2, post_ (one_l vi) vk, (fun g s => path (g 8) [g 7]), onp vi vk);
   (0, 2, post_ vw vk, (fun g s => path (s 2) [s 5; s 6]), postN [turn vph; post_ ve vi; one_l vi] vk)]
  (fun g s => s 7) (fun g s => path (g 0) [g 1]).
Theorem WA_ok : ok_ctx name T (ctx_of WAl) * ok_tm name T (ctx_of WAl) wts (eqt_ (post_ wR wk) (post_ wc wk)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Theorem WB_ok : ok_ctx name T (ctx_of WBl) * ok_tm name T (ctx_of WBl) vt (eqt_ (post_ vw vk) (path (assoc vi vf vk) [pre_ vi vz])). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Theorem WD_ok : ok_ctx name T (ctx_of WDl) * ok_tm name T (ctx_of WDl) dt (eqt_ (dbk 10) (dbk 11)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Theorem Dcn_ok : ok_ctx name T (ctx_of Dcn) * ok_tm name T (ctx_of Dcn) cn_t (eqv (eqv (ob 0 1) (v 3) (v 5)) (v 6) (v 7)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Print Assumptions WA_ok. Print Assumptions WB_ok. Print Assumptions WD_ok. Print Assumptions Dcn_ok.
