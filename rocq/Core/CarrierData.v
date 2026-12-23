(* The data that a grade adds to a carrier X (spec/kernel-summary.md §§6, 9):
   the groupoid datum grpd_k and the truncation datum trunc n, as the entries
   that a signature reads after X. All objects here are last structures of
   Core/Structures.v, built inside the same family, so nothing outside it is
   used.

   The grade is displayed: a signature lists these entries after its carrier
   (Core/StructuresGrpd.v), and no label stands for them.

   grpd_k: Inv(ev_k) for the universal k-cell of C_k X:
     c : u_k ≡ v_k,   r : |c| ≡ ev_k,
   with C_k X the last structure of the k-globe signature over X, for every
   k ≥ 1 (`grpd_k`, below; `grpd1`, `grpd2` are the cases k = 1, 2).

   trunc n: with m := max(n, 0), P_j X the universal parallel pair of
   (j−1)-cells, and δ_n : C_m X → P_{n+2} X the map to the pair of
   identities (n ≥ 0), the diagonal (n = −1), or the map to ⊤ (n = −2):
     s : P_{n+2} X → C_m X,   ε : δ_n ∘ s ≡ 1,     and at n = −2:   s ∘ ! ≡ 1_X.
   For every n ≥ −2 (`trunc_n` for n ≥ 0, below): P_0 = ⊤, P_1 = X × X,
   P_2 the parallel arrows, P_3 the parallel 2-cells, and so on. δ_n is the lift of P_{n+2} at a structure on
   C_m X. ∘ is applicative: δ_n ∘ s is s followed by δ_n, and s ∘ ! is !
   followed by s; `comp` writes them in diagrammatic order.

   Higher k and n need entries of dimension 4 and more in a last signature,
   which Core/Structures.v has since S133 (S134). `datum` gives the data at a
   grade, and `grade_of` reads the grade back (`datum_grade` in
   Core/CarrierDataRows.v). Core/CarrierDataRows.v also proves that the
   k-globe and parallel-pair signatures have rows at every k. That the data
   are typed at every grade is checked only in examples
   (CarrierDataExamples.v, up to k = 3 and n = 2). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures.
Import ListNotations.

Section CarrierData.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Definition cxs (As : list (Ty K)) : Ctx K := fold_left extend As empty.
Definition sbs (ts : list (Tm K)) : Sub K := fold_left sub_extend ts sub_empty.
Definition lh k q i (E : Ctx K) (s : Sub K) : Tm K := at_head st k false q i (d_ctx E [] d_nil) s.
Definition ar2 (x y : nat) : Ty K := arr star (var x) (var y).

(* C₁X: the path-object signature (A; W; a, b : W → A; u : a → b) *)
Definition Ep : Ctx K := cxs [star; star; ar2 1 0; ar2 1 0; arr (ar2 1 0) (var 2) (var 3)].
Definition cot (A : Tm K) := lh s_form 1 1 Ep (sbs [A]).
Definition end_a (A : Tm K) := lh s_gen 1 2 Ep (sbs [A]).
Definition end_b (A : Tm K) := lh s_gen 1 3 Ep (sbs [A]).
Definition ucell (A : Tm K) := lh s_gen 1 4 Ep (sbs [A]).
(* grpd_1, with c at level n *)
Definition datum_c (X : Tm K) : Ty K := eqv (arr star (cot X) X) (end_a X) (end_b X).
Definition datum_r (X : Tm K) (n : nat) : Ty K :=
  eqv (arr (arr star (cot X) X) (end_a X) (end_b X)) (arrow_of cell (arr star (cot X) X) (end_a X) (end_b X) (var n)) (ucell X).
Definition grpd1 (X : Tm K) (n : nat) : list (Ty K) := [datum_c X; datum_r X n].

(* C₂X: (A; W; s, t : W → A; u, v : s → t; α : u → v) *)
Definition E2 : Ctx K := cxs [star; star; ar2 1 0; ar2 1 0; arr (ar2 1 0) (var 2) (var 3); arr (ar2 1 0) (var 2) (var 3);
                             arr (arr (ar2 1 0) (var 2) (var 3)) (var 4) (var 5)].
Definition c2 X := lh s_form 1 1 E2 (sbs [X]).
Definition c2_gen i X := lh s_gen 1 i E2 (sbs [X]).
Definition c2_hom X : Ty K := arr (arr star (c2 X) X) (c2_gen 2 X) (c2_gen 3 X).
Definition grpd2_c (X : Tm K) : Ty K := eqv (c2_hom X) (c2_gen 4 X) (c2_gen 5 X).
Definition grpd2_r (X : Tm K) (n : nat) : Ty K :=
  eqv (arr (c2_hom X) (c2_gen 4 X) (c2_gen 5 X)) (arrow_of cell (c2_hom X) (c2_gen 4 X) (c2_gen 5 X) (var n)) (c2_gen 6 X).

(* The parallel pairs P₀ = ⊤, P₁, P₂, P₃ *)
Definition Etop : Ctx K := cxs [star].
Definition top : Tm K := lh s_form 0 0 Etop sub_empty.
Definition bang (X : Tm K) : Tm K := lh s_lift 0 0 Etop (sbs [X]).
Definition E_P1 : Ctx K := cxs [star; star; ar2 1 0; ar2 1 0].
Definition E_P2 : Ctx K := cxs [star; star; ar2 1 0; ar2 1 0; arr (ar2 1 0) (var 2) (var 3); arr (ar2 1 0) (var 2) (var 3)].
Definition E_P3 : Ctx K := cxs [star; star; ar2 1 0; ar2 1 0; arr (ar2 1 0) (var 2) (var 3); arr (ar2 1 0) (var 2) (var 3);
                               arr (arr (ar2 1 0) (var 2) (var 3)) (var 4) (var 5); arr (arr (ar2 1 0) (var 2) (var 3)) (var 4) (var 5)].
Definition P1 X := lh s_form 1 1 E_P1 (sbs [X]).
Definition P2 X := lh s_form 1 1 E_P2 (sbs [X]).
Definition P3 X := lh s_form 1 1 E_P3 (sbs [X]).
(* δ₋₁ : X → X × X,  δ₀ : X → P₂X,  δ₁ : C₁X → P₃X *)
Definition delta_m1 X := lh s_lift 1 1 E_P1 (sbs [X; X; one X; one X]).
Definition delta_0 X := lh s_lift 1 1 E_P2 (sbs [X; X; one X; one X; unit_ (arr star X X) (one X); unit_ (arr star X X) (one X)]).
Definition c1_hom X : Ty K := arr (arr star (cot X) X) (end_a X) (end_b X).
Definition delta_1 X := lh s_lift 1 1 E_P3
  (sbs [X; cot X; end_a X; end_b X; ucell X; ucell X; unit_ (c1_hom X) (ucell X); unit_ (c1_hom X) (ucell X)]).

(* The datum, with s at level n *)
Definition trunc_m2 (X : Tm K) (n : nat) : list (Ty K) :=
  [arr star top X; eqv (arr star X X) (comp X top (bang X) X (var n)) (one X)].
Definition trunc_m1 (X : Tm K) (n : nat) : list (Ty K) :=
  [arr star (P1 X) X; eqv (arr star (P1 X) (P1 X)) (comp (P1 X) X (var n) (P1 X) (delta_m1 X)) (one (P1 X))].
Definition trunc_0 (X : Tm K) (n : nat) : list (Ty K) :=
  [arr star (P2 X) X; eqv (arr star (P2 X) (P2 X)) (comp (P2 X) X (var n) (P2 X) (delta_0 X)) (one (P2 X))].
Definition trunc_1 (X : Tm K) (n : nat) : list (Ty K) :=
  [arr star (P3 X) (cot X); eqv (arr star (P3 X) (P3 X)) (comp (P3 X) (cot X) (var n) (P3 X) (delta_1 X)) (one (P3 X))].
Definition grpd2 (X : Tm K) (n : nat) : list (Ty K) := [grpd2_c X; grpd2_r X n].

(* Every k and n. The k-globe signature (A; W; s₀, t₀ : W → A; …; s_{k−1}, t_{k−1};
   u : s_{k−1} → t_{k−1}), its parallel pairs without u, and C_k X, P_j X over X.
   The ones above are these at k = 1, 2 and j = 1, 2, 3 (CarrierDataExamples.v). *)
Fixpoint ghom (i : nat) : Ty K := match i with 0 => ar2 1 0 | S i => arr (ghom i) (var (2 + 2 * i)) (var (3 + 2 * i)) end.
Definition gpre (j : nat) : list (Ty K) := [star; star] ++ flat_map (fun i => [ghom i; ghom i]) (seq 0 j).
Definition Eglobe (k : nat) : Ctx K := cxs (gpre k ++ [ghom k]).
Definition Epar (j : nat) : Ctx K := cxs (gpre j).
Definition Ck k (X : Tm K) := lh s_form 1 1 (Eglobe k) (sbs [X]).
Definition gk k i (X : Tm K) := lh s_gen 1 i (Eglobe k) (sbs [X]).
Definition Pj j (X : Tm K) := lh s_form 1 1 (Epar j) (sbs [X]).
(* The universal structure on C_k X, and the type of its level-j cells *)
Definition gsub k (X : Tm K) : Sub K := sbs ([X; Ck k X] ++ map (fun i => gk k i X) (seq 2 (1 + 2 * k))).
Definition hom_at k j (X : Tm K) : Ty K := subst_ty (ghom j) (gsub k X).
(* grpd_{j+1}: Inv(ev) for the universal (j+1)-cell, with c at level n *)
Definition grpd_k (j : nat) (X : Tm K) (n : nat) : list (Ty K) :=
  let k := S j in let H := hom_at k j X in let u := gk k (2 + 2 * j) X in let v := gk k (3 + 2 * j) X in
  [eqv H u v; eqv (arr H u v) (arrow_of cell H u v (var n)) (gk k (4 + 2 * j) X)].
(* trunc n for n ≥ 0: δ_n : C_n X → P_{n+2} X sends the boundary of the universal
   n-cell ev (1_X at n = 0) to itself, and adds the pair (ev, ev) and its identities *)
Definition dparts (n : nat) (X : Tm K) : Tm K * list (Tm K) * Tm K * Ty K :=
  match n with
  | 0 => (X, [], one X, arr star X X)
  | _ => (Ck n X, map (fun i => gk n i X) (seq 2 (2 * n)), gk n (2 + 2 * n) X, hom_at n n X) end.
Definition delta_n (n : nat) (X : Tm K) : Tm K :=
  let '(W, bnd, ev, H) := dparts n X in
  lh s_lift 1 1 (Epar (n + 2)) (sbs ([X; W] ++ bnd ++ [ev; ev; unit_ H ev; unit_ H ev])).
Definition trunc_n (n : nat) (X : Tm K) (l : nat) : list (Ty K) :=
  let '(W, _, _, _) := dparts n X in let P := Pj (n + 2) X in
  [arr star P W; eqv (arr star P P) (comp P W (var l) P (delta_n n X)) (one P)].
(* The grades: grpd_{j+1}, and trunc (t − 2) *)
Inductive grade := g_grpd (j : nat) | g_trunc (t : nat).
Definition datum (g : grade) (X : Tm K) (l : nat) : list (Ty K) := match g with
  | g_grpd j => grpd_k j X l
  | g_trunc 0 => trunc_m2 X l | g_trunc 1 => trunc_m1 X l | g_trunc (S (S n)) => trunc_n n X l end.
(* The grade of a datum, read from its first entry: the dimension of its cells for
   grpd, the size of the parallel pair for trunc. [datum_grade] (Core/CarrierDataRows.v): it is read back. *)
Definition grade_of (A : Ty K) : option grade := match A with
  | eqv H _ _ => Some (g_grpd (pred (dim H)))
  | arr star (former _ (d_ctx G _ _) _) _ => Some (g_trunc (if Nat.eqb (len G) 1 then 0 else Nat.div2 (len G - 2)))
  | _ => None end.
(* A signature E with the data at the carriers js, in order, each of the grade g *)
Definition with_data (E : Ctx K) (gs : list (nat * (Tm K -> nat -> list (Ty K)))) : Ctx K :=
  fold_left (fun G p => fold_left extend (snd p (var (fst p)) (len G)) G) gs E.
End CarrierData.
