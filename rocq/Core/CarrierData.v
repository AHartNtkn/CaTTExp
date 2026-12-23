(* The data that a grade adds to a carrier X (spec/kernel-summary.md §§6, 9):
   the groupoid datum grpd_k and the truncation datum trunc n, as the entries
   that a signature reads after X. All objects here are last structures of
   Core/Structures.v, built inside the same family, so nothing outside it is
   used.

   The grade is displayed: a signature lists these entries after its carrier
   (Core/StructuresGrpd.v), and no label stands for them.

   grpd_k: Inv(ev_k) for the universal k-cell of C_k X:
     c : u_k ≡ v_k,   r : |c| ≡ ev_k,
   with C_k X the last structure of the k-globe signature over X. Here k = 1
   (C₁, as in Core/StructuresGrpd.v) and k = 2.

   trunc n: with m := max(n, 0), P_j X the universal parallel pair of
   (j−1)-cells, and δ_n : C_m X → P_{n+2} X the map to the pair of
   identities (n ≥ 0), the diagonal (n = −1), or the map to ⊤ (n = −2):
     s : P_{n+2} X → C_m X,   ε : δ_n ∘ s ≡ 1,     and at n = −2:   s ∘ ! ≡ 1_X.
   Here n = −2, −1, 0, 1, so P_0 = ⊤, P_1 = X × X, P_2 the parallel arrows,
   P_3 the parallel 2-cells. δ_n is the lift of P_{n+2} at a structure on
   C_m X. ∘ is applicative: δ_n ∘ s is s followed by δ_n, and s ∘ ! is !
   followed by s; `comp` writes them in diagrammatic order.

   Higher k and n need entries of dimension 4 and more in a last signature,
   which Core/Structures.v has since S133; writing them is S134. *)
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

(* Every grade that the rows recognise, at a carrier X with its first entry at level n *)
Definition grades (X : Tm K) (n : nat) : list (list (Ty K)) :=
  [grpd1 X n; grpd2 X n; trunc_m2 X n; trunc_m1 X n; trunc_0 X n; trunc_1 X n].
(* A signature E with the data at the carriers js, in order, each of the grade g *)
Definition with_data (E : Ctx K) (gs : list (nat * (Tm K -> nat -> list (Ty K)))) : Ctx K :=
  fold_left (fun G p => fold_left extend (snd p (var (fst p)) (len G)) G) gs E.
End CarrierData.
