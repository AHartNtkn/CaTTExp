(* The formers of (fill) (spec/kernel-summary.md §8), as terms of the kernel's table (Core/Kernel.v):
     ℕ         := μ(X; z : ⊤ → X; s : X → X)
     S         := μ(X; p : X → ℕ; n, s : ℕ → X; c : p ; n ≡ p ; s), X over ℕ, with n and s over suc     all spheres
     Lifts(g)  := ∀(y : W → H; j : W → ℕ; l : S ↓ W → G; h : l ; g ≡ pr ; y), for g : G → H
     Q         := μ(X; p : X → ℕ; a : ⊤ → X; m : (X, ⟦D¹⟧ ▸ X)), X over ℕ, with a over 0 and
                  m over suc after p of its first input                                               all cubes
     [Q, X]    := ∀(q : W → ℕ; e : Q ↓ W → X),   Cube(X) := Core([Q, X]),   and Cube(f).
   Nothing here is a new rule or a stand-in: every head is a row of the table. "Over ℕ" is the base of a
   first signature (Core/Structures.v, `based`), whose carrier comes with its map to ℕ. S ↓ W is the comma
   source of a last entry (`ext_head`); on the sheet it is written as the pullback S ×_ℕ W, which is the
   same since ℕ is a groupoid (that fact is not used or proved here). Im(a), the last former of (fill),
   is in Core/Fill.v. The section of the gap map is in Core/FillGap.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs Core.MultimapStructures Core.Kernel Core.MultimapStructuresExamples Core.CoreCan Core.FibData Core.Equations.
Import ListNotations.
Local Abbreviation K := mhead.
Local Notation v := (@var K).
Definition G0 := empty (K := K).
(* ℕ *)
Definition Enat := ctx_of (K := K) [star; star; ob 0 1; ob 1 1].
Definition NN := hd s_form 1 1 Enat (subs [Top]).
Definition zero := hd s_gen 1 2 Enat (subs [Top]).
Definition suc := hd s_gen 1 3 Enat (subs [Top]).
Example nat_ok : (checks G0 NN star, checks G0 zero (hom Top NN), checks G0 suc (hom NN NN)) = (true,true,true).
Proof. vm_compute. reflexivity. Qed.
(* S over (N, suc): c is over ℕ since both its ends are suc there, c ▹ p ≡ base_c *)
Definition Esph0 := ctx_of (K := K) [star; ob 0 0; star; ob 2 0; ob 0 2; eqv (ob 0 0) (comp (v 0) (v 2) (v 4) (v 0) (v 3)) (v 1); ob 0 2;
  eqv (ob 0 0) (comp (v 0) (v 2) (v 6) (v 0) (v 3)) (v 1); eqv (ob 2 2) (comp (v 2) (v 0) (v 3) (v 2) (v 4)) (comp (v 2) (v 0) (v 3) (v 2) (v 6))].
Definition base_c : eq_ (K := K) := let p := mp (v 2) (v 0) (v 3) in let n := mp (v 0) (v 2) (v 4) in let s := mp (v 0) (v 2) (v 6) in
  let e x o := pre_ m_rule p (eqn (v 0) (v 0) (tm (cmp x p)) (v 1) (v o)) in
  path m_rule (assoc m_rule p n p) [e n 5; turn m_rule (e s 7); turn m_rule (assoc m_rule p s p)].
Definition over_c : Tm K := whisk_at m_rule false [false] [v 2; v 2; v 0; v 3] [(comp (v 2) (v 0) (v 3) (v 2) (v 4), comp (v 2) (v 0) (v 3) (v 2) (v 6))] (v 8).
Definition Esph := extend Esph0 (eqv (eq_ty base_c) over_c (pf base_c)).
Definition Sph N su := hd s_form 2 2 Esph (subs [N; su]).
Definition pS N su := hd s_gen 2 3 Esph (subs [N; su]).
Example sph_ok : (checks G0 (Sph NN suc) star, checks G0 (pS NN suc) (hom (Sph NN suc) NN)) = (true, true).
Proof. vm_compute. reflexivity. Qed.

(* S ↓ W *)
Definition Cx E S p W x := ext_head m_st true E S p W x.
Definition cxg E S p W x i := at_head m_st s_gen false 5 i (sig_ix (ext_sig (K := K) true)) (subs [E; S; p; W; x]).
Definition ccd E S p W x := cxg E S p W x 7.
(* Lifts(g) over S N p G H g *)
Definition Vj w j := Cx (v 0) (v 1) (v 2) (v w) (v j).
Definition cj w j := ccd (v 0) (v 1) (v 2) (v w) (v j).
Definition Elift := ctx_of (K := K) [star; star; ob 0 1; star; star; ob 3 4; star; ob 6 4; ob 6 1; hom (Vj 6 8) (v 3);
  eqv (hom (Vj 6 8) (v 4)) (comp (Vj 6 8) (v 3) (v 9) (v 4) (v 5)) (comp (Vj 6 8) (v 6) (cj 6 8) (v 4) (v 7))].
Definition Lifts S N p G H g := hl s_form 6 6 Elift (subs [S; N; p; G; H; g]).
Example lifts_ok : checks (Brep.take 6 Elift) (hl s_form 6 6 Elift (ids 6)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example lifts_lift : checks Elift (hl s_lift 6 6 Elift (ids 11)) (hom (v 6) (hl s_form 6 6 Elift (ids 6))) = true.
Proof. vm_compute. reflexivity. Qed.
(* Q *)
Definition m1at x := subst_tm (sh_ 1 1 0) (subs [x; x; one x; one x; unit_ (hom x x) (one x)]).
Definition fst_at x p := comp (tl_ [x; D1]) x (m1at x) (v 1) p.
Definition Eq := ctx_of (K := K) [star; star; ob 0 1; ob 1 1; star; ob 4 1; ob 0 4; eqv (ob 0 1) (comp (v 0) (v 4) (v 6) (v 1) (v 5)) (v 2);
  arr star (tl_ [v 4; D1]) (v 4); eqv (arr star (tl_ [v 4; D1]) (v 1)) (comp (tl_ [v 4; D1]) (v 4) (v 8) (v 1) (v 5)) (comp (tl_ [v 4; D1]) (v 1) (fst_at (v 4) (v 5)) (v 1) (v 3))].
Definition QQ := hd s_form 4 4 Eq (subs [Top; NN; zero; suc]).
Definition pQ := hd s_gen 4 5 Eq (subs [Top; NN; zero; suc]).
Example q_ok : (checks G0 QQ star, checks G0 pQ (hom QQ NN)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* [Q, X] over Q N p X *)
Definition Ecub := ctx_of (K := K) [star; star; ob 0 1; star; star; ob 4 1; hom (Cx (v 0) (v 1) (v 2) (v 4) (v 5)) (v 3)].
Definition cub i X := hl (if Nat.eqb i 4 then s_form else s_gen) 4 i Ecub (subs [QQ; NN; pQ; X]).
Definition QX X := cub 4 X.
Definition Qf X Y f := hl s_lift 4 4 Ecub (subs [QQ; NN; pQ; Y; QX X; cub 5 X; comp (Cx QQ NN pQ (QX X) (cub 5 X)) X (cub 6 X) Y f]).
Example Q_ok : (checks GX (QX (v 0)) star, checks (ctx_of [star; star; ob 0 1]) (Qf (v 0) (v 1) (v 2)) (hom (QX (v 0)) (QX (v 1)))) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Definition core i Y := hl (if Nat.eqb i 1 then s_form else s_gen) 1 i Ecore2 (subs [Y]).
Definition Core Y := core 1 Y.
Definition Coref A B h := hl s_lift 1 1 Ecore2 (subs [B; Core A; comp (Core A) A (core 2 A) B h; core 3 A; core 4 A; core 5 A; core 6 A]).
Example Coref_ok : checks (ctx_of [star; star; ob 0 1]) (Coref (v 0) (v 1) (v 2)) (hom (Core (v 0)) (Core (v 1))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition Cube X := Core (QX X).
Definition Cubef X Y f := Coref (QX X) (QX Y) (Qf X Y f).
Example Cubef_ok : checks (ctx_of [star; star; ob 0 1]) (Cubef (v 0) (v 1) (v 2)) (hom (Cube (v 0)) (Cube (v 1))) = true.
Proof. vm_compute. reflexivity. Qed.
