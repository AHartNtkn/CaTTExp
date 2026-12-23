From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax Kernel.Names.
Import ListNotations.

(* The three-head paste of notes/hr-without-a-rule.md §2, checked.

   Π = (x, y, f : x → y), and the head h = ρ_f : 1_x ; f ⇒ f (composition is
   written in diagrammatic order, so 1_x ; f is the note's f · 1_x). Its
   cylinder is

     0 x₀  1 x₁  2 y₀  3 y₁  4 eₓ : x₀ → x₁  5 e_y : y₀ → y₁
     6 f₀ : x₀ → y₀  7 f₁ : x₁ → y₁  8 s_f : eₓ ; f₁ ⇒ f₀ ; e_y

   which is not a pasting context: s_f is a cell between composites. The (HR)
   boundary of h is the 3-cell type, in the hom x₀ → y₁,

     (eₓ ◃ ρ₁) ; s_f  ⇛  S_{1;f} ; (ρ₀ ▹ e_y)

   with S_{1;f} the square of the composite map 1 ; f, the paste of an
   associator, the unit comparison eₓ ; 1 ⇒ 1 ; eₓ whiskered by f₁, an
   associator, 1 ◃ s_f and an associator (the note's `nest`, unit comparison,
   `nest`⁻¹, s_f · 1, `nest`).

   The note fills it by three heads over base contexts, substituted at the
   square, and composed with CaTT's coh in the hom:
   - N, naturality of the unitor in a 2-cell p : a ⇒ b, over the pasting
     context (x₀, y₁, a, b, p), at a := eₓ ; f₁, b := f₀ ; e_y, p := s_f;
   - B₁ over the chain (x₀, x₁, y₁, eₓ, f₁);
   - B₂ over the chain (x₀, y₀, y₁, f₀, e_y).
   No head is taken over the cylinder.

   Here every map has one input, so the three heads are plain CaTT
   coherences over pasting contexts (the inv mark of N's p is not needed at
   one input), and so are the reassociations and whiskerings that compose
   them. N and B₂ are taken in the direction the paste uses them (N as
   ρ_a ; p ⇛ (1 ◃ p) ; ρ_b, the reverse of the note's statement; B₂ as
   ρ ⇛ asc' ; (ρ₀ ▹ e_y), where the note composes B₂⁻¹); each is a coherence
   in either direction. `hr_filled` checks that the composite is well typed in the cylinder
   with exactly the (HR) type. `hr_not_one_head` checks that the (HR) type is
   not itself one coherence over the cylinder (the cylinder is not a pasting
   context), so the paste is what fills it. *)

Local Abbreviation K := kernel_name.
Local Abbreviation Tm := (Tm K).
Local Abbreviation Ty := (Ty K).
Local Abbreviation Ctx := (Ctx K).

Definition sl (ts : list Tm) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Definition ctx (tys : list Ty) : Ctx := fold_left (@extend K) tys empty.
Definition v (i : nat) : Tm := var i.
Definition hom (P Q : Tm) : Ty := arr star P Q.
Definition c2 (P Q a b : Tm) : Ty := arr (hom P Q) a b.
Definition c3 (P Q a b φ ψ : Tm) : Ty := arr (c2 P Q a b) φ ψ.

(* Dimension 1 *)
Definition idm (x : Tm) : Tm := coh (ctx [star]) (hom (v 0) (v 0)) (sl [x]).
Definition chain2 : Ctx := ctx [star; star; hom (v 0) (v 1); star; hom (v 1) (v 3)].
Definition comp (x y z f g : Tm) : Tm := coh chain2 (hom (v 0) (v 3)) (sl [x; y; f; z; g]).
Definition chain3 : Ctx := ctx [star; star; hom (v 0) (v 1); star; hom (v 1) (v 3); star; hom (v 3) (v 5)].

(* Dimension 2 *)
Definition arrow : Ctx := ctx [star; star; hom (v 0) (v 1)].
(* ρ : 1_x ; f ⇒ f *)
Definition rho (x y f : Tm) : Tm :=
  coh arrow (c2 (v 0) (v 1) (comp (v 0) (v 0) (v 1) (idm (v 0)) (v 2)) (v 2)) (sl [x; y; f]).
(* the unit comparison e ; 1 ⇒ 1 ; e *)
Definition ucmp (x x' e : Tm) : Tm :=
  coh arrow (c2 (v 0) (v 1) (comp (v 0) (v 1) (v 1) (v 2) (idm (v 1))) (comp (v 0) (v 0) (v 1) (idm (v 0)) (v 2)))
    (sl [x; x'; e]).
(* associator (f ; g) ; h ⇒ f ; (g ; h), and its reverse *)
Definition lassoc : Tm := comp (v 0) (v 3) (v 5) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 6).
Definition rassoc : Tm := comp (v 0) (v 1) (v 5) (v 2) (comp (v 1) (v 3) (v 5) (v 4) (v 6)).
Definition asc (x y z w f g h : Tm) : Tm := coh chain3 (c2 (v 0) (v 5) lassoc rassoc) (sl [x; y; f; z; g; w; h]).
Definition asc' (x y z w f g h : Tm) : Tm := coh chain3 (c2 (v 0) (v 5) rassoc lassoc) (sl [x; y; f; z; g; w; h]).
(* vertical composite α ; β *)
Definition vchain2 : Ctx := ctx [star; star; hom (v 0) (v 1); hom (v 0) (v 1); c2 (v 0) (v 1) (v 2) (v 3);
                                  hom (v 0) (v 1); c2 (v 0) (v 1) (v 3) (v 5)].
Definition vc2 (P Q a b c α β : Tm) : Tm := coh vchain2 (c2 (v 0) (v 1) (v 2) (v 5)) (sl [P; Q; a; b; α; c; β]).
(* whiskerings: α ▹ k : p ; k ⇒ q ; k and k ◃ α : k ; p ⇒ k ; q *)
Definition rwctx : Ctx := ctx [star; star; hom (v 0) (v 1); hom (v 0) (v 1); c2 (v 0) (v 1) (v 2) (v 3);
                                 star; hom (v 1) (v 5)].
Definition wh (P Q R p q α k : Tm) : Tm :=
  coh rwctx (c2 (v 0) (v 5) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (comp (v 0) (v 1) (v 5) (v 3) (v 6)))
    (sl [P; Q; p; q; α; R; k]).
Definition lwctx : Ctx := ctx [star; star; hom (v 0) (v 1); star; hom (v 1) (v 3); hom (v 1) (v 3);
                                 c2 (v 1) (v 3) (v 4) (v 5)].
Definition wl (P Q R k p q α : Tm) : Tm :=
  coh lwctx (c2 (v 0) (v 3) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (comp (v 0) (v 1) (v 3) (v 2) (v 5)))
    (sl [P; Q; k; R; p; q; α]).

(* Dimension 3, in a hom P → Q *)
(* Θ : φ ⇛ ψ (a ⇒ b), then χ with Ξ : ψ ⇛ χ *)
Definition v3ctx : Ctx := ctx [star; star; hom (v 0) (v 1); hom (v 0) (v 1); c2 (v 0) (v 1) (v 2) (v 3);
                                c2 (v 0) (v 1) (v 2) (v 3); c3 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
                                c2 (v 0) (v 1) (v 2) (v 3); c3 (v 0) (v 1) (v 2) (v 3) (v 5) (v 7)].
Definition vc3 (P Q a b φ ψ χ Θ Ξ : Tm) : Tm :=
  coh v3ctx (c3 (v 0) (v 1) (v 2) (v 3) (v 4) (v 7)) (sl [P; Q; a; b; φ; ψ; Θ; χ; Ξ]).
(* Θ ▹ β : φ ; β ⇛ ψ ; β, with β : b ⇒ c *)
Definition r3ctx : Ctx := ctx [star; star; hom (v 0) (v 1); hom (v 0) (v 1); c2 (v 0) (v 1) (v 2) (v 3);
                                c2 (v 0) (v 1) (v 2) (v 3); c3 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
                                hom (v 0) (v 1); c2 (v 0) (v 1) (v 3) (v 7)].
Definition rw3 (P Q a b c φ ψ Θ β : Tm) : Tm :=
  coh r3ctx (c3 (v 0) (v 1) (v 2) (v 7) (vc2 (v 0) (v 1) (v 2) (v 3) (v 7) (v 4) (v 8))
                                         (vc2 (v 0) (v 1) (v 2) (v 3) (v 7) (v 5) (v 8)))
    (sl [P; Q; a; b; φ; ψ; Θ; c; β]).
(* β ◃ Θ : β ; φ ⇛ β ; ψ, with β : c ⇒ a and Θ : φ ⇛ ψ (a ⇒ b) *)
Definition l3ctx : Ctx := ctx [star; star; hom (v 0) (v 1); hom (v 0) (v 1); c2 (v 0) (v 1) (v 2) (v 3);
                                hom (v 0) (v 1); c2 (v 0) (v 1) (v 3) (v 5); c2 (v 0) (v 1) (v 3) (v 5);
                                c3 (v 0) (v 1) (v 3) (v 5) (v 6) (v 7)].
Definition lw3 (P Q c a b β φ ψ Θ : Tm) : Tm :=
  coh l3ctx (c3 (v 0) (v 1) (v 2) (v 5) (vc2 (v 0) (v 1) (v 2) (v 3) (v 5) (v 4) (v 6))
                                         (vc2 (v 0) (v 1) (v 2) (v 3) (v 5) (v 4) (v 7)))
    (sl [P; Q; c; a; β; b; φ; ψ; Θ]).

(* A chain of n 2-cells in a hom: 0 P, 1 Q, 2 c₀, then c_i at 2i + 1 and
   γ_i : c_{i-1} ⇒ c_i at 2i + 2. *)
Definition cix (i : nat) : nat := match i with 0 => 2 | S j => 2 * j + 3 end.
Definition gix (i : nat) : nat := 2 * i + 2.
Fixpoint cells (n : nat) : list Ty :=
  match n with
  | 0 => [star; star; hom (v 0) (v 1)]
  | S m => cells m ++ [hom (v 0) (v 1); c2 (v 0) (v 1) (v (cix m)) (v (cix (S m)))]
  end.
(* vertical composite of γ_i … γ_j as a right comb, in the chain context *)
Fixpoint rcomb (i n : nat) : Tm :=
  match n with
  | 0 => v (gix i)
  | S m => vc2 (v 0) (v 1) (v (cix (i - 1))) (v (cix i)) (v (cix (i + S m))) (v (gix i)) (rcomb (S i) m)
  end.

(* (α ; β) ; γ ⇛ α ; (β ; γ) for three 2-cells *)
Definition re3 (P Q c0 c1 c2' c3' α β γ : Tm) : Tm :=
  coh (ctx (cells 3))
    (c3 (v 0) (v 1) (v 2) (v 7)
       (vc2 (v 0) (v 1) (v 2) (v 5) (v 7) (vc2 (v 0) (v 1) (v 2) (v 3) (v 5) (v 4) (v 6)) (v 8))
       (rcomb 1 2))
    (sl [P; Q; c0; c1; α; c2'; β; c3'; γ]).

(* (γ₁ ; (γ₂ ; γ₃)) ; (γ₄ ; (γ₅ ; γ₆)) ⇛ (γ₁ ; (γ₂ ; (γ₃ ; (γ₄ ; γ₅)))) ; γ₆ *)
Definition re6_src : Tm :=
  vc2 (v 0) (v 1) (v 2) (v 7) (v 13) (rcomb 1 2)
      (vc2 (v 0) (v 1) (v 7) (v 9) (v 13) (v 10)
           (vc2 (v 0) (v 1) (v 9) (v 11) (v 13) (v 12) (v 14))).
Definition re6_tgt : Tm := vc2 (v 0) (v 1) (v 2) (v 11) (v 13) (rcomb 1 4) (v 14).
Definition re6 (ts : list Tm) : Tm := coh (ctx (cells 6)) (c3 (v 0) (v 1) (v 2) (v 13) re6_src re6_tgt) (sl ts).

(* The three heads *)
(* N : ρ_a ; p ⇛ (1 ◃ p) ; ρ_b over (x₀, y₁, a, b, p) *)
Definition nctx : Ctx := ctx [star; star; hom (v 0) (v 1); hom (v 0) (v 1); c2 (v 0) (v 1) (v 2) (v 3)].
Definition one_a (x y a : Tm) : Tm := comp x x y (idm x) a.
Definition N_ty : Ty :=
  c3 (v 0) (v 1) (one_a (v 0) (v 1) (v 2)) (v 3)
     (vc2 (v 0) (v 1) (one_a (v 0) (v 1) (v 2)) (v 2) (v 3) (rho (v 0) (v 1) (v 2)) (v 4))
     (vc2 (v 0) (v 1) (one_a (v 0) (v 1) (v 2)) (one_a (v 0) (v 1) (v 3)) (v 3)
          (wl (v 0) (v 0) (v 1) (idm (v 0)) (v 2) (v 3) (v 4)) (rho (v 0) (v 1) (v 3))).
Definition N (x y a b p : Tm) : Tm := coh nctx N_ty (sl [x; y; a; b; p]).

(* B₁ : eₓ ◃ ρ_{f₁} ⇛ asc' ; ((ucmp ▹ f₁) ; (asc ; ρ_{eₓ;f₁})) over the chain
   (x₀, x₁, eₓ, y₁, f₁) *)
Module B1.
  Definition x0 := v 0. Definition x1 := v 1. Definition e := v 2. Definition y1 := v 3. Definition f := v 4.
  Definition one0 := idm x0. Definition one1 := idm x1.
  Definition src := comp x0 x1 y1 e (comp x1 x1 y1 one1 f).          (* e ; (1 ; f) *)
  Definition m1 := comp x0 x1 y1 (comp x0 x1 x1 e one1) f.           (* (e ; 1) ; f *)
  Definition m2 := comp x0 x1 y1 (comp x0 x0 x1 one0 e) f.           (* (1 ; e) ; f *)
  Definition m3 := comp x0 x0 y1 one0 (comp x0 x1 y1 e f).           (* 1 ; (e ; f) *)
  Definition tgt := comp x0 x1 y1 e f.
  Definition a1 := asc' x0 x1 x1 y1 e one1 f.
  Definition u1 := wh x0 x1 y1 (comp x0 x1 x1 e one1) (comp x0 x0 x1 one0 e) (ucmp x0 x1 e) f.
  Definition a2 := asc x0 x0 x1 y1 one0 e f.
  Definition r := rho x0 y1 (comp x0 x1 y1 e f).
  Definition lhs := wl x0 x1 y1 e (comp x1 x1 y1 one1 f) f (rho x1 y1 f).
  Definition rhs := vc2 x0 y1 src m1 tgt a1 (vc2 x0 y1 m1 m2 tgt u1 (vc2 x0 y1 m2 m3 tgt a2 r)).
  Definition ty : Ty := c3 x0 y1 src tgt lhs rhs.
End B1.
Definition B1 (x0 x1 e y1 f : Tm) : Tm := coh chain2 B1.ty (sl [x0; x1; e; y1; f]).

(* B₂ : ρ_{f₀;e_y} ⇛ asc' ; (ρ₀ ▹ e_y) over the chain (x₀, y₀, f₀, y₁, e_y) *)
Module B2.
  Definition x0 := v 0. Definition y0 := v 1. Definition f := v 2. Definition y1 := v 3. Definition e := v 4.
  Definition one0 := idm x0.
  Definition src := comp x0 x0 y1 one0 (comp x0 y0 y1 f e).          (* 1 ; (f ; e) *)
  Definition m := comp x0 y0 y1 (comp x0 x0 y0 one0 f) e.            (* (1 ; f) ; e *)
  Definition tgt := comp x0 y0 y1 f e.
  Definition lhs := rho x0 y1 (comp x0 y0 y1 f e).
  Definition rhs := vc2 x0 y1 src m tgt (asc' x0 x0 y0 y1 one0 f e)
                        (wh x0 y0 y1 (comp x0 x0 y0 one0 f) f (rho x0 y0 f) e).
  Definition ty : Ty := c3 x0 y1 src tgt lhs rhs.
End B2.
Definition B2 (x0 y0 f y1 e : Tm) : Tm := coh chain2 B2.ty (sl [x0; y0; f; y1; e]).

(* The cylinder *)
Module C.
  Definition x0 := v 0. Definition x1 := v 1. Definition y0 := v 2. Definition y1 := v 3.
  Definition ex := v 4. Definition ey := v 5. Definition f0 := v 6. Definition f1 := v 7. Definition s := v 8.
  Definition a := comp x0 x1 y1 ex f1.                    (* eₓ ; f₁ *)
  Definition b := comp x0 y0 y1 f0 ey.                    (* f₀ ; e_y *)
  Definition cyl : Ctx := ctx [star; star; star; star; hom x0 x1; hom y0 y1; hom x0 y0; hom x1 y1; c2 x0 y1 a b].
  Definition one0 := idm x0. Definition one1 := idm x1.

  (* 1-cells of the hom x₀ → y₁ *)
  Definition A0 := comp x0 x1 y1 ex (comp x1 x1 y1 one1 f1).          (* eₓ ; (1 ; f₁) *)
  Definition A1 := comp x0 x1 y1 (comp x0 x1 x1 ex one1) f1.          (* (eₓ ; 1) ; f₁ *)
  Definition A2 := comp x0 x1 y1 (comp x0 x0 x1 one0 ex) f1.          (* (1 ; eₓ) ; f₁ *)
  Definition A3 := comp x0 x0 y1 one0 a.                              (* 1 ; (eₓ ; f₁) *)
  Definition A4 := comp x0 x0 y1 one0 b.                              (* 1 ; (f₀ ; e_y) *)
  Definition A5 := comp x0 y0 y1 (comp x0 x0 y0 one0 f0) ey.          (* (1 ; f₀) ; e_y *)

  (* 2-cells *)
  Definition g1 := asc' x0 x1 x1 y1 ex one1 f1.                                       (* A0 ⇒ A1 *)
  Definition g2 := wh x0 x1 y1 (comp x0 x1 x1 ex one1) (comp x0 x0 x1 one0 ex) (ucmp x0 x1 ex) f1. (* A1 ⇒ A2 *)
  Definition g3 := asc x0 x0 x1 y1 one0 ex f1.                                        (* A2 ⇒ A3 *)
  Definition g4 := wl x0 x0 y1 one0 a b s.                                            (* A3 ⇒ A4 *)
  Definition g5 := asc' x0 x0 y0 y1 one0 f0 ey.                                       (* A4 ⇒ A5 *)
  Definition g6 := wh x0 y0 y1 (comp x0 x0 y0 one0 f0) f0 (rho x0 y0 f0) ey.          (* A5 ⇒ b *)
  Definition ra := rho x0 y1 a.                                                       (* A3 ⇒ a *)
  Definition rb := rho x0 y1 b.                                                       (* A4 ⇒ b *)
  Definition W := wl x0 x1 y1 ex (comp x1 x1 y1 one1 f1) f1 (rho x1 y1 f1).          (* A0 ⇒ a *)

  (* S_{1;f} : A0 ⇒ A5, as a right comb *)
  Definition Sq := vc2 x0 y1 A0 A1 A5 g1 (vc2 x0 y1 A1 A2 A5 g2 (vc2 x0 y1 A2 A3 A5 g3 (vc2 x0 y1 A3 A4 A5 g4 g5))).

  Definition LHS := vc2 x0 y1 A0 a b W s.
  Definition RHS := vc2 x0 y1 A0 A5 b Sq g6.
  Definition hr : Ty := c3 x0 y1 A0 b LHS RHS.

  (* The stages *)
  Definition P1 := vc2 x0 y1 A0 A1 A3 g1 (vc2 x0 y1 A1 A2 A3 g2 g3).                (* A0 ⇒ A3 *)
  Definition X1 := vc2 x0 y1 A0 a b (vc2 x0 y1 A0 A1 a g1 (vc2 x0 y1 A1 A2 a g2 (vc2 x0 y1 A2 A3 a g3 ra))) s.
  Definition X2 := vc2 x0 y1 A0 A3 b P1 (vc2 x0 y1 A3 a b ra s).
  Definition Q3 := vc2 x0 y1 A3 A4 b g4 rb.
  Definition X3 := vc2 x0 y1 A0 A3 b P1 Q3.
  Definition Q4 := vc2 x0 y1 A3 A4 b g4 (vc2 x0 y1 A4 A5 b g5 g6).
  Definition X4 := vc2 x0 y1 A0 A3 b P1 Q4.

  (* B₁ at (x₀, x₁, eₓ, y₁, f₁): W ⇛ g1 ; (g2 ; (g3 ; ra)) *)
  Definition T1 := rw3 x0 y1 A0 a b W (vc2 x0 y1 A0 A1 a g1 (vc2 x0 y1 A1 A2 a g2 (vc2 x0 y1 A2 A3 a g3 ra)))
                       (B1 x0 x1 ex y1 f1) s.
  (* reassociate (g1 ; (g2 ; (g3 ; ra))) ; s into P1 ; (ra ; s), by one
     coherence over the chain of five 2-cells *)
  Definition T2 := coh (ctx (cells 5))
                       (c3 (v 0) (v 1) (v 2) (v 11)
                          (vc2 (v 0) (v 1) (v 2) (v 9) (v 11) (rcomb 1 3) (v 12))
                          (vc2 (v 0) (v 1) (v 2) (v 7) (v 11)
                               (vc2 (v 0) (v 1) (v 2) (v 3) (v 7) (v 4) (vc2 (v 0) (v 1) (v 3) (v 5) (v 7) (v 6) (v 8)))
                               (vc2 (v 0) (v 1) (v 7) (v 9) (v 11) (v 10) (v 12))))
                       (sl [x0; y1; A0; A1; g1; A2; g2; A3; g3; a; ra; b; s]).
  (* N at (x₀, y₁, a, b, s), whiskered by P1 *)
  Definition T3 := lw3 x0 y1 A0 A3 b P1 (vc2 x0 y1 A3 a b ra s) Q3 (N x0 y1 a b s).
  (* B₂ at (x₀, y₀, f₀, y₁, e_y), whiskered by g4, then by P1 *)
  Definition T4 := lw3 x0 y1 A0 A3 b P1 Q3 Q4
                       (lw3 x0 y1 A3 A4 b g4 rb (vc2 x0 y1 A4 A5 b g5 g6) (B2 x0 y0 f0 y1 ey)).
  (* reassociate the six cells *)
  Definition T5 := re6 [x0; y1; A0; A1; g1; A2; g2; A3; g3; A4; g4; A5; g5; b; g6].

  Definition fill : Tm :=
    vc3 x0 y1 A0 b LHS X1 RHS T1
      (vc3 x0 y1 A0 b X1 X2 RHS T2
         (vc3 x0 y1 A0 b X2 X3 RHS T3
            (vc3 x0 y1 A0 b X3 X4 RHS T4 T5))).
End C.

(* The three heads are well typed over their base contexts *)
Example N_typed : infer_term 3 no_definitions [] nctx (N (v 0) (v 1) (v 2) (v 3) (v 4)) = Some N_ty.
Proof. vm_compute. reflexivity. Qed.
Example B1_typed : infer_term 3 no_definitions [] chain2 (B1 (v 0) (v 1) (v 2) (v 3) (v 4)) = Some B1.ty.
Proof. vm_compute. reflexivity. Qed.
Example B2_typed : infer_term 3 no_definitions [] chain2 (B2 (v 0) (v 1) (v 2) (v 3) (v 4)) = Some B2.ty.
Proof. vm_compute. reflexivity. Qed.

(* The paste fills the (HR) boundary in the cylinder *)
Example hr_filled : infer_term 3 no_definitions [] C.cyl C.fill = Some C.hr.
Proof. vm_compute. reflexivity. Qed.

(* The (HR) type is not one coherence over the cylinder: the cylinder is not
   a pasting context, so the paste is what fills it. *)
Example hr_not_one_head :
  infer_term 3 no_definitions [] C.cyl (coh C.cyl C.hr (sl (map v (seq 0 9)))) = None.
Proof. vm_compute. reflexivity. Qed.

(* A control: with B₁ dropped (T1 replaced by T2, whose source is not the
   (HR) source), the composite is refused. *)
Example hr_needs_B1 :
  infer_term 3 no_definitions [] C.cyl
    (vc3 C.x0 C.y1 C.A0 C.b C.LHS C.X1 C.RHS C.T2
       (vc3 C.x0 C.y1 C.A0 C.b C.X1 C.X2 C.RHS C.T2
          (vc3 C.x0 C.y1 C.A0 C.b C.X2 C.X3 C.RHS C.T3
             (vc3 C.x0 C.y1 C.A0 C.b C.X3 C.X4 C.RHS C.T4 C.T5)))) = None.
Proof. vm_compute. reflexivity. Qed.
