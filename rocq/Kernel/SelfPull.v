(* The identity morphism at El (§6, over ⋆): for p : E → X, the map m := ⟨1, p, i₀⟩ : E → E ×_X X into the base change along 1_X
   is invertible, and the projection u to E is its inverse. [self_pull] gives c : E ≡ E ×_X X and |c| ≡ m.

     m ; u ≡ 1     the cell of the lift
     u ; m ≡ 1     both are ≡ to the lift [υ] by (unit). This needs u ; m as a morphism υ → υ. Its last component says that
                   (1 ◃ i)⟨u ; m⟩ ≡ (u ; m) ◃ i, for the cell i : u ; p ≡ q ; 1 of the pullback. By [nat_paste] the left side is a
                   composite [paste] of i with two cells for the projections, and by the cell of the lift the same holds for
                   m ◃ i and i₀. The rest is coherence. *)
From CaTTExp.Kernel Require Export Cones.
Local Abbreviation v := var.

Definition mapT (W Z : tm) : ty := maps [W] Z.
Definition eqm (W Z f g : tm) : ty := eqT (mapT W Z) f g.
Definition Hm (W Z f g : tm) : hom := view (eqm W Z f g).
Definition eqq (W Z f g a b : tm) : ty := eqT (eqm W Z f g) a b.
Definition wh (W E Z u f g z : tm) : tm := term (pre W u (Cel (Hm E Z f g) z)).              (* u ◃ z *)

(* ** Coherences. The names after each context are those of its entries *)
Definition unit_r (W X f : tm) : tm :=                                                                    (* f ; 1 ≡ f *)
  gencoh [star; star; mapT (v 0) (v 1)] (eqm (v 0) (v 1) (thenm (v 0) (v 1) (v 1) (v 2) (id_ob (v 1))) (v 2)) [W; X; f].
Definition assoc3 (W E U Z u m f : tm) : tm :=                                                   (* (u ; m) ; f ≡ u ; (m ; f) *)
  gencoh [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3)]
    (eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 6)) (thenm (v 0) (v 1) (v 3) (v 4) (thenm (v 1) (v 2) (v 3) (v 5) (v 6))))
    [W; E; U; Z; u; m; f].
(* L : k ; (t ; o) ≡ a ; o, from h : c ≡ k ; t and d : c ≡ a *)
Definition Lc (W U Y Z k t o c a h d : tm) : tm :=
  gencoh [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 0) (v 2); mapT (v 0) (v 2);
          eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)); eqm (v 0) (v 2) (v 7) (v 8)]
    (eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (thenm (v 1) (v 2) (v 3) (v 5) (v 6))) (thenm (v 0) (v 2) (v 3) (v 8) (v 6)))
    [W; U; Y; Z; k; t; o; c; a; h; d].
(* u ; (g ; o) ≡ a ; o, from y : u ; g ≡ a *)
Definition Wc (W E Y Z u g o a y : tm) : tm :=
  gencoh [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 0) (v 2);
          eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 7)]
    (eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (thenm (v 1) (v 2) (v 3) (v 5) (v 6))) (thenm (v 0) (v 2) (v 3) (v 7) (v 6)))
    [W; E; Y; Z; u; g; o; a; y].
(* z ≡ a, from l : x ≡ g, s : z ≡ u ; x and w : u ; g ≡ a *)
Definition Psi (W E Z u x g l z s a w : tm) : tm :=
  gencoh [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); eqm (v 1) (v 2) (v 4) (v 5);
          mapT (v 0) (v 2); eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 3) (v 4));
          mapT (v 0) (v 2); eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 5)) (v 9)]
    (eqm (v 0) (v 2) (v 7) (v 9)) [W; E; Z; u; x; g; l; z; s; a; w].
(* z ≡ z′, from l : x ≡ x′, s : z ≡ u ; x and s′ : z′ ≡ u ; x′ *)
Definition Fw (W E Z u x x' l z s z' s' : tm) : tm :=
  gencoh [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); eqm (v 1) (v 2) (v 4) (v 5);
          mapT (v 0) (v 2); eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 3) (v 4));
          mapT (v 0) (v 2); eqm (v 0) (v 2) (v 9) (thenm (v 0) (v 1) (v 2) (v 3) (v 5))]
    (eqm (v 0) (v 2) (v 7) (v 9)) [W; E; Z; u; x; x'; l; z; s; z'; s'].
(* c ≡ (u ; m) ; t, from b : m ; t ≡ g, y : u ; g ≡ a and d : c ≡ a *)
Definition Hc (W E U Y u m t g b a y c d : tm) : tm :=
  gencoh [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 1) (v 3);
          eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 7); mapT (v 0) (v 3); eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (v 7)) (v 9);
          mapT (v 0) (v 3); eqm (v 0) (v 3) (v 11) (v 9)]
    (eqm (v 0) (v 3) (v 11) (thenm (v 0) (v 2) (v 3) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 6))) [W; E; U; Y; u; m; t; g; b; a; y; c; d].
Definition span (H : hom) (c x y h d : tm) : tm := glue H [c; x; y] [(0, 1, h); (0, 2, d)] 1 2.          (* as in cone_beta *)
Definition three (H : hom) (x0 x1 x2 x3 l1 i l2 : tm) : tm := glue H [x0; x1; x2; x3] [(0, 1, l1); (1, 2, i); (3, 2, l2)] 0 3.
Definition mH (W Z : tm) : hom := last_gap (view (mapT W Z)).

(* L for the morphism u ; m, with the cell Hc, by L for m *)
Definition L_comp (W E U Y Z u m t o g c' h' d' a y c d : tm) : tm :=
  gencoh [star; star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 3) (v 4); mapT (v 1) (v 3);
          mapT (v 1) (v 3); eqm (v 1) (v 3) (v 10) (thenm (v 1) (v 2) (v 3) (v 6) (v 7)); eqm (v 1) (v 3) (v 10) (v 9);
          mapT (v 0) (v 3); eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 5) (v 9)) (v 13); mapT (v 0) (v 3); eqm (v 0) (v 3) (v 15) (v 13)]
    (let k := thenm (v 0) (v 1) (v 2) (v 5) (v 6) in let f := thenm (v 2) (v 3) (v 4) (v 7) (v 8) in let mt := thenm (v 1) (v 2) (v 3) (v 6) (v 7) in
     let z := thenm (v 0) (v 2) (v 4) k f in let e := thenm (v 0) (v 3) (v 4) (v 13) (v 8) in
     eqq (v 0) (v 4) z e
       (Lc (v 0) (v 2) (v 3) (v 4) k (v 7) (v 8) (v 15) (v 13)
          (Hc (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 9) (span (mH (v 1) (v 3)) (v 10) mt (v 9) (v 11) (v 12)) (v 13) (v 14) (v 15) (v 16)) (v 16))
       (Psi (v 0) (v 1) (v 4) (v 5) (thenm (v 1) (v 2) (v 4) (v 6) f) (thenm (v 1) (v 3) (v 4) (v 9) (v 8))
          (Lc (v 1) (v 2) (v 3) (v 4) (v 6) (v 7) (v 8) (v 10) (v 9) (v 11) (v 12)) z (assoc3 (v 0) (v 1) (v 2) (v 4) (v 5) (v 6) f) e
          (Wc (v 0) (v 1) (v 3) (v 4) (v 5) (v 9) (v 8) (v 13) (v 14))))
    [W; E; U; Y; Z; u; m; t; o; g; c'; h'; d'; a; y; c; d].
(* L for the morphism 1 *)
Definition L_one (W Y Z a o c h : tm) : tm :=
  gencoh [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 5) (thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v 3))]
    (let one := id_ob (v 0) in let ao := thenm (v 0) (v 1) (v 2) (v 3) (v 4) in
     eqq (v 0) (v 2) (thenm (v 0) (v 0) (v 2) one ao) ao
       (Lc (v 0) (v 0) (v 1) (v 2) one (v 3) (v 4) (v 5) (v 3) (v 6)
          (glue (mH (v 0) (v 1)) [v 5; thenm (v 0) (v 0) (v 1) one (v 3); v 3] [(0, 1, v 6); (1, 2, unit_l (v 0) (v 1) (v 3))] 0 2))
       (unit_l (v 0) (v 2) ao)) [W; Y; Z; a; o; c; h].
(* 1 ◃ i ≡ the composite of i with the two units *)
Definition one_whisk (W Z f g i : tm) : tm :=
  gencoh [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3)]
    (let one := id_ob (v 0) in let on x := thenm (v 0) (v 0) (v 1) one x in
     eqq (v 0) (v 1) (on (v 2)) (on (v 3)) (wh (v 0) (v 0) (v 1) one (v 2) (v 3) (v 4))
       (three (mH (v 0) (v 1)) (on (v 2)) (v 2) (v 3) (on (v 3)) (unit_l (v 0) (v 1) (v 2)) (v 4) (unit_l (v 0) (v 1) (v 3)))) [W; Z; f; g; i].

Section Self.
Context (E X p : tm).
Let one := id_ob X.
Let P := pull_sg E X X p one.
(* a cone σ = (W, a, b, i) with i : a ; p ≡ b ; 1, and a morphism e = (k, h₁, h₂) from it to (U, t, s), both with the last entry first *)
Definition paste (σ e : list tm) : tm :=
  let at_ l i := nth i l (v 0) in let D1 := part_at P σ 1 in let D2 := part_at P σ 2 in
  let W := at_ σ 3 in let a := at_ σ 2 in let b := at_ σ 1 in let k := at_ e 2 in let U := at_ e 5 in let t := at_ e 4 in let s := at_ e 3 in
  let e1 := [k; U] in let e2 := [at_ e 1; k; t; U] in
  three (mH W X) (thenm W U X k (thenm U E X t p)) (thenm W E X a p) (thenm W X X b one) (thenm W U X k (thenm U X X s one))
    (Lc W U E X k t p (carried_ D1 e1) a (at_ e 1) (drop_ D1 e1)) (at_ σ 0) (Lc W U X X k s one (carried_ D2 e2) b (at_ e 0) (drop_ D2 e2)).
End Self.

(* (1 ◃ i)⟨h⟩ ≡ paste, by (nat) *)
Definition nat_paste (E X p : tm) (σ e : list tm) : tm :=
  let one := id_ob X in let P := pull_sg E X X p one in let at_ l i := nth i l (v 0) in
  let W := at_ σ 3 in let a := at_ σ 2 in let b := at_ σ 1 in let i := at_ σ 0 in let s := skipn 1 σ in let es := skipn 1 (entries P) in
  let Q := Sg Last es in let ones := cone_ones es s in let f := thenm W E X a p in let g := thenm W X X b one in
  let on x := thenm W W X (id_ob W) x in
  let C := let w := wk 6 in let P' := pull_sg (w E) (w X) (w X) (w p) (id_ob (w X)) in let σ' := map w σ in
    eqq (w W) (w X) (thenm (w W) (v 5) (w X) (v 2) (thenm (v 5) (w E) (w X) (v 4) (w p))) (thenm (w W) (v 5) (w X) (v 2) (thenm (v 5) (w X) (w X) (v 3) (id_ob (w X))))
        (carried_ (part_at P' σ' 3) (vs 0 6)) (paste (w E) (w X) (w p) σ' (vs 0 6)) in
  let H := Hm W X (on f) (on g) in
  (* L at 1 is a unit: x is a or b, D the part for it, and o the map after it *)
  let D1 := part_at P σ 1 in let D2 := part_at P σ 2 in let D3 := part_at P σ 3 in
  let e1 := [id_ob W; W] in let e2 := skipn 1 ones ++ skipn 1 s in
  let lam Y o x D e :=
    let c := carried_ D e in let L W W' Y X x o c h d := Lc W W Y X W' x o c x h d in
    let H := Hm W X (on (thenm W Y X x o)) (thenm W Y X x o) in
    let La := L W (id_ob W) Y X x o c (carried_one D) (drop_ D e) in let Lb := L W (id_ob W) Y X x o c (carried_one D) (drop_val D) in
    let F := let w := wk 1 in L (w W) (id_ob (w W)) (w Y) (w X) (w x) (w o) (w c) (w (carried_one D)) (v 0) in
    (La, glue H [La; Lb; unit_l W X (thenm W Y X x o)]
       [(0, 1, cong H F false (eqm W Y c x) (drop_ D e) (drop_val D) (drop_one D)); (1, 2, L_one W Y X x o c (carried_one D))] 0 2) in
  let '(L1, l1) := lam E p a D1 e1 in let '(L2, l2) := lam X one b D2 e2 in
  let T3 L L' := three (mH W X) (on f) f g (on g) L i L' in
  let u1 := unit_l W X f in let u2 := unit_l W X g in
  let x0 := carried_ D3 (ones ++ s) in let x1 := wh W W X (id_ob W) f g i in
  let F1 := let w := wk 1 in three (mH (w W) (w X)) (w (on f)) (w f) (w g) (w (on g)) (v 0) (w i) (w u2) in
  let F2 := let w := wk 1 in three (mH (w W) (w X)) (w (on f)) (w f) (w g) (w (on g)) (w L1) (w i) (v 0) in
  con (ordinary_motive (eMor Q s)) C
    (glue H [x0; x1; T3 u1 u2; T3 L1 u2; T3 L1 L2]
       [(0, 1, carried_one D3); (1, 2, one_whisk W X f g i); (2, 3, cong H F1 true (eqm W X (on f) f) u1 L1 l1); (3, 4, cong H F2 true (eqm W X (on g) g) u2 L2 l2)] 0 4) e.

(* 1 ; p ≡ p ; 1. It is the second component of the identity at El *)
Definition swap_one (E X p : tm) : tm :=
  gencoh [star; star; mapT (v 0) (v 1)] (eqm (v 0) (v 1) (thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v 2)) (thenm (v 0) (v 1) (v 1) (v 2) (id_ob (v 1)))) [E; X; p].
(* y : u ; p ≡ q from i : u ; p ≡ q ; 1, and back *)
Definition strip (W X f q i : tm) : tm := glue (mH W X) [f; thenm W X X q (id_ob X); q] [(0, 1, i); (1, 2, unit_r W X q)] 0 2.
Definition unstrip (W X f q y : tm) : tm := glue (mH W X) [f; q; thenm W X X q (id_ob X)] [(0, 1, y); (2, 1, unit_r W X q)] 0 2.
(* u ; (1 ; p) ≡ u ; p and u ; (p ; 1) ≡ q ; 1, and i as the composite of the first one, u ◃ (1 ; p ≡ p ; 1) and the second one *)
Definition w1 (W E X u p : tm) : tm := Wc W E E X u (id_ob E) p u (unit_r W E u).
Definition w2 (W E X u p q y : tm) : tm := Wc W E X X u p (id_ob X) q y.
Definition around (W E X u p q y : tm) : tm :=
  let g1 := thenm E E X (id_ob E) p in let g2 := thenm E X X p (id_ob X) in
  glue (mH W X) [thenm W E X u p; thenm W E X u g1; thenm W E X u g2; thenm W X X q (id_ob X)]
       [(1, 0, w1 W E X u p); (1, 2, wh W E X u g1 g2 (swap_one E X p)); (2, 3, w2 W E X u p q y)] 0 3.
Definition around_eq (W E X u p q i : tm) : tm :=
  let f := thenm W E X u p in let g := thenm W X X q (id_ob X) in let y := strip W X f q i in
  glue (Hm W X f g) [i; unstrip W X f q y; around W E X u p q y]
    [(0, 1, gencoh [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (thenm (v 0) (v 1) (v 1) (v 3) (id_ob (v 1)))]
              (eqq (v 0) (v 1) (v 2) (thenm (v 0) (v 1) (v 1) (v 3) (id_ob (v 1))) (v 4) (unstrip (v 0) (v 1) (v 2) (v 3) (strip (v 0) (v 1) (v 2) (v 3) (v 4))))
              [W; X; f; q; i]);
     (1, 2, gencoh [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 0) (v 2); eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5)]
              (let f := thenm (v 0) (v 1) (v 2) (v 3) (v 4) in
               eqq (v 0) (v 2) f (thenm (v 0) (v 2) (v 2) (v 5) (id_ob (v 2))) (unstrip (v 0) (v 2) f (v 5) (v 6)) (around (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)))
              [W; E; X; u; p; q; y])] 0 2.
(* the two composites of the u ◃ lᵢ and u ◃ i₀ *)
Definition push (W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1 a2 w2 : tm) : tm :=
  gencoh [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); eqm (v 1) (v 2) (v 4) (v 5); mapT (v 1) (v 2); eqm (v 1) (v 2) (v 5) (v 7);
          mapT (v 1) (v 2); eqm (v 1) (v 2) (v 9) (v 7); mapT (v 0) (v 2); eqm (v 0) (v 2) (v 11) (thenm (v 0) (v 1) (v 2) (v 3) (v 4));
          mapT (v 0) (v 2); eqm (v 0) (v 2) (v 13) (thenm (v 0) (v 1) (v 2) (v 3) (v 9));
          mapT (v 0) (v 2); eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 5)) (v 15);
          mapT (v 0) (v 2); eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 7)) (v 17)]
    (let P := Psi (v 0) (v 1) (v 2) (v 3) in let on := thenm (v 0) (v 1) (v 2) (v 3) in
     eqq (v 0) (v 2) (v 11) (v 13)
       (three (mH (v 0) (v 2)) (v 11) (v 15) (v 17) (v 13) (P (v 4) (v 5) (v 6) (v 11) (v 12) (v 15) (v 16))
          (glue (mH (v 0) (v 2)) [v 15; on (v 5); on (v 7); v 17] [(1, 0, v 16); (1, 2, wh (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8)); (2, 3, v 18)] 0 3)
          (P (v 9) (v 7) (v 10) (v 13) (v 14) (v 17) (v 18)))
       (Fw (v 0) (v 1) (v 2) (v 3) (v 4) (v 9) (three (mH (v 1) (v 2)) (v 4) (v 5) (v 7) (v 9) (v 6) (v 8) (v 10)) (v 11) (v 12) (v 13) (v 14)))
    [W; E; Z; u; x0; g1; l1; g2; i0; x3; l2; z0; s0; z3; s3; a1; w1; a2; w2].
(* u ◃ (m ◃ z), moved along assoc3, is (u ; m) ◃ z *)
Definition whisk2 (W E U Z u m f f' z : tm) : tm :=
  gencoh [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 2) (v 3); eqm (v 2) (v 3) (v 6) (v 7)]
    (let k := thenm (v 0) (v 1) (v 2) (v 4) (v 5) in let m := thenm (v 1) (v 2) (v 3) (v 5) in let on := thenm (v 0) (v 2) (v 3) k in
     let s := assoc3 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) in
     eqq (v 0) (v 3) (on (v 6)) (on (v 7))
       (Fw (v 0) (v 1) (v 3) (v 4) (m (v 6)) (m (v 7)) (wh (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 8)) (on (v 6)) (s (v 6)) (on (v 7)) (s (v 7)))
       (wh (v 0) (v 2) (v 3) k (v 6) (v 7) (v 8))) [W; E; U; Z; u; m; f; f'; z].

Section Inverse.
Context (E X p : tm).
Let one := id_ob X.
Let P := pull_sg E X X p one.
Let B := gen P 0. Let u := gen P 1. Let q := gen P 2. Let i := gen P 3.
Let i0 := swap_one E X p.
Let σ := [i0; p; id_ob E; E].
Let υ := [i; q; u; B].
Definition self_m : tm := lft P σ 0.
Let m := self_m.
Let k := thenm B E B u m.
Let f := thenm B E X u p. Let f' := thenm B X X q one.
Let mf := thenm E B X m f. Let mf' := thenm E B X m f'.
(* the lift [σ] at its first three entries, and what it says: l₁ : m ; (u ; p) ≡ 1 ; p, l₂ : m ; (q ; 1) ≡ p ; 1, and the cell a of m ◃ i *)
Let em := [lft P σ 2; lft P σ 1; m; q; u; B].
Let c1' := carried_ (part_at P σ 1) [m; B]. Let d1' := drop_ (part_at P σ 1) [m; B].
Let c2' := carried_ (part_at P σ 2) [lft P σ 1; m; u; B]. Let d2' := drop_ (part_at P σ 2) [lft P σ 1; m; u; B].
Let l1 := Lc E B E X m u p c1' (id_ob E) (lft P σ 1) d1'.
Let l2 := Lc E B X X m q one c2' p (lft P σ 2) d2'.
Definition self_a : tm :=
  glue (Hm E X mf mf') [wh E B X m f f' i; carried_ (part_at P σ 3) em; paste E X p σ em] [(1, 0, lft P σ 3); (1, 2, nat_paste E X p σ em)] 0 2.
(* the components of u ; m : υ → υ *)
Let c1 := carried_ (part_at P υ 1) [k; B]. Let d1 := drop_ (part_at P υ 1) [k; B].
Let y1 := unit_r B E u.
Definition self_e : tm := Hc B E B E u m u (id_ob E) (span (mH E E) c1' (thenm E B E m u) (id_ob E) (lft P σ 1) d1') u y1 c1 d1.
Let c2 := carried_ (part_at P υ 2) [self_e; k; u; B]. Let d2 := drop_ (part_at P υ 2) [self_e; k; u; B].
Let y2 := strip B X f q i.
Definition self_x : tm := Hc B E B X u m q p (span (mH E X) c2' (thenm E B X m q) p (lft P σ 2) d2') q y2 c2 d2.
Definition self_i : tm :=
  let e := [self_x; self_e; k; q; u; B] in let H := Hm B X (thenm B B X k f) (thenm B B X k f') in
  let kf := thenm B B X k f in let kf' := thenm B B X k f' in let s := assoc3 B E B X u m f in let s' := assoc3 B E B X u m f' in
  let g1 := thenm E E X (id_ob E) p in let g2 := thenm E X X p one in
  let M1 := Lc B B E X k u p c1 u self_e d1 in let M2 := Lc B B X X k q one c2 q self_x d2 in
  let v1 := w1 B E X u p in let v2 := w2 B E X u p q y2 in
  let N1 := Psi B E X u mf g1 l1 kf s f v1 in let N2 := Psi B E X u mf' g2 l2 kf' s' f' v2 in
  let J := around B E X u p q y2 in let w := wk 1 in
  let T a j b := three (mH B X) kf f f' kf' a j b in let T' a j b := three (mH (w B) (w X)) (w kf) (w f) (w f') (w kf') a j b in
  let mid := three (mH E X) mf g1 g2 mf' l1 i0 l2 in
  glue H [carried_ (part_at P υ 3) e; T M1 i M2; T N1 i M2; T N1 i N2; T N1 J N2; Fw B E X u mf mf' mid kf s kf' s';
          Fw B E X u mf mf' (wh E B X m f f' i) kf s kf' s'; wh B B X k f f' i]
    [(0, 1, nat_paste E X p υ e);
     (1, 2, cong H (T' (v 0) (w i) (w M2)) false (eqm B X kf f) M1 N1 (L_comp B E B E X u m u p (id_ob E) c1' (lft P σ 1) d1' u y1 c1 d1));
     (2, 3, cong H (T' (w N1) (w i) (v 0)) false (eqm B X kf' f') M2 N2 (L_comp B E B X X u m q one p c2' (lft P σ 2) d2' q y2 c2 d2));
     (3, 4, cong H (T' (w N1) (v 0) (w N2)) false (eqm B X f f') i J (around_eq B E X u p q i));
     (4, 5, push B E X u mf g1 l1 g2 i0 mf' l2 kf s kf' s' f v1 f' v2);
     (6, 5, cong H (Fw (w B) (w E) (w X) (w u) (w mf) (w mf') (v 0) (w kf) (w s) (w kf') (w s')) false (eqm E X mf mf') (wh E B X m f f' i) mid self_a);
     (6, 7, whisk2 B E B X u m f f' i)] 0 7.
(* [υ] ≡ h for a morphism h : υ → υ, by (unit) *)
Definition self_unit (h : list tm) : tm :=
  let T := mapT B B in let t := lft P υ 0 in con (ordinary_motive (eLift P υ)) (eqT (wk_ty 4 T) (wk 4 t) (v 3)) (reflT T t) h.
Definition self_pull : tm * tm :=
  let l := glue (mH B B) [k; lft P υ 0; id_ob B] [(1, 0, self_unit [self_i; self_x; self_e; k]); (1, 2, self_unit (cone_ones (entries P) υ))] 0 2 in
  let r := cone_beta P σ 1 in
  (inv false 0 star E B m u u l r, inv true 0 star E B m u u l r).
End Inverse.
