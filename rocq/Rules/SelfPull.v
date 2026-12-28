(* The identity morphism at El (§6, over ⋆): for p : E → X, the map m := ⟨1, p, c⟩ : E → E ×_X X into the base change along 1_X is
   invertible, with the projection as its inverse. [self_pull] gives c : E ≡ E ×_X X and |c| ≡ m.

     m ; up ≡ 1       the cell of the lift
     up ; m ≡ 1       both are ≡ to the lift [υ] by (unit). For up ; m this needs its components, which are written below. At the cell of
                      the cone, (1 ◃ i)⟨h⟩ is ≡ to a composite [paste] of i with cells of h, by (nat) at this type *)
From CaTTExp Require Export Cones.
Local Notation v := var.

Definition mapT (W Z : tm) : ty := maps [W] Z.
Definition eqm (W Z f g : tm) : ty := eqT (mapT W Z) f g.
Definition asc (W X Y Z f g h : tm) : tm :=                                    (* f ; (g ; h) ≡ (f ; g) ; h *)
  gencoh [star; star; star; star; maps [v 0] (v 1); maps [v 1] (v 2); maps [v 2] (v 3)]
    (eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (thenm (v 1) (v 2) (v 3) (v 5) (v 6))) (thenm (v 0) (v 2) (v 3) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 6))) [W; X; Y; Z; f; g; h].
(* F(u) ≡ F(y) from c : u ≡ y, or from c : y ≡ u if [flip] is set. F k is F over k more variables *)
Definition cong (T : ty) (flip : bool) (u y c : tm) (C : hom) (F : nat -> tm -> tm) : tm :=
  con (if flip then path_to T u else path_from T u) (eq_ (view (wk_ty 2 (ty_of C))) (wk 2 (F 0 u)) (F 2 (v 1))) (refl C (F 0 u)) [c; y].

(* L : k ; (t ; o) ≡ a ; o, from h : c ≡ k ; t and d : c ≡ a *)
Definition Lc (W U E X k t o c a h d : tm) : tm :=
  gencoh [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 0) (v 2); mapT (v 0) (v 2);
          eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)); eqm (v 0) (v 2) (v 7) (v 8)]
    (eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (thenm (v 1) (v 2) (v 3) (v 5) (v 6))) (thenm (v 0) (v 2) (v 3) (v 8) (v 6))) [W; U; E; X; k; t; o; c; a; h; d].

Section Self.
Context (E X p : tm).
Let one := id_ob X.
Let P := pull_sg E X X p one.
Let PB := gen P 0. Let up := gen P 1. Let dn := gen P 2.
(* for a cone σ = (W, a, b, i) with a ; p ≡ b ; 1 and a morphism h = (k, h₁, h₂) to a cone (U, t, s): k ; (t ; p) ≡ k ; (s ; 1), through i *)
Definition paste (W U a b i k t s c1 c2 h1 h2 d1 d2 : tm) : tm :=
  glue (last_gap (view (mapT W X))) [thenm W U X k (thenm U E X t p); thenm W E X a p; thenm W X X b one; thenm W U X k (thenm U X X s one)]
    [(0, 1, Lc W U E X k t p c1 a h1 d1); (1, 2, i); (3, 2, Lc W U X X k s one c2 b h2 d2)] 0 3.
Definition paste_of (σ e : list tm) : tm :=                                      (* e = [h₂; h₁; k; s; t; U] *)
  let at_ l i := nth i l (v 0) in let D1 := part_at P σ 1 in let D2 := part_at P σ 2 in
  let e1 := [at_ e 2; at_ e 5] in let e2 := [at_ e 1; at_ e 2; at_ e 4; at_ e 5] in
  paste (at_ σ 3) (at_ e 5) (at_ σ 2) (at_ σ 1) (at_ σ 0) (at_ e 2) (at_ e 4) (at_ e 3)
        (carried_ D1 e1) (carried_ D2 e2) (at_ e 1) (at_ e 0) (drop_ D1 e1) (drop_ D2 e2).
End Self.
