# Fib(X) by its lifts: α represents the arrows out of e over f

*2026-12-23, "Decide whether the kernel needs marks". Argument level, by one author, read and right (`reviews/fibrations-by-lifts-check-2026-12-23.md`). The condition j, in the form with u, was read and confirmed by "Extend classifiers and fibration colimits" (`reviews/fib-as-adjunction-check-2026-12-23.md`). It proposes a smaller form of Fib(X) than `fib-as-adjunction.md` §0 (third correction). "Settle the kernel mark judgment" ran its three tests against it and found no failure. Composites are written in the order of the arrows: f ; g is f first. t ◃ ℓ is t followed by the cell ℓ, and ℓ ▹ p is ℓ followed by p.*

## 1. The form

For p : E → X let T E be the lax comma, with pr : T E → E, cod : T E → X and uni : pr ; p → cod.
```
Fib(X) :=  E : ⋆,  p : E → X,
           α : T E → E,   o : α ; p ≡ cod,
           ℓ : pr → α,                        the lift, a lax cell between maps T E → E
           c : (ℓ ▹ p) ; |o| ≡ uni,           the lift of f lies over f
           j : Inv(P)
```
P : L → Q is one map between two last structures over T E × E:
```
L  :=  ∀(W ; t : W → T E,  e : W → E,  v : t ; α → e)
Q  :=  ∀(W ; t : W → T E,  e : W → E,  a : t ; pr → e,  k : t ; cod → e ; p,   r : a ▹ p ≡ (t ◃ uni) ; k)
P  :   v  ↦  ( (t ◃ ℓ) ; v ,   |t ◃ o|⁻¹ ; (v ▹ p) ,   the cell from c )
```
- **j reads:** to give an arrow out of α(e₀, f) is to give an arrow a out of e₀ and a factorisation of its image through f. So α(e₀, f) with ℓ represents "arrows out of e₀ over f".
- **The parameter W stands on the left.** The cells a, k and v are cells between maps out of W, so maps out of W ⊗ ⟦D¹⟧. This is needed for t ◃ ℓ, and it is the same choice as in (DESC-maps).
- **P is a map of whole objects**, so j speaks about every W, lax families included. This is what fixes the naturality cells of ℓ. The pointwise reading (one map of homs for each point of T E × E) is not enough (§3 (b)).
- Everything here is a limit, a coherence, or Inv. There is no connection on ⟦D¹⟧ and no square with a prescribed boundary.
- The cartesian variance has T E := X ↓ p, ℓ : α → pr, and L, Q with their cells reversed.

**In one word: ℓ is a lift.** For any cell φ : g ; p → f with g : T → E and f : T → X, a *lift* of φ is α : T → E, o : α ; p ≡ f, ℓ : g → α, c : (ℓ ▹ p) ; |o| ≡ φ and Inv(P), with P : L → Q as below and T, g, f, φ in place of T E, pr, cod, uni. So Fib(X) says: *uni has a lift*. A lift of any other cell into p is then a restriction of this one.

**A map of fibrations** over b : X → X′ is h : E → E′, s : h ; p′ ≡ p ; b, and Inv(c_h), where c_h : T h ; α′ → α ; h is the cell that j′ gives from the point (ℓ ▹ h, k, r) of Q′ at t := T h, e := α ; h. Here k and r come from o, s and c. It is a property. The same condition without c_h: **ℓ ▹ h is a lift** of the cell (pr ; h) ; p′ → cod ; b that uni and s give. Its P is P′ restricted along T h, after composition with c_h, so by the argument of §2 it is invertible exactly when c_h is. This form needs no inverse of P′ in its statement, and it is the one to encode.

## 2. It is a property of (E, p), in every dimension

Let y be the point (ℓ, |o|⁻¹, r_c) of Q over t := 1, e := α, with r_c the cell from c. The data (α, o, ℓ, c) are the same as a map α with a point y of Q over (1, α) whose component k is invertible: contract o against k.

1. *P acts by composition.* For v over (t, e), P(v) is (t ◃ y) followed by v. If w : e → e′ is a further cell, P(v ; w) ≡ P(v) ; w, by associativity and by interchange inside a hom.
2. *Two choices are joined.* Let (α, y) and (α′, y′) both have Inv(P), Inv(P′). Take W := T E and t := 1. Since P is invertible over T E × E, there is v : α → α′ with y ; v ≡ y′, and v′ : α′ → α with y′ ; v′ ≡ y. Then P(v ; v′) ≡ y ; v ; v′ ≡ y ≡ P(1). So v ; v′ ≡ 1 by invertibility of P, and in the same way v′ ; v ≡ 1.
3. *The join is unique at every level.* The type of v with y ; v ≡ y′ is a fibre of an invertible map, so it is contractible. Invertible cells v are the cells of type ≡ (Lemma E), so the type of pairs (α, y) with Inv(P) has contractible types of ≡-cells between any two elements.
4. Inv(k) and Inv(P) are properties. ∎

This is the Yoneda argument at the one instance W := T E, t := 1, where j says that ℓ : pr → α is cocartesian relative to p, as a cell between maps T E → E (`reviews/fib-as-adjunction-check-2026-12-23.md`, last section). The naturality cells of ℓ in every dimension are parts of that one cell, so nothing is said about T E being the colimit of its cells. I do not claim that this instance alone gives Inv(P) at every t: base change and transport use j at other t, and restriction along t is not known to keep a cell cocartesian.

## 3. The three tests

**(a) p = 1_X, with directed 2-cells in X: a fibration.** Take α := cod, ℓ := uni, o and c coherences. A point of Q is (a, k, r : a ≡ (t ◃ uni) ; k), so a is contracted away, and P sends v to ((t ◃ uni) ; v, v, 1). Its inverse forgets a. The naturality cell of ℓ at a lax square is the filler of the square, and it may be directed. No connection, no square term: the two terms ρ and u of the earlier forms were connection squares only because they are maps into T E, and ℓ is a map into E.

**(b) The endo-cell over ⊤: refused.** E := ΣM, p : E → ⊤, α := 1, ℓ with components 1 and naturality cells γ_w : w → w, for M with a non-invertible monoidal endo-transformation γ of the identity. P sends an arrow of L with filler ψ to the arrow of Q over the same sides with filler ψ composed with γ. For M = {1, x}, x ⊗ x = x, γ_x = z idempotent, the filler id_x is not of this form, and id and z have the same image. So P is not invertible. At single points P is the identity, so the pointwise reading would accept it.

**(c) A second unit over X: refused.** With α = cod and p = 1_X, a second ℓ′ has components ℓ′_f and a cell c between ℓ′_f and f. c has type ≡, so ℓ′ ≡ uni. A comparison that is not invertible, as in the counterexample of §5, is not an element of c.

## 4. More examples, and which square each needs

**Base change along any f : Y → X: no square.** Let f*E := E ×_X^≡ Y, with points (e, y, i : e ; p ≡ y ; f). Put
```
α_f (e, y, i ; g : y → y′)  :=  ( α(e, |i| ; (g ▹ f)),  y′,  from o ),      ℓ_f := ( ℓ ,  g ,  from c )
```
A cell into f*E is a cell into E, a cell into Y, and a cell of type ≡ between their images in X. For ℓ_f the last one is c. For j: a point of Q_f over (t, (e″, y″)) is a, a_Y : y → y″, k_Y : y′ → y″ and a_Y ≡ g ; k_Y. Contract a_Y. What is left is k_Y, a, and a ▹ p ≡ |i| ; (g ▹ f) ; (k_Y ▹ f) up to the given cells. This is a point of Q with k := k_Y ▹ f. In the same way a point of L_f is a point v of L with v ▹ p ≡ k_Y ▹ f. So P_f is P pulled back along k_Y ↦ k_Y ▹ f, and it is invertible. f*E → E is a map of fibrations.

**Composites: no square.** For p : E → Y and q : Y → X, put ℓ^q := ℓ^q at (e ; p, f), and α_{pq}(e, f) := α_p(e, ℓ^q), ℓ_{pq} := ℓ^p at (e, ℓ^q). An arrow out of α_p(e, ℓ^q) is an a out of e with a factorisation a ▹ p ≡ ℓ^q ; m. By j for q, m is a pair (a ▹ p, k) with a ▹ p ▹ q ≡ f ; k. The first component is contracted. So j_{pq} is j_p followed by j_q.

**The free fibration T Y, for q : Y → X: one square.** p := cod : T Y → X. A point of T(T Y) is ((y, f : y ; q → x), g : x → x′). α is (y, f ; g), a point of T Y given by the lift with r := (pr ◃ uni) ; uni. ℓ is a cell into T Y, whose components are 1 : y → y and g : x → x′. The clause of T Y at its directed entry asks for one more part:
```
S₁ :   the square with sides   f,  g,  1_y ▹ q,  f ; g   and filler the unit coherence   f ; g → (1_y ▹ q) ; (f ; g)
```
as a cell between two maps out of W ⊗ ⟦D¹⟧. This is a square whose filler is invertible: the fold of ⟦D¹⟧ ⊗ ⟦D¹⟧ onto two composable arrows. The kernel has the boundary and the filler. The step from them to a map out of W ⊗ ⟦D¹⟧ ⊗ ⟦D¹⟧ is the shape-pair row, which is open. For j, the arrows of T Y have to be read back as two sides and a filler, which is the same row in the other direction.

**The comma projections: S₁ again, nothing new.** For f : A → X and g : B → X, the projection (f ↓ g) → B is the base change along g of the free fibration cod : T A → X of f. By the base change above it needs only S₁. The projection to A is the cartesian case, by duality.

So the only missing input is S₁ and its inverse reading. It is needed for examples, not for the definition, nor for 1_X, base change or composites.

## 5. Comparison with the form with u, v and j₀

`fib-as-adjunction.md` §0 has u : 1_{TE} → α ; η, v (u lies over X), j₀ (the comma component of u is invertible) and Inv(P_u).
- A cell u into T E is a cone: its E-component is ℓ : pr → α, its X-component is a cell d : cod → α ; p, and its part at uni is a square κ with sides uni, d, ℓ ▹ p and the identity.
- v says that d is |o|⁻¹, so d is no longer data. **That is why v is not needed:** ℓ has no X-component.
- With d contracted, κ is a cell between uni and (ℓ ▹ p) ; |o|. j₀ makes it invertible, so κ is a c. **That is why j₀ is not needed:** c is stated with ≡.
- P_u is P.

So (u, v, j₀) and (ℓ, c) are the same data, once a square is the same as its boundary with a filler. That equivalence uses the shape-pair row, both ways. The form of §1 does not, and that is a reason to prefer it: it can state 1_X, base change and composites from the present rules, and the form with u can not.

**The counterexample in `reviews/fib-as-adjunction-check-2026-12-23.md`, F1, is withdrawn there.** Its u^γ is not a lax transformation. Take the square w := (x, 1, id_x) from the arrow x to the arrow 1. The filler of the first composite at w contains γ_x, and that of the second contains γ_1 = id, so naturality asks for a cell σ with σ composed with γ_x = z equal to id_x. There is none. The conclusion, that (u, v, i₁, i₂) is not a property, still holds, with another example:
- Let X have two objects 0, 1, with Hom(0, 1) := C a category, trivial endo-homs and no map 1 → 0. It is checked in Rocq, with the three tests of §3 for bicategories (`rocq/Design/FibrationTests.v`, in review).
- Let G : C → C be a functor with γ : 1 → G and s : G → 1 natural and γ ; s = 1. Then u at an arrow f ∈ C is the square with sides f, G f, identities, and filler γ_f. At a square φ : f → f′ of arrows in C its naturality cell is G φ. At a square from 1₀ to f′ it is φ ; γ, at one from f to 1₁ it is s ; φ, and at one from 1₀ to 1₁ it is φ. The laws are the naturality of γ and s and γ ; s = 1.
- u is the identity on 1₀ and 1₁, so i₁ and i₂ hold. For G = 1 it is the canonical u. The two are joined only if γ is invertible.
- C := Set, G A := A × {0, 1}, γ a := (a, 0), s the projection. γ is not invertible.

## 6. What it gives, and what is open

- **Transport.** For a cell ĉ : s ; p → x of maps B → X, tr := ⟨s, ĉ⟩ ; α and λ := ⟨s, ĉ⟩ ◃ ℓ. (tr-lift), with its uniqueness at every level, is j. (tr-cc) follows.
- **Descent** uses α, ℓ, j and Inv(c_h). I have not gone through its proofs again with this form.

| Item | Owner |
|---|---|
| A reading of §§1–5 | done, `reviews/fibrations-by-lifts-check-2026-12-23.md` |
| The sheet §7, after the reading | "Make the kernel uniform in CaTT style" |
| Rocq: the tests are done for bicategories. Next, Fib(X) as a context | this thread |
| Descent proofs read with ℓ and j | "Settle the kernel mark judgment" |
| S₁ and the shape-pair row | the owner of that row |
| Soundness in Cat_ω | "Prove the whole kernel sound" |
