# The pointwise formula for Kan extensions, in general

*2026-12-23, ledger S114. Thread "Find unbiased rules for the kernel", at the coordinator's request. Argument level, **unchecked**. It replaces §4 (Kan extension) of `reviews/wanted-results-last-rows-check-2026-12-23.md`, which did the case where the homs of B are groupoids. Theorem 1, Corollary 2 and (E′) are those of `wanted-rows-derivations.md` §2.*

## 0. Answer

**No new rule is needed.** The colimit in the formula is a marked one: the cocone is lax, with ≡ at the cartesian arrows of the comma object. The cocones are the points of a last structure, as the coordinator suggested. The formula then holds for every B, by a theorem of independent use:

> **Theorem A (a family that is representable at each object is representable).** Let M be a family over B × C, contravariant in B and covariant in C. Let c₀ : Core(B) → C be a map with an equivalence c₀ ↓ C ≃ M over Core(B) × C. Then there is L : B → C with L ↓ C ≃ M over B × C, and L restricts to c₀.

> **Theorem B (pointwise left Kan extension).** Let f : A → B and d : A → C. Suppose that for b in Core(B) there is a colimit L₀(b) of d ∘ pr over f ↓ b, *lax, with ≡ at the arrows of f ↓ b that are cartesian over A*. Then there is L : B → C with these values, and a pseudo cell u : d → L f, such that composition with u is an equivalence Nat(L, e) ≃ Nat(d, e f) for every e : B → C. Nat is the object of pseudo cells.

*For users.*
- If the homs of B are groupoids, every arrow of f ↓ b is cartesian over A, so this is the ordinary colimit over f ↓ b.
- For A = ⊤ and f = x it says that Lan(c)(b) is the tensor of c by Hom_B(x, b). *Example:* B = ⟦D²⟧ from x to y. The value at y is the tensor of c by ⟦D¹⟧, the lax colimit. The ordinary colimit would give c, which is wrong.
- "Suppose that for b in Core(B)" means one construction for a variable object b, as in §1 of `wanted-results.md`. Only colimits over the shapes f ↓ b have to exist in C.

## 1. The marked cocones are a last structure

Let E := f ↓ B, with pr : E → A and cod : E → B. It is cocartesian over B and cartesian over A. Its cartesian arrows over A are one family: with Q := [⟦D¹⟧, A] ×_A E, whose points are (u : a′ → a, v : f a → b), there is a cell

    ρ : q₀ → q₁ : Q → E,       (a′, v ∘ f u) → (a, v),       over u in A and constant in B.

Q is the comma object of [⟦D¹⟧, A] → A → B with B, so Q → B is a fibration too.

**The signature.** Over A, B, C, f, d, one carrier W and the entries

    b : W → B
    c : W → C
    m : pr ; d → pr_W ; c                  a cell between maps E ×_B W → C
    s, s′, l, r                            the entries of Inv(□)

where □ is the square of m at ρ, a cell between maps Q ×_B W → C. Since ρ is constant in B and c does not change along it, □ compares d(u) ; m(a, v) with m(a′, v ∘ f u).

- *All sources are linear:* W, E ×_B W and Q ×_B W, with E → B and Q → B fibrations over the context. All targets are over the context. So this is a cone, and its last structure M exists by (form).
- *It is a kernel signature literally.* □ is built from entries before it, by coherences and by the action of m on ρ. Its inverse data are entries of the allowed kinds: two cells backwards and two of type ≡.
- *What is directed and what is not.* In m, the squares at the arrows of a fibre Hom_B(f a, b) are directed. The squares at the family ρ are invertible. At the arrows of W the squares of m are directed as well, so the arrows of M are lax squares, as in a comma.

M is over B × C. It is covariant in C, by composing m with an arrow of C. That keeps the mark, because the arrow of C does not change along ρ. It is contravariant in B: for u : b → b′ a cocone at b′ is composed with u_* : E_b → E_{b′}, and u_* maps ρ to ρ. The laws of the algebra for M are those of E, composed with m. The two actions commute.

**A colimit at b** is an object c₀(b) with a point m₀ of M over (b, c₀ b) such that v ↦ v ∘ m₀ is an equivalence c₀ b ↓ C ≃ M_b. Over Core(B), this is the hypothesis of Theorem A.

## 2. Proof of Theorem A

Let Rep be the universal object with
- b : W → B, c : W → C;
- maps θ : W ×_C (C ↓ C) → W ×_B M and θ′, θ″ back, over W × C, with cells of type ≡ which say that θ′ and θ″ are inverses of θ on the two sides.

C ↓ C → C (the source) and M → B are fibrations, so all sources are linear. An equivalence of families over W preserves transport by itself, so this is no further condition. *(It could not be written as an entry: the transport of W ×_B M along the arrows of W has a source that is not linear in W.)*

1. *p : Rep → B is fully faithful.* By Corollary 2 it is enough to see this over Core(Rep)². Let x = (b, c, θ) and x′ = (b′, c′, θ′) be over a groupoid, and let v : b → b′ be a family of arrows with any parameter W. A lift of v is an arrow w : c → c′ with an equivalence between the families c ↓ C, …, c′ ↓ C glued along w and M glued along v, which extends θ and θ′. By (DESC-lax) for cartesian fibrations, it is a cell of type ≡ in the square of
   - w^* : c′ ↓ C → c ↓ C, composition with w, and
   - v^* : M_{b′} → M_b,

   read through θ and θ′. All of these are maps of families over C that preserve transport. By the Yoneda lemma with the parameter W, such maps c′ ↓ C → c ↓ C are the arrows c → c′. So the pairs (w, cell) form a contractible object. ✓
2. *Objects lift.* (c₀, the given equivalence) is a lift of Core(B) → B to Rep.
3. By (E′), p is an equivalence. Put L := c ∘ p⁻¹. Then θ is the equivalence L ↓ C ≃ M. ∎

Step 1 is the argument of `directed-classifier.md` §3, step 1, with C in place of the classifier B, and Yoneda in place of its Theorem 1. The theorem of `wanted-rows-derivations.md` §3 on adjoints is the case M = C ↓ U.

## 3. Proof of Theorem B

**L and u.** Theorem A for the M of §1 gives L with L ↓ C ≃ M. The identity of L is a point of M over (1_B, L), a cell

    U : pr ; d → cod ; L       between maps E → C.

It is the colimit cocone at every b. Put u := U at s, where s : A → E, a ↦ (a, 1_{f a}). At an arrow t : a′ → a the arrow s(t) of E is a cocartesian arrow (a′, 1) → (a′, f t) followed by the cartesian arrow ρ : (a′, f t) → (a, 1). U is pseudo at both. At cocartesian arrows, this is the equation U_{b′} ∘ (v_* –) ≡ L(v) ∘ U_b that says that L(v) corresponds to v^*. So u is pseudo.

**The universal property.** Let e : B → C.
1. The points of L ↓ C ≃ M over (1_B, e) are: lax cells x : L → e on one side, and on the other cells m : pr ; d → cod ; e on E that are pseudo at ρ. The correspondence is m = (x at cod) ∘ U.
2. *x is pseudo iff m is pseudo at the cocartesian arrows.* The square of m at v is the square of x at v composed with U_b. Composition with U_b is an equivalence, with every parameter, so it reflects invertible cells. ✓
3. *Cells m that are pseudo at ρ and at the cocartesian arrows are the pseudo cells d → e f, by m ↦ m at s.* A cell m : pr ; d → cod ; e is a map h : E → d ↓ e over A × B. It is pseudo at the cocartesian arrows iff h preserves transport over B. E is the free fibration on f : A → B. So by Yoneda, in the form with a parameter X → B, preserving maps h over B are the maps A → d ↓ e over f. The projection to A is preserved, because it agrees on s. So h corresponds to a cell y : d → e f. By the factorisation of s(t) above, y is pseudo iff m is pseudo at the arrows ρ : (a′, f t) → (a, 1). The other values of ρ are transports of these, so this is so iff m is pseudo at ρ. ✓

Together x ↦ (x at f) ∘ u is the equivalence Nat(L, e) ≃ Nat(d, e f). All steps hold with a parameter, so it is an equivalence of objects. ∎

**Lax cells.** Step 1 alone says that lax cells L → e are the cells on E that are pseudo at ρ. They are not the lax cells d → e f. So for lax transformations Lan has a different formula, without marks, and I have not looked at it.

## 4. Rules, and points for a reader

*Rules used:* last structures with sources N ×_P W, (shape), (eqv), (cells) and (img) through (E′), and (DESC), (DESC-maps) at both variances. These are the rules that the row already names.

*Right Kan extensions* are dual: b ↓ f, with ≡ at the arrows that are cocartesian over A.

*To check first:*
1. That M is a family of both variances (§1), in particular the algebra over B.
2. Step 1 of §2, with a parameter W that is not a groupoid.
3. Step 2 of §3, that composition with U_b reflects invertible cells, which is used at the parameter [⟦D¹⟧, B].
