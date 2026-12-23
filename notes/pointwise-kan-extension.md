# The pointwise formula for Kan extensions, in general

*2026-12-23, ledger S114. Thread "Find unbiased rules for the kernel", at the coordinator's request. Argument level, **read once** (`reviews/wanted-results-lemmas-and-kan-second-reading-2026-12-23.md` §4): it holds, given the open input of §5. Its points K-2 and K-3 are written in. It replaces §4 (Kan extension) of `reviews/wanted-results-last-rows-check-2026-12-23.md`, which did the case where the homs of B are groupoids. Theorem 1, Corollary 2 and (E′) are those of `wanted-rows-derivations.md` §2.*

## 0. Answer

**No new rule is needed.** The colimit in the formula is a marked one: the cocone is lax, with ≡ at the cartesian arrows of the comma object. The cocones are the points of a last structure, as the coordinator suggested. The formula then holds for every B, by a theorem of independent use:

> **Theorem A (a family that is representable at each object is representable).** Let M be a family over B × C, contravariant in B and covariant in C. Let c₀ : Core(B) → C be a map with an equivalence c₀ ↓ C ≃ M over Core(B) × C. Then there is L : B → C with L ↓ C ≃ M over B × C, and L restricts to c₀.

> **Theorem B (pointwise left Kan extension).** Let f : A → B and d : A → C. Suppose that for b in Core(B) there is a colimit L₀(b) of d ∘ pr over f ↓ b, *lax, with ≡ at the arrows of f ↓ b that are cartesian over A*. Then there is L : B → C with these values, and a pseudo cell u : d → L f, such that composition with u is an equivalence Nat(L, e) ≃ Nat(d, e f) for every e : B → C. Nat is the object of pseudo cells. *Pseudo* means that the squares of the cell at arrows are invertible, as cells in a gap (the condition mix of spec ch. 8). This form does not use S113. For lax cells d → e f see Theorem C in §4.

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

   read through θ and θ′. All of these are maps of families over C that preserve transport. By the Yoneda lemma with the parameter W (directed path induction, `descent-from-algebras.md` §2.5, for the free cartesian fibration on c : W → C, where W need not be a groupoid), such maps c′ ↓ C → c ↓ C are the arrows c → c′. So the pairs (w, cell) form a contractible object. ✓
2. *Objects lift.* (c₀, the given equivalence) is a lift of Core(B) → B to Rep.
3. By (E′), p is an equivalence. Put L := c ∘ p⁻¹. Then θ is the equivalence L ↓ C ≃ M. ∎

Step 1 is the argument of `directed-classifier.md` §3, step 1, with C in place of the classifier B, and Yoneda in place of its Theorem 1. The theorem of `wanted-rows-derivations.md` §3 on adjoints is the case M = C ↓ U.

## 3. Proof of Theorem B

**L and u.** Theorem A for the M of §1 gives L with L ↓ C ≃ M. The identity of L is a point of M over (1_B, L), a cell

    U : pr ; d → cod ; L       between maps E → C.

It is the colimit cocone at every b. Put u := U at s, where s : A → E, a ↦ (a, 1_{f a}). At an arrow t : a′ → a the arrow s(t) of E is a cocartesian arrow (a′, 1) → (a′, f t) followed by the cartesian arrow ρ : (a′, f t) → (a, 1), by the universal property of the first. U is pseudo at both. *Cocartesian arrows:* θ : L ↓ C ≃ M is a map of families over B × C, so it keeps the fibre part of an arrow over v. The arrow of L ↓ C that 1_L gives at v has an identity as its fibre part. So the arrow of M that U gives at v has an invertible one, and this fibre part is the square of U at the lifts of v, from L(v) ∘ U_b to U_{b′} ∘ (v_* –). *Arrows ρ:* by the entries of M. So u is pseudo.

**The universal property.** Let e : B → C.
1. The points of L ↓ C ≃ M over (1_B, e) are: lax cells x : L → e on one side, and on the other cells m : pr ; d → cod ; e on E that are pseudo at ρ. The correspondence is m = (x at cod) ∘ U.
2. *x is pseudo iff m is pseudo at the cocartesian arrows.* The square of m at v is the square of x at v composed with U_b, followed by the square of U at v, which is invertible by "L and u" above. Composition with U_b is an equivalence, with every parameter, so it reflects invertible cells. ✓
3. *Cells m that are pseudo at ρ and at the cocartesian arrows are the pseudo cells d → e f, by m ↦ m at s.* A cell m : pr ; d → cod ; e is a map h : E → d ↓ e over A × B. It is pseudo at the cocartesian arrows iff h preserves transport over B. E is the free fibration on f : A → B. So by Yoneda, in the form with a parameter X → B, preserving maps h over B are the maps A → d ↓ e over f. The projection to A is preserved, because it agrees on s. So h corresponds to a cell y : d → e f. By the factorisation of s(t) above, y is pseudo iff m is pseudo at the arrows ρ : (a′, f t) → (a, 1). The other values of ρ are transports of these, so this is so iff m is pseudo at ρ. ✓

Together x ↦ (x at f) ∘ u is the equivalence Nat(L, e) ≃ Nat(d, e f). All steps hold with a parameter, so it is an equivalence of objects. ∎

## 4. Lax transformations

Choose which arrows of A carry ≡. Let Σ → [⟦D¹⟧, A] be any family of arrows of A. Call a cell y : d → e f *pseudo at Σ* if its squares at the arrows of Σ are invertible. Write M_Σ for the last structure of §1 with the inverse data asked only at the ρ that lie over Σ. The source of those entries is Q_Σ ×_B W with Q_Σ := Σ ×_A E, the pullback along the target. It is again a fibration over B, so M_Σ exists and is a family over B × C.

> **Theorem C.** Suppose that for b in Core(B) there is a colimit L_Σ(b) of d ∘ pr over f ↓ b, lax, with ≡ at the cartesian arrows over Σ. Then there are L_Σ : B → C with these values and a cell u : d → L_Σ f, pseudo at Σ, such that composition with u is an equivalence, for every e : B → C:
>
> { pseudo cells L_Σ → e } ≃ { cells d → e f that are pseudo at Σ }.

- Σ = all arrows of A: this is Theorem B.
- **Σ empty: lax transformations.** L(b) is the lax colimit of d over f ↓ b, with no marks, and pseudo cells L → e are the lax cells d → e f.
- *Example.* For B = ⊤ these are the colimit and the lax colimit of d over A. For A = ⊤ the two agree.

*Proof.* The proof of Theorem B, with "at ρ" read as "at ρ over Σ". Theorem A holds for any family. In step 3 the arrows ρ over Σ are the transports of those at v = 1, so m is pseudo at them iff y is pseudo at Σ. ∎

A parameter W enters as A × W and B × W, because E ×_B (B × W) = E × W. So arrows on both sides are modifications.

**Lax cells on both sides: there is no such extension.** One could ask for L with { lax cells L → e } ≃ { lax cells d → e f } for every e. It does not exist in general, even when C has all colimits.

*Counterexample.* Let C be the 2-category of small categories, B := ⟦D¹⟧, A := ⊤, f := 0 and d := ⊤. Write L as l : L₀ → L₁. The right side is the category e₀.
1. Take e : ⊤ → ⟦D¹⟧ with the value 0 or 1. The right side is ⊤. A lax cell L → e is a functor g : L₁ → ⟦D¹⟧ with a transformation between the constant functor at that value and g ∘ l, in the direction fixed by "lax". Choose the value 0 if the transformation starts at the constant functor, and 1 if it ends there. Then there is exactly one transformation for every g.
2. So there is exactly one functor L₁ → ⟦D¹⟧. The two constant functors must agree, so L₁ is empty. Then L₀ is empty, since it maps to L₁.
3. Then { lax cells L → e } is ⊤ for every e, and it should be e₀. ∎

So this is a fact about 2-categories, and no rule is missing. Theorem C is the most that holds with an equivalence. What Theorem A gives for lax cells L_Σ → e is step 1 of §3: they are the cells on E that are pseudo at ρ over Σ.

## 5. Does this use the open square (S113)?

S113 asks for a square, a map ⟦D¹⟧ ⊗ ⟦D¹⟧ → X, built from its four sides and a **directed** 2-cell.

- **The theorems never build such a square.** The directed squares are those of m, U, x and y. They come with these cells, as their action on arrows, or as entries of M.
- **They do use that three projections are fibrations:** C ↓ C → C, E = f ↓ B → B and M → B × C. To show this one builds squares whose filler is the unit or the composition of arrows, the connection and the fold ⟦D¹⟧ ⊗ ⟦D¹⟧ → [2] (F3 of `reviews/fib-as-adjunction-check-2026-12-23.md`). **Settled if (lift) holds at cells of cones** (`cells-of-structures.md` §5): `fibrations-from-cells.md` §§3, 4 gives all three, with the lifts as terms (unread). From (DESC) alone the squares can be had (`connections-from-descent.md`), but not the cancellation laws that E and M need.
- *This is not special to Kan extensions.* `wanted-rows-derivations.md` §2, Corollary 2 and §3, uses that commas are fibrations in the same way, and so does the Yoneda lemma.
- *ρ is no further use.* It can be read off from the fibration E → B: for t : a′ → a the arrow s(t) factors through the lift of f t at s(a′), and ρ is the second factor. The general ρ is its transport along v.
- *The example B = ⟦D²⟧ does use S113 itself,* because Hom(x, y) ≃ ⟦D¹⟧ is computed with ⟦D²⟧ as a lax pushout. The general statement does not.

## 6. Rules, and points for a reader

*Rules used:* last structures with sources N ×_P W, (shape), (eqv), (cells) and (img) through (E′), and (DESC), (DESC-maps) at both variances. These are the rules that the row already names.

*Right Kan extensions* are dual: b ↓ f, with ≡ at the arrows that are cocartesian over A.

*Open input:* that the three projections of §5 are fibrations, which follows from (lift) at cells, `fibrations-from-cells.md` (unread).

*Read:* the four points that stood here (M as a family of both variances; Theorem A step 1 for a general W; composition with U_b; Theorem C and its counterexample) hold, by the reading named at the top.
