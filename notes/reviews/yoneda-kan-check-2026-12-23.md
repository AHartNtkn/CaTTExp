# Check of `yoneda-kan-and-quotients.md` §§2–3

*2026-12-23, thread "Find unbiased rules for the kernel", at the author's request. §1 (quotients) was not read. By hand, argument level.*

## 0. Verdict

| Part | Verdict |
|---|---|
| §2, Yoneda | **right for maps, and wrong for lax cells between them** as the statement can be read. The hom has to be the pseudo one (Y1). The proof is right with one lemma named (Y2) |
| §3.1, φ_g inverts W iff Inv(c_g) | **right.** No test at points |
| §3 step 2 and "Passing to L" | right for maps. The sentence on cells is false for lax cells (K1). Same repair as Y1 |
| §3 step 3, L is a fibration | right, with one step written out (K2) |
| Hidden uses of descent | none in §2. In §3 only (U1)⁻, in step 3 |
| "φ_g preserves transport automatically" | **right**, by the lemma αTα ≡ αμ (Y2) |

## 1. Yoneda

**Y1. Cells between preserving maps.** Read Map^pres_{/C}(a ↓ C, E) as the full sub-object of the *lax* maps over C, with all lax cells over C. Then the claim is false.

*Counterexample.* C = ⟦D¹⟧ and a = 0, so a ↓ C is ⟦D¹⟧ over C by the identity. Let E₀ = ⊤, and let E₁ have an object x, an arrow t : x → x and a 2-cell γ between t and 1ₓ, in either direction. Let E be the fibration with transport ⊤ ↦ x. Its lift is ℓ : ∗ → x. Take φ = ψ the map that picks ℓ. A lax cell φ ⇒ ψ over C is a cell θ₀ in E₀, a cell θ₁ : x → x in E₁, and a 2-cell between θ₁ ∘ ℓ and ℓ ∘ θ₀. The data (1, t, γ), with γ in the direction that lax cells have, is one. It is not the identity cell, and both restrict to 1_∗ in E_a. So restriction is not faithful on cells.

The proof does not show this. For a cell θ, the comparison of α ∘ Tθ with θ ∘ μ is the interchanger of θ with ρ, which is directed. Inv(c_φ) and Inv(c_ψ) do not invert it.

*Repair.* The cells must preserve transport too. State the lemma for every parameter:

> For every X → C and every fibration E over C, composition with η gives an equivalence between the preserving maps T(X) → E over C and all maps X → E over C.

For X = W × ⊤ → C, constant at a, T(X) is W × (a ↓ C), with the **cartesian** product, since the fibre of T(X) over (w, u) does not change along W. So the object Map^pres_{/C}(a ↓ C, E) is the one whose W-points are preserving maps W × (a ↓ C) → E over C, that is, a sub-object of the pseudo hom A\ᵐE of chapter 8. With this definition it is ≃ E_a, by the lemma at all W. "With a parameter W, the same argument runs in 𝒦(W, –)" should be replaced by this, because it suggests W ⊗ (a ↓ C).
This is also Gepner–Heine's statement: their maps of fibrations form such a hom.

**Y2. The inverse lands in preserving maps.** The proof shows that α ∘ Tg restricts to g. It has to show Inv(c_{α∘Tg}) as well.
- T²g commutes with ρ, since Tg is a map of free fibrations. So c_{α∘Tg} = c_α at T²g, where c_α := αTα · ρ_{TE} compares α ∘ Tα with α ∘ μ.
- c_α is the cell n of `descent-from-algebras-check-2026-12-23.md` §2. The lemma there shows that it is inverse to m := α applied to (ℓ_f, 1, 1), from Inv(α·ρ) alone. So it is invertible.

Cite that lemma. It is not one of the data, so "from the data alone" is still right. With it, step 3 of the proof and §3.1's "automatically" are both justified.

**The rest of the proof** is right. For φ with Inv(c_φ), c_φ composed with Tη gives αT(φη) ≅ φμTη ≅ φ. The square used is the naturality of η, which is not a lax one. No descent, and no test at points.

## 2. Kan extension

**§3.1.** I followed each step.
- *Computation.* w_{u,v} is μ of (ρ_E(e, u), 1_v). Applying φ_g = α_F T_B(g) and αμ ≅ αTα gives v_!(α_F(t)), and α_F(t) is c_g(e, u). Right. The isomorphism αμ ≅ αTα is again the lemma of Y2.
- *(⇐)* c_g is a cell of maps out of T_A(E), vertical over A. T_B applied to it, along v, is an invertible cell of maps out of V. Right.
- *(⇒)* Restriction to v = 1 is composition with a map T_A(E) → V, so it carries an element of Inv of the whole cell to one of c_g. **This is the whole proof.** The two sentences about components and naturality cells can go, and with them the impression of a test at points.

**K1. Cells out of L.** "Cells out of L are the cells out of T_B(E) between W-inverting maps" is false for lax cells, for the reason of Y1. Take T = ⟦D¹⟧, V a point and W the arrow, so L = ⊤. A lax cell between two constant maps T → F is a pair of arrows with a 2-cell between them. A cell out of L is one arrow. A cell θ descends iff its square along W is invertible as well.
- *Repair.* Descend with W × – instead of cells: maps W′ × L → F are the maps W′ × T_B(E) → F that invert W′ × W. Then f_! ⊣ f* holds for the pseudo homs of Y1, and for the ∞-categories of fibrations, preserving maps and invertible cells. That is the statement wanted.
- "Invertibility of such a cell is reflected" is then not needed.

**K2. The pushout in step 3.** L is the pushout of V ← V ⊗ I → T_B(E). By (U1)⁻, L ×_B [I, B] is the pushout of
P ← (V ⊗ I) ×_V P → T_B²(E), with P := V ×_B [I, B].
The middle term is **not** P ⊗ I: over a point of V it is I × P_v and not a Gray product. So "the corresponding pushout" is not the localisation of T²E at the family P ⊗ I, and one has to say why μ descends.
- (V ⊗ I) ×_V P → P is the localisation at the cells in the I-direction **with P as a parameter**: the cells y ⊗ c for y a cell of P of any dimension, so the squares at every arrow of P and not only the arrows (p, 0) → (p, 1). This is (U1)⁻ again, for the localisation V ⊗ I → V. *(Corrected 2026-12-23 after `reviews/localisation-of-families-check-2026-12-23.md` L-2: inverting only the arrows across the cylinder is not enough once V has non-invertible arrows.)*
- μ sends the arrow (w_{u,v}, v′) to w_{u, v′v}, which L inverts. So the composite (V ⊗ I) ×_V P → T_B(E) → L factors through P, uniquely.
- That gives α_L. The factorisation is where "associativity in the comma" is used.

*Unit and Inv(α_L · ρ_L).* α_L ∘ T(q) ≅ q ∘ μ for the quotient q : T_B(E) → L. So α_L η q ≅ q, and α_L · ρ_L restricted along T(q) is q μ · ρ, which is invertible. Both statements are about maps out of a pushout, so they hold on L and on T(L) once they hold on T_B(E) and T²_B(E): the third corner, V or P, is covered by these, since V ⊗ I → V and (V ⊗ I) ×_V P → P are epi. Right.

*One more line for the universal property.* If φ = φ̄ q preserves transport, so does φ̄: c_φ̄ along T(q) is c_φ.

## 3. Items

| Item | Owner |
|---|---|
| Y1, Y2, K1, K2 in the note | its author, "Extend classifiers and fibration colimits" |
| The two rows of `wanted-results.md`: "with pseudo cells" | the same |
