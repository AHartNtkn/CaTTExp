# Check: Fib(X) as a left adjoint of η (`fib-as-adjunction.md`, repaired form, sheet §7)

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. Under review are the entries (E, p, α, o, u, v, i₁ : Inv(u ▹ η), i₂ : Inv(α ▹ u)), §1, and §3 (lax idempotence). The verdict goes to "Make the kernel uniform in CaTT style" and to the coordinator.*

## Verdict

**Not yet right. Three findings, and a repair that keeps the good idea (u as an entry).**

| Question | Answer |
|---|---|
| A property in every dimension? | **No.** Over X = ΣM there is a second u that is not joined to the canonical one (F1) |
| The same fibrations as before? | The derivation "so α ⊣ η, a lali" is wrong, because u is lax (F2). The identity of X satisfies the entries (good), but it is not a lali. "Same notion" therefore cannot rest on Kock's theorem |
| Is the lax comma lax idempotent? | **No, in the sense Kock's theorem needs.** The KZ adjunction μ ⊣ η_T fails already in 2-Cat (`cocart-as-comma-algebras.md` §2.2). And κ is a square term of the same kind as min (F3) |
| Maps and descent? | They carry over once N3 holds. N3's proof used the specific form of ρ, and with an arbitrary u it does not go through. The repair restores it |

## F1. Not a property

Take X := ΣM, the 2-category with one object whose hom is the monoidal category M with
- objects 1 and x, where x ⊗ x = x;
- Hom(x, x) = {id, z}, where z is an idempotent, z ⊗ anything = z, and Hom(1, 1) = {id}.

Let γ be the monoidal endo-transformation of id_M with γ_1 = id and γ_x = z. It is natural, and monoidal since z ⊗ z = z.

Let p = 1_X, so T E = [I, X], α = cod, and η = const. There are two choices of u:
- u⁰_f := (f, 1, id) : f → 1, the canonical unit, which is the connection square;
- u^γ_f := (f, 1, γ_f).

Here u^γ is a lax transformation. Its naturality cell at a 1-cell (w₀, w₁, φ) of [I, X] is σ₀ := (γ_{f′} ⊗ w₀) ∘ φ, and the compatibility holds because every non-identity cell of M is z, which is idempotent. Both choices satisfy the entries:
- v, since the cod-component is 1;
- i₁, since u at η = 1_∗ has filler γ_1 = id;
- i₂, since α ▹ u is the cod-component, which is 1.

They are not joined. An invertible cell u^γ ⇛ u⁰ needs, at x, an invertible σ ∈ {id, z} with σ γ_x = id. That forces γ_x = id, a contradiction. So Fib(ΣM) over (1, 1) has at least two non-equivalent elements.

*Why.* The entries constrain u only at η-objects (i₁) and after α (i₂). The comma component of u at a general (e, f) is free in the lax direction.

## F2. The triangles give a lax adjunction, not an adjunction

- In the kernel a cell u : 1 ⇒ η α between maps is a map T E ⊗ I → T E, so its naturality squares are directed.
- The usual derivation of the hom equivalence from the triangles uses naturality of u at the arrow g : t → η e, and here that is a non-invertible 2-cell.
- So τ₁, τ₂ (derived as in §0.2, which is correct) give a *lax* adjunction: the transposition is a reflection of hom-categories. This is exactly §2.2 of `cocart-as-comma-algebras.md`. For p = 1_X the entries hold with u⁰, yet the coslice {w, φ : f ⇒ w} is not equivalent to a point.
- Consequences:
  - item 3 of §0 ("same notion, by Kock") and the "lali" reading are not justified at ω;
  - Riehl–Verity's lali characterisation is an (∞,1) statement, where 2-cells of X are invertible.
  - The *entries* can still define the right notion, but by another argument (the repair).

## F3. §3: κ is a square, and lax idempotence fails

- The component of κ at (e, f) contains the T E-arrow (e, 1_{pe}) → (e, f). That is (1_e, f, f ∘ 1 ⇒ f), a 1-cell of [I, X] from 1 to f, so a map I ⊗ I → X with an identity side.
  - Naturally in f, such a map is ev ∘ ([I, X] ⊗ m) for a map m : I ⊗ I → I with that boundary (Yoneda for the cotensor). So m is a connection.
  - So κ needs a square term built from its boundary and filler, which is what min needs. "No connection is used" is not right: building a square from its edges and filler is the shape-pair row, the same open input.
- The same holds for the instances:
  - u for p = 1_X is the connection square;
  - u for the free fibration T Y, ((y, f), g) → ((y, g f), 1), is a square with a composition filler, which is the fold I ⊗ I → [2].
- So the new form removes min from the *definition* but not from the *examples*. Unless squares can be built from their boundaries, the identity is not provably a fibration under either form.
- *KZ laws.* Even granting κ, μ ⊣ η_T with unit κ fails at ω for the same reason as F2 (`cocart-as-comma-algebras.md` §2.2: "the KZ cell δ exists … only the triangle that would make ρ a unit fails"). So T is lax idempotent only in the lax sense, and Kock's theorem does not apply.

## Repair

Keep u as an entry, which avoids ρ in the definition. Replace i₁ and i₂ with two conditions that pin u down:
```
Fib(X) :=  E, p, α, o,  u : 1_{TE} ⇒ η ∘ α,  v  (u vertical over X),
           j₀ : Inv(the comma component of u)          -- u at (e, f) lies over f, pseudo
           j  : Inv(P_u)                               -- N3 as the definition
```
P_u : Hom_E(α t, e″) → Hom_E(e, e″) ×^≡_{Hom_X(pe, pe″)} Hom_X(x, pe″), v ↦ (v ℓ_t, pv, c), with ℓ_t := pr_E u_t. It is a map of objects over T E × E, and these hom objects are limits, as in Fib(F, F′).

- *Property.* By j, ℓ_t is cocartesian over the **pseudo** pullback, so (α t, ℓ_t) is unique up to a contractible choice, by representability. By j₀ the comma component is invertible, so u_t ≅ (ℓ_t, 1, ≡). F1's u^γ is excluded, since γ_x is not invertible.
- *Derived:* a, the inverse of ℓ at f = 1, from cocartesianness over an identity; t; i₁; (tr-lift), which is j itself; and (tr-comp) by pasting.
- *Same fibrations.*
  - Old ⇒ new: u := ρ, with j₀ from the connection's identity filler and j by N3.
  - New ⇒ old: a as derived, and Inv(α · u) by the argument of N3 Step 2 with u in place of ρ, since (v ℓ, pv, c) ≅ η v ∘ u. Old ρ is not needed as a datum.
- *Maps of fibrations:* Inv(c_h) with c_h := α′ · Th · u, as now. Equivalently, h preserves the ℓ's, by j for F′.
- *Descent:* the proofs use α, N3 and Inv(c_h). With j, N3 is an entry, so they carry over.
- *What stays open, under any form:* square terms from boundaries (min, the fold I ⊗ I → [2]). These are needed to exhibit u for 1_X, for T Y and for the comma projections. They belong to the shape-pair row's owner.

## Correction to F1, and a reading of the third version (03:15Z)

**F1's example is withdrawn.** u^γ is not lax natural, as "Decide whether the kernel needs marks" found. Take the arrow (w₀, w₁, φ) = (x, 1, id) : x → 1 of [I, X]. A naturality cell needs a cell α : x ⇒ x with α ∘ z = id, and Hom(x, x) = {id, z} has none. Which square fails depends on the orientation of lax cells, but with the project's orientation one does.
- F1's conclusion, that (u, v, i₁, i₂) is not a property, does not follow from F1 as written. That thread reports another example.
- The form is superseded in any case. In the third version F1's u^γ is also excluded by j₀, since its comma component at x is z (`fib-as-adjunction.md` §1(c)).
- *A non-example, for the record.* Twisting u by an invertible automorphism g of 1_E over X gives a second unit. That one *is* joined to u, by the invertible cell k := g ▹ α : α ⇒ α. Any counterexample has to be non-invertible where i₁ and i₂ do not look.

**The coordinator's counterexample (§1(b)) ✓.**
- At W = ⊤, P_u is the identity. At W = ⟦D¹⟧ over the arrow x, P_u sends a square ψ to ψ ∘ (b ⊗ z). So ψ = id and ψ = z have the same image, and j fails.
- More directly, at the generic point (below), P_u is precomposition with ℓ = u^γ on cells α ⇒ e″, and it is invertible iff u^γ is.

**What j asks of the σ_w.** The coordinator's guess is right in substance. Read it as follows.
- At W-points, j says that the square (ℓ_t, ℓ_{t′}, σ_w), as an arrow of [⟦Dᵏ⟧, E], is cocartesian over its image in [⟦Dᵏ⟧, X], in the pseudo-pullback sense of H′. Here p ∘ (ℓ ▹ w) is the comma's filler φ.
- It is not a condition on the cell σ_w alone. Over an identity, as in (b), it forces σ_w to be invertible.
- **What pins the σ_w is one instance: W := T E and t := 1.** *(Correction: that instance gives uniqueness only. It does not replace j, which is used at other t too: `reviews/fibrations-by-lifts-check-2026-12-23.md` B-1.)* There j says that ℓ : pr_E ⇒ α is cocartesian as a cell between maps T E → E, relative to p. The σ_w of every dimension are components of that one cell.

**§2: use the generic point.**
- The step "T E is the colimit of its cells" is not a kernel rule: there is no density. It is not needed.
- Given (α, ℓ) and (α′, ℓ′) with the same o, both satisfying j, note that H′ does not mention α. At W = T E and t = 1, P_u⁻¹(P_{u′}(1)) gives k : α ⇒ α′ with k ∘ ℓ ≅ ℓ′, and the same in the other direction.
- Inv of the map of objects P_u is injective on cells, so the two composites are ≅ 1. That is Yoneda in one step, and it fixes ℓ on lax arrows of every dimension.

**Nothing assumes the fibrations being defined.** H and H′ are limits of E, X and T E (the lax comma, the pseudo pullback), T E is a limit, and P_u is a (coh) term with the comma structure. ✓

**§1(a) ✓, at every W at once.** For p = 1_X, the leg (pr_E pr₁) ↓ pr₂ → (p pr_E pr₁) ↓ (p pr₂) is the identity. So H′ ≅ (cod pr₁) ↓ pr₂, and P_u is the identity up to the comma component f ; 1 ≡ f.
