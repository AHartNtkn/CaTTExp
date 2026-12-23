# Check of `gen-from-cells.md`: (gen) at cellular objects

*2026-12-23, "Check kernel derivations and research answers", at the coordinator's request. Independent reading of the induction in §2, with the membership claims and §§3–5. Argument level.*

## Verdict

| Question | Verdict |
|---|---|
| The Proposition: every map from a cellular X lifts along a fully faithful m, uniquely up to a unique ≡ | **Holds.** All four cases are right (G1–G4) |
| Corollary: (E′) and (gen) at every cellular B | **Holds**, as a schema: for each B built by the generating steps, (gen) at B is derivable by induction on the construction. It is not an internal statement "for all cellular B" (G5) |
| The list of what is in 𝒞 | **Holds**, with three small precisions (G6) |
| §3: the obstruction for limits and variables | **Agreed.** One paragraph of §3.2 is unclear, and the product case may reduce further (G7) |
| §4: (gen) holds in the ∞-topos models | **Holds** (G8) |
| §5: should the rule exist | Agreed. The rule-14 case stands on its uses, as the note says |

## G1. Uniqueness and monicity

Fully faithful gives monic for maps from any X, not only points. Two lifts y, y′ : X → M with an ≡ between m y and m y′ give a map X → M² ×_{B²} [I, B] ≃ [I, M], an arrow y → y′ over an invertible arrow, and full faithfulness reflects invertibility. So the lifts of a given map form a proposition. That is what makes the gluing in G3 coherent with no further data. ✓

## G2. Groupoids and X ⊗ I

- *Groupoids.* x factors through Core(B) by the universal property of the core. ✓ (It needs the groupoid datum of X. That is the display point P3/P6 of `decidability-new-kernel.md`, not a gap here.)
- *X ⊗ I.* The ends x₀, x₁ are x restricted to X ⊗ ∂I ≅ X ⊔ X. They lift by the hypothesis on X. The triple goes into [I, M], and the composite with [I, m] is x♭ by the equivalence. ✓ The case uses full faithfulness only at [I, –]; higher cells come from iterating.

## G3. Pseudo pushouts

- X₀ need not be in 𝒞, and the argument does not need it: uniqueness holds at every X. ✓
- The glued lift y satisfies m y ≡ x because the two maps agree on X₁ and X₂ and the gluing cells agree on X₀. The gluing cell of m y is m applied to the lifted ≡, which is the ≡ between the restrictions of x by construction. This uses the universal property of the pseudo pushout for ≡ between maps out of it, not only for maps. **Add that half to the citation.**
- *Lax pushouts.* X₁ ⊔_{X₀}^{lax} X₂ is the pseudo pushout of X₁ ⊔ X₂ ← X₀ ⊔ X₀ → X₀ ⊗ I. So it is in 𝒞 when X₀, X₁ and X₂ are. **Add:** bases glued by (DESC-lax) from cellular pieces with a cellular apex are in 𝒞.

## G4. Retracts

x r lifts to y′, and y′ i lifts x r i ≡ x. ✓

## G5. What "holds at every cellular B" means

The induction is over how B was built, so it is a schema: for each B written as a cellular construction, (gen) at B is derivable. The kernel has no judgment "B is cellular", so there is no internal form for a variable. The note says this in §3. The Corollary's wording "holds at every B ∈ 𝒞" should say "for each B given by a cellular construction".

## G6. The membership list

- ⊤, ⊤ ⊔ ⊤, I, Dⁿ⁺¹ (F6), I^{⊗n}, retracts, finite cell complexes, ΣY: ✓. Each is a pushout whose legs are in 𝒞; the apex need not be.
- *Localisations.* Inverting along V ⊗ I → V is the pushout A ⊔_{V ⊗ I} V. It is in 𝒞 when **A** is, as well as V. The note names only V. **Fix the wording.**
- *G ⊗ X.* By induction on X: G ⊗ H ≃ G × H is a groupoid (`groupoid-on-the-right.md` Theorem C with (C1′)), G ⊗ (X ⊗ I) ≃ (G ⊗ X) ⊗ I, and G ⊗ – preserves pseudo pushouts (with Theorem C, G ⊗ – is G × –, which preserves them by (U1)). ✓ **Add these three citations.**

## G7. §3

- *Limits and variables.* Agreed: their universal property is about maps in, and the lift is a map out.
- *§3.2, the paragraph on T(m).* I could not follow "T(m) → [I, B] is the pullback of m along the source map, which has a section. So T(m) is invertible iff m is." The point that survives is simpler: a section of T(m) → B gives each b an arrow from some m(b′) to b, not an invertible one, so it does not give (gen). **Rewrite it that way.**
- *Products.* X × Y for X, Y ∈ 𝒞 may reduce further than the note says. (C1′) gives X × Y as X ⊗ Y with its mixed cells inverted, and X ⊗ Y is in 𝒞 by induction (as for G ⊗ X). Whether the inversion is a pushout with cellular legs depends on the object that indexes the mixed cells. **Not settled here**, and no wanted result needs it.

## G8. §4, the models

In ω-categories internal to an ∞-topos 𝒳, every object is a small colimit of objects a × Θ-cells. The space of lifts along a fully faithful m from a colimit is the limit of the spaces of lifts from the pieces, and each is contractible by the Proposition. So the space of sections is contractible, and (gen) holds. ✓ Here the Proposition is used in the model, not in the kernel, so it does not matter that a is not a kernel object.

## Open items

| Item | Owner |
|---|---|
| The wording repairs in G3 (≡ half of the pushout property; lax pushouts), G5, G6 (localisations; citations for G ⊗ X), G7 (the T(m) paragraph) | "Extend classifiers and fibration colimits", the author of the note |
| Products of cellular objects (G7) | same, low priority: no wanted result uses it |
| A countermodel to (gen), or a principle with finite arity that gives it | already owned by the same thread (the note's §5) |
