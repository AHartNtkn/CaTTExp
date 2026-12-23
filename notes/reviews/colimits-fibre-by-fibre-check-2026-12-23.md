# Check: `lost-results-still-wanted.md` §§1–3 (initial models of (∞,k)-categories, colimits fibre by fibre, lists and trees)

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. It reads Lemma 1, Propositions B and B′ and the pointwise Kan corollary.*

## Verdict

**All four results hold, with no new rule.** Their inputs are the fibration data, (U1)⁻ at full marking (iterated (U1), by U-4 of `reviews/u1-and-effective-quotients-check-2026-12-23.md`), and step K2 of the Yoneda/Kan check. (C2) is not used. Six precisions follow (C-1 to C-6). None of them changes a statement.

## Lemma 1 ✓

- ζ is built like ρ, with component (ℓ_u, 1_k). It lies in Q(E) because p ℓ_u ≡ u by o and t (R1 of the α-lift check).
- Ri ≡ 1 by a, and Rζ is invertible by Inv(α·ρ). The two assignments are inverse.
- **C-1.** The lemma is an equivalence of the maps with their ≡-cells, that is, of the cores of the map objects. That is all Proposition B uses, and it is the sense in which a pseudo colimit has its universal property. Say so in the statement of B.2.

## Proposition B ✓

- Q(P) → P is cartesian, as the base change of the domain projection C ↓ c → C. So (U1)⁻ applies, and at full marking it is iterated (U1). The cartesian variance of descent is needed for this (H6 of `reviews/homs-of-glued-objects-check-2026-12-23.md`).
- **C-2.** "The unit and associativity cells are glued in the same way." The repaired data has no associativity cell. The cells to glue are a, o and t.
- **C-3.** "The object of invertible cells is monic in the object of cells" is not the reason why Inv(α_P·ρ_P) holds on P. The reason is the universal property of the colimit on cells. A cell between maps out of colim_v T(E_v) is a compatible family of cells, and a family of that kind is invertible iff its components are, by the rule for families of the limit of homs (R2 of the α-lift check), not by a test at points. The same reason gives the last claim of part 1 and the "iff" of part 2.
- **C-4.** In part 2, add one line: R commutes with the cocone maps, R_P ∘ Q(h_v) ≅ h_v ∘ R_v, via the invertible c_{h_v}. That is what makes compatible families of maps c*E_v → Z correspond to compatible families of ζ-inverting maps on the Q(E_v).

## Proposition B′ ✓

- The pullbacks are right. Since w is vertical, (V ⊗ I) ×_L Q(L) = (V ⊗ I) ×_V (V ×_C (C ↓ c)), and K2 makes its map to V ×_C (C ↓ c) the localisation in the I-direction.
- So maps out of Q(L) are maps out of Q(E) that invert the arrows (w_z, 1_k, u). Then α descends at c = 1, and Lemma 1 for L and for E gives the formula. R(w_z, u) = u_! w_z ✓.
- **C-5.** "If not, add them to the family." The enlarged family is w′ := α ∘ (w × u) on V ×_C [I, C], with the [I, C] component constant along I. It is closed under transport up to invertible cells, by (tr-comp): u′_!(u_! w_z) ≅ (u′u)_! w_z.

## Corollary (pointwise Kan) ✓

- The fibre of T_B(E) at b is E ×_B (B ↓ b) = E ×_A (f ↓ b). W is vertical over B, since its B-part is 1_b. It is closed under transport, w_{u,v} ↦ w_{u,v′v}. So B′ applies with c = b.
- **C-6.** The last sentence, "this is the colimit over f ↓ b of the fibres of E", is a *definition* when f ↓ b is an arbitrary object. Without a universe there is no diagram of fibres to take a colimit of, the same point as for a variable base in `universality-new-kernel.md` §5. It is a *theorem* when f ↓ b is a finite index context: then the total object is the Gray lax colimit with its mixed cells inverted ((U-lax), §5 there), and inverting the transport arrows on top of that gives the pseudo colimit. Say which reading is meant.

## Proposition A (§1) ✓, with two precisions

- Steps 1, 2, 4 and 5 are right. Step 5 uses initiality twice: once for s, and once for ι s ≡ 1, since ι s is a map of models μΔ → μΔ.
- **A-1 (the side of the groupoid in step 3).** A cell entry with source S is a map S ⊗ ⟦Dʲ⟧ → X, with the context on the left (R4 of the α-lift check). So step 3 needs S ⊗ ⟦Dʲ⟧ ≃ S × ⟦Dʲ⟧ with the groupoid on the **left**. `groupoid-on-the-right.md` Theorem C gives the groupoid on the right. The left form is the position of Lemma A1, which is still open (E32). The statement is true in Cat_ω: a mixed cell s ⊗ d with s invertible has the inverse s⁻¹ ⊗ d, up to whiskering. So either cite a proof of the left form, or note that Proposition A for k ≥ 1 rests on it. *Update:* the left form is Theorem C′ of `groupoid-on-the-left.md`, from the datum, conj and (C1′) alone (unchecked). At k = 0, with no cells of type →, nothing is needed.
- **A-2 (Core_k).** Name where Core_k and its universal property are defined: monic, and every map from an (∞,k)-category factors through it uniquely. Also name the fact that finite limits of (∞,k)-categories are (∞,k)-categories, which step 2 uses.

## Proposition C (§3) ✓, with three precisions

- **C-a.** Step 2 uses that Core preserves finite coproducts. Core is a right adjoint, so it preserves limits, but coproducts need a separate argument: a map from a groupoid into A ⊔ B splits, by (U1) over 2, which is the coproduct row of `universality-new-kernel.md` §4. Cite it.
- **C-b.** "Both J and Core(X) are fixed points of the functor F" uses Lambek's lemma for μF, X ≃ F(X), from initiality. Name it.
- **C-c.** Step 3 uses (gen), through (FULL-uni) of `full-by-image.md` §3. Its status is therefore that of (gen). With (cells) in the spec, (gen) is derived (`gen-from-cells.md` §0), so the proposition needs no extra rule.
- The infinite-branching and several-sorts extensions are right as sketched. Core([G, X]) ≃ [G, Core X] for a groupoid G uses that |W| × G is a groupoid.

## Summary of the three

| Result | Verdict | Inputs to name |
|---|---|---|
| A | holds | for k ≥ 1, the groupoid-on-the-left form of Theorem C (Lemma A1's position, open); Core_k |
| B, B′, Kan | holds | (U1)⁻ at full marking, cartesian descent (H6), K2; C-1 to C-6 |
| C | holds | (U1) over 2 for Core of coproducts; Lambek; (gen), which (cells) gives |
