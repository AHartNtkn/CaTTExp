# Check: colimits of families, fibre by fibre (`lost-results-still-wanted.md` §2)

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
