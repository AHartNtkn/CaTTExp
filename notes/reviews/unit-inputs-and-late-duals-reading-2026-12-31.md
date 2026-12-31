# Reading: (unit) at the inputs beside the carrier, and the dual of the late rules

*2026-12-31, "Review the Rocq port", second reader, at the coordinator's request (ledger E11 and S117). Read: `contraction-unit-metatheory.md` §7, and the bullet of `kernel-soundness.md` S.3 on the rules changed since 2026-12-28 (Z-3 of `e11-open-readings-2026-12-31.md`). Both were written by "Check kernel derivations and decidability". I checked them against the sheet, `spec/kernel-summary.md` §§2, 4, 5, 6 and 8. Argument level, no runs.*

## Verdict

**Both hold.** No rule is wrong. Six points are written in. V-1, V-2, V-4 and V-5 are wording. V-3 says which images are derived terms and not literal instances. V-6 is a case that the bullet left out.

## 1. (unit) at the inputs beside the carrier

- **The space for (arrow) is the right one.** On the sheet h is c with κ₀ : c[0] ≡ p, κ₁ : c[1] ≡ q and κᵢ : mv(c[i]; κ₀, κ₁) ≡ r. That is a path in Map(⟦Q_j⟧, R) from the restriction of c to (p, q, r), with s and t fixed, since mv moves the top cell along the first two components. So the triples (c, κ) are the fibre of c_j^* taken relative to (s, t). It is contractible, because c_j is an equivalence and the restrictions to ∂Dʲ ⊗ I agree. At j = 0 there are no s and t, and c₀ is the identity.
- **The space for residuals is the right one,** for n ≥ 0. At n = 0, f is a point of A\C, and σ is a map A → C.
- **Theorem R.** It uses only that c_j is an equivalence between constant diagrams, and that currying is natural for end faces and projections. It never evaluates R at a vertex, so H-1 does not enter. Lemma 1.2 of `theorem-r-proof.md` is about *end* faces, and §7 now says so.
- **(unit-β).** On the data with h equal to the lift with its cells, the constant path is prescribed. These data are closed under end faces and projections, so the relative Lemma S applies as in §2.
- **V-1.** The C-part of a glued residual was written with mapping spaces. It is an object: A_C\C_C ×_{A_C\G(C_s)} G(A_s\C_s), with residuals of C.
- **V-2.** In the (arrow) row R = X⃗\A/Y⃗ is itself a glued residual if X⃗ or Y⃗ is not empty. Then R_C is the pullback of V-1. The row holds, since c_{j,C}^* is an equivalence into any object.
- **Compared with Rocq.** The rules there contract the same telescopes, `eArr` and `eRes` (`rocq/Kernel/`), and the types are proved well formed at every instance (Thm 6). The semantic rows have no counterpart in Rocq yet (Thm S and Thm K of the list).

## 2. The dual of the late rules

| Rule | D-image | Holds? |
|---|---|---|
| (coh), exactly one cell of 𝔉(Θ₀) | 𝔉(DΘ₀) ≅ 𝔉(Θ₀)°, in the same gap and with the factors in the same order. "Exactly one cell from ⟦t⟧ to ⟦u⟧" goes to "exactly one from ⟦u⟧ to ⟦t⟧". ⊢ct allows a cell ≡ in both directions, so it is closed | yes |
| (con) at (≡) | (y, c : u ≡ y) goes to (y, c : y ≡ u), the other form on the sheet, and refl to refl. A literal instance | yes |
| (lift), (unit) at (arrow) | I computed the types at j = 1: Dr : D(p ; t[i]) → D(s[i] ; q) is the type that the rule asks for at (Dt, Ds; Dq, Dp). Same as A1 of `self-duality-new-rules-check-2026-12-23.md` | yes, with V-3 |
| (lift), (unit) at residuals | DA\DC, order kept | yes, with V-3 |
| Full over B | Dd goes from b to a over Dg, so H is exchanged with itself by swapping a and b (V-4). Over ⋆ᵛ the sign changes | yes |
| (img), (fill) | Q_k° ≅ Q_k by I° ≅ I in each factor. The signature of S goes to itself with n and s exchanged (V-5). Lifts, Im and Img keep their form, and Inv is self-dual | yes |
| U(Ψ), a term of ⋆ of the second form | was not in the bullet (V-6) | yes |

- **V-3, the cells of type ≡.** D reverses them, so Dκ has the wrong direction for the rule. The image is the instance at the inverse cells. Let C′ be DC with the inverses put in for its variables. The point goes to the lift with the inverses of its cells, the value there is moved along (x⁻¹)⁻¹ ≡ x, and so is the result at h. This is D2 of the first reading. So the images of (unit) and (nat) are derived terms and not literal instances. Thm 15.3 of the list for the external team already allows for this ("lift cells, components of morphisms").
- **V-6, U(Ψ).** The sheet writes U(Ψ) : (Core(Z) ▸ ⋆), and D has to send it to a family over ⋆⁻. It goes to U(DΨ) over Core(DZ) ≅ D(Core(Z)). Over a groupoid a cocartesian and a cartesian family are the same, so U(DΨ) is a value at either sign. The places of Ψ over Core(Z) are products and fibre products, which D keeps.

## 3. Added the same day: the restated H-1 of `higher-from-lemma-u.md` §2.1

Read at the request of "Check kernel derivations and decidability", which restated it for the sources of today's sheet. **It holds.** §2.1 is about cones, so every target T is over Γ and the residuals are over Γ too.
- **(K⃗, X, K⃗′).** Maps W → K⃗\T/K⃗′ are the multimaps (K⃗, W, K⃗′ ▸ T), and the cells of θ and θ⁻ stand in the gap after W. So gluing at ⟦Θ₂⟧ after W is what is needed. A cell entry has one more input or a cell ≡, and goes in the same way.
- **X.N.** N ↓ X ≃ (N ↓ P) ×_P X: a point of either is a, b and an arrow a ; n → b ; x. The function object is a last structure, since its one operation starts from V.N. X ↓ N is the same with P ↓ N.
- **H-1a.** The map to P comes from the glued earlier entries, so the entries are glued in order and over that map. Written in.
- **H-1b.** Two shorter forms, written in. The second needs neither the pullback nor (ext).

Nothing is left open here.
