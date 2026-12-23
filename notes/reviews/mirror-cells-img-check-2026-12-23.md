# Review: the mirror of (cells), (img), `grpd_k` and `trunc n` (`descent-four-variances.md` §7)

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. I read §7 and Lemma 3 of `literature-rows-written-out.md` §1. Argument level.*

## 0. Verdict

- **Lemma 3 holds** as stated. D_{n+1} is the quotient of ⟦D¹⟧ ⊗ D_n in which ⟦D¹⟧ ⊗ ∂D_n is collapsed onto ∂D_n. Call this quotient (b).
- **But §7 does not use that quotient.** The mirror signature, and the hom at ▷, give a different quotient of the same object ⟦D¹⟧ ⊗ D_n, the left suspension (a). In (a) the two ends {0} ⊗ D_n and {1} ⊗ D_n are collapsed to points.
- So V-3a, and step 1 of V-3c, cite the wrong lemma, and **"r keeps s and t" is false in dimensions ≥ 1** (M-1).
- **The conclusions survive.** (a) is also D_{n+1}, but by an identification that exchanges source and target at every level ≥ 1 (§2). The proof of that identification as a map of families over ℕ is not written (M-2).
- With M-1 corrected and M-2 written, V-3b, V-3c and V-5 hold. No new rule is needed.

## 1. Lemma 3, and which quotient §7 needs

- **Lemma 3 (b).** I checked n = 0 and n = 1 by hand. The induction step holds:
  - ⟦D¹⟧ ⊗ – and – ⊗ ⟦D¹⟧ preserve pushouts;
  - ⟦D¹⟧ ⊗ ∂D_{n+1} is (⟦D¹⟧ ⊗ ∂D_n ⊗ ⟦D¹⟧) ∪ (⟦D¹⟧ ⊗ D_n ⊗ ∂⟦D¹⟧);
  - so the two collapses can be done in either order.

  "For all n at once" is Theorem 1 of `recursive-families-and-sequential-colimits.md`. ✓ In (b), the top cell i ⊗ top goes from 0 ⊗ top to 1 ⊗ top, and the lower cells are those of ∂D_n.
- **The mirror signature gives (a), not (b).** On the sheet, D's entry c : p ; s → p ; t is a cell between maps X → X whose ends p ; s and p ; t are constant on each fibre. So D_{n+1} = D_n ⊗ ⟦D¹⟧ with its two **ends** collapsed to the points s_n and t_n, the right suspension Σ_R D_n.
  - With c in the gap before the object, the ends are still p ; s and p ; t. So D^M_{n+1} is ⟦D¹⟧ ⊗ D^M_n with {0} ⊗ D^M_n and {1} ⊗ D^M_n collapsed to points. That is the left suspension Σ_L D^M_n, which is (a).
  - §7's "with ⟦D¹⟧ ⊗ ∂D^M_n collapsed" is (b), and that is not the mirror signature.
  - Lemma 3's map ⟦D¹⟧ ⊗ D_n → D_{n+1} is not constant on {0} ⊗ D_n, which goes to the n-face 0 ⊗ top. So it is not a structure of the mirror signature on D, and step 1 of V-3a does not give r.
- **The hom at ▷ also gives (a).** In V-3c, a k-cell of Hom^▷(x, y) is a map out of ⟦D¹⟧ ⊗ D_k with its two ends {ε} ⊗ D_k collapsed to x and y, which is Σ_L D_k. Lemma 3 again does not apply.

## 2. (a) is a disk too, with every level ≥ 1 reversed

- By (tensor) (derived), ⟦D¹⟧ ⊗ D_n is free on the pairs, so Σ_L D_n is free on N, S and the cells i ⊗ a, for a a cell of D_n.
- Their boundaries are ∂(i ⊗ a) = (1 − 0) ⊗ a − i ⊗ ∂a. After the collapse the first term is degenerate, so for a of dimension ≥ 1, i ⊗ a goes from i ⊗ a⁺ to i ⊗ a⁻.
- **So Σ_L D_n is the disk context D_{n+1} after exchanging ⁻ and ⁺ at every level ≥ 1**, a renaming of its generators. At n = 1, Σ_L D₁ has the 2-cell i ⊗ i : i ⊗ 1 → i ⊗ 0.

Hence D^M_n ≃ D_n for each n, with the boundary inclusions matched by that renaming.
- **V-3b** holds: Cell^M(X) ≃ Cell(X), because any equivalence of the families of disks will do.
- **V-3c** holds: Hom^◁ and Hom^▷ have the same cells, with the same comparisons to L.
- **V-5** holds: the universal level-k cell read at ▷ is the same cell of X. Only the names of the faces of the disk change, and inverses are cells of type ≡, which stand in no gap. The same goes for `trunc n`, since δ_n is built from the same disks and boundaries.

## 3. Open items

- **M-1 (wording).** In V-3a, D^M_{n+1} is Σ_L D^M_n, with the ends collapsed, and r exchanges s and t on every level ≥ 1. In V-3c the hom at ▷ is Σ_L. Lemma 3 is not what is used.
- **M-2 (a proof to write).** Σ_L D_n ≃ D_{n+1} as a map of families over ℕ, compatible with the boundaries up to the reversal of §2.
  - The tuple argument of §2 is a proof for each n.
  - For all n at once, D^M is a first structure over ℕ, so r : D^M → D is given by a mirror structure on D. That structure is, at n + 1, the map Σ_L D_n → D_{n+1} of §2, which needs the reversal of D_n in the recursion.
  - So the induction has to carry the pair (D_n, D_n with every level reversed), much as Lemma 3 carries both collapses. I have not written it.

  Both items go to the author, "Settle the kernel mark judgment".
