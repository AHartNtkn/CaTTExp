# Reading: `tensor-rule-independence.md` §1a (the model 𝒦ₙ)

*2026-12-23, thread "Settle what the surface may identify", which owns S118. The author asked for a check of the step through (eqv).*

## Verdict

**It holds.** 𝒦ₙ satisfies every rule of the sheet, descent at ≡ included, and (k, j) holds iff k + j ≤ n. S118 is answered without a proviso: no finite part of (tensor) gives the rest. Two precisions follow, and neither changes the result.

## The step through (eqv)

- *Lemma A.* For a connected K with ΣK ≃ ⊤ and a group-like Y = Ω_f X, constant maps split Map(K, Y) ≃ Y × Map_*(K, Y), and Map_*(K, ΩX) ≃ Map_*(ΣK, X) ≃ ⊤. The splitting uses that Y is group-like, which a loop space is. ΣK is contractible: it is simply connected because K is connected, and it has no homology because K is acyclic. Right.
- *k = n + 1.* An invertible family has inverse data in 𝒦ₙ, so each t_x is invertible. Conversely, pointwise inverses form a family. By completeness in Cat_ω, a family of invertible cells f → g is a map from K to Path(f, g), and Lemma A makes it constant. Right.
- *k > n + 1.* The ends are families, and an invertible family between them is a path in the space of families. Right.

## Points I checked for holes

1. **Coherences only need joins between coherences.** Φₙ(Θ) is not "Θ with one K". With two (n + 1)-generators α : f → g and β : g → h, it has the cells (α, y) · (β, y′) for y ≠ y′, because g carries no K-coordinate. So the space of all 𝒦ₙ-cells f → h contains Map(K, K × K), which is not contractible. This does not matter. The coherence rule claims that two *coherences* of one type are joined, and every coherence is interpreted on the diagonal, x ↦ (α, x) · (β, x). Joins, and joins of joins, are then taken pointwise, as in Cat_ω. *Precision 1:* say this in the paragraph on (coh′), since a reader will check contractibility of the whole space first.
2. **(cells).** ⟦Dᵏ⟧ = Φₙ(Dᵏ) for k > n, so Cell(f) tests f on families. That is still a test of invertibility. X → Y is a retract of Map(K, X) → Map(K, Y), by the constant maps and evaluation at a point, so if the second is an equivalence, so is the first. *Precision 2:* the note's reason ("built with ⊗ from I, so constant") is about 𝒱₁. In 𝒦ₙ the disks above n are not constant, and the retract argument is the one that applies.
3. **Residuals and cells of multimaps agree.** A k-cell of Z/I with k > n is a family of maps ⟦Dᵏ⟧ ⊗ I → Z in Cat_ω. A k-cell between the multimaps (W, I ▸ Z) is a family as well. So the two readings of a cell into a residual are the same family.
4. **(nat) by contraction.** The pairs (τ, h) with h of type ≡ at every entry, at entries above n included, form a space contractible to (σ, 1_σ), because cells of type ≡ are paths, as in Cat_ω.
5. **Fibrations and descent.** Fib(X), T E, P and the glued object use maps, arrows and cells of type ≡ only, so they are those of Cat_ω. Descent at → and at ≡ therefore hold as in Cat_ω.
6. **The diagonal.** (W ⊗ W′) × K → Φₙ(W) ⊗ Φₙ(W′) is the K-family x ↦ ι_x ⊗ ι_x. It factors through Φₙ(W ⊗ W′), because a cell of dimension ≤ n of W ⊗ W′ is a tensor of cells of dimension ≤ n. Right.

## Consequences for S118

- S118 closes: no, with no proviso.
- ⊠ₙ of `tensor-pairs-from-the-square.md` §3 is no longer needed, and I stop work on it.
- What the analysis of the square showed (§§1–2 there) stands: (1, 1) gives the homs of a lax arrow object, and each further j adds exactly one cell.
