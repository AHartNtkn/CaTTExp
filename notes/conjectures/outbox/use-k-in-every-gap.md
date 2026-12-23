# Lax function objects into (∞,n)-categories, from a short list of axioms

## Background

Work in a directed type theory for (∞,ω)-categories in which everything below is a rule or a theorem. There are no universes, no strictness beyond CaTT's, and no rules besides the ones listed. The intended model is the (∞,1)-category Cat_ω of (∞,ω)-categories with Campion's Gray tensor ⊗ (arXiv:2311.00205).

*Objects and multimaps.* A multimap (X₁, …, Xₙ ▸ C) is a map X₁ ⊗ … ⊗ Xₙ → C. Cells between multimaps of every dimension are available, and they can stand in any gap between inputs. Both residuals exist. A\C has as W-points the multimaps (A, W ▸ C), and C/A has as W-points the multimaps (W, A ▸ C). ⟦Dʲ⟧ is the free j-disk, I := ⟦D¹⟧, and [K, Z] := Z/K.

*The datum grpd_k.* C has `grpd_k` (k ≥ 1) if σ : [D^{k−1}, C] → [Dᵏ, C], a (k−1)-cell ↦ its identity, is invertible. Equivalently, for a generic W, every k-cell (W, Dᵏ ▸ C) is invertible, with the disk in the **last** slot. Relative form, for q : H → B: the comparison [D^{k−1}, H] → [Dᵏ, H] ×_{[Dᵏ, B]} [D^{k−1}, B] is invertible. That is, k-cells of H over degenerate cells of B are degenerate.

*Rules available.*
1. **Cells detect equivalences.** Let D → ℕ be the family of all disks and Cell(X) := Core([D, X]) over ℕ. If Cell(f) is invertible over ℕ, so is f. (ℕ is internal, so this is one statement over ℕ, not one for each n.)
2. **The free arrow as an input.** A j-cell between multimaps with an input I is its two ends and the cell between them. From this: ⟦Dᵃ⟧ ⊗ ⟦Dᵇ⟧ is free on the Steiner polygraph of pairs of cells.
3. **Gray products against groupoids.** For a groupoid V, V ⊗ W ≃ V × W ≃ W ⊗ V.
4. **(prod) at n = 2.** A ⊗ W → A × W is the localisation at the mixed cells a ⊗ w.
5. **Descent** for families over colimits, and full images, both of which hold in the model.

*Derived, with proofs.*
- **Lemma F.** For f : Z → Z′, write C(–) for the core and R(Z) := C(Z)² ×_{Z²} [I, Z]. If C(f) is invertible and R(Z) → C(Z)² ×_{C(Z′)²} R(Z′) is invertible, then f is invertible. *(Proof: rule 1, since a V-family of (n+1)-disks is a V-family of n-disks in R(Z).)*
- **Lemma G.** Let k ≥ 2. Then Z has `grpd_k` iff R(Z) has `grpd_{k−1}`.
- **Theorem 11.** If C has `grpd_2`, then A\ᵐC → A\C is invertible, where A\ᵐC has the W-points A × W → C. *(Proof: on cores by rule 3. On V-families of arrows, the mixed cells of A against I are top cells of (V, A/I, I ⊗ I ▸ C), in the last slot, so they are invertible, and rule 4 applies. The homs are groupoids, so this suffices.)*
- **Corollary 12.** If C has `grpd_2`, then for every X, Y and j ≥ 2, the top cell of a multimap (X, Dʲ, Y ▸ C) is invertible in its gap. *(Proof: move the disk to the last slot by Theorem 11, used twice.)*
- **Reduction.** For every k the statement below at k follows from its relative form at k − 1, applied to q = (ends) : C/I → C × C, which has the relative `grpd_{k−1}` datum. The proof is Lemma F applied to D^{k−1}\C → Dᵏ\C, with [I, Dʲ\C] ≅ Dʲ\(C/I).

## Statement

> **Conjecture.** For every k ≥ 1 and every q : H → B with the relative `grpd_k` datum, and every object Y, the map q/Y : H/Y → B/Y has the relative `grpd_k` datum. Equivalently, a k-cell of H with inputs on both sides, (X, Dᵏ, Y ▸ H), lying over a degenerate cell of B, is degenerate.

At B = ⊤: if C is an (∞,k−1)-category, then so is the lax function object C/Y.

## What is known

- The conjecture is true in Cat_ω. Cells of C/Y are given by components and lax squares in C, and these have dimension ≥ k.
- At B = ⊤ and k ≤ 2 it is derived: Corollary B (k = 1) and Corollary 12 (k = 2).
- By the Reduction, the absolute case at every k follows from the relative case at k = 2.
- **Where the obvious proof stops.** Relative Theorem 11 asks whether A\ᵐH → A\H ×_{A\B} A\ᵐB is invertible. The cores and the V-families of arrows go through as before. The last step used that the homs of C are groupoids, which fails relatively. Replacing it by Lemma F needs arrows at a generic W, (A, W, I ▸ H). There the mixed cells of A against I have W between them, which is not a shape, so the datum does not apply.

## Questions

1. Prove the Conjecture for every k and every q, using only the rules and derived results above. If this is easier, prove the relative form of Theorem 11 or of Corollary 12 (k = 2), which suffices by the Reduction.
2. If it does not follow, give a model of rules 1–5 in which it fails, and say which additional statement, as small as possible, would make it derivable.

## Why it matters

The Conjecture is the statement that both function objects into an (∞,n)-category are (∞,n)-categories. A type theory that cannot derive it makes the user choose between them. Two standard results need it, one of them the classification of lax twisted field theories by lax arrows, C/I.
