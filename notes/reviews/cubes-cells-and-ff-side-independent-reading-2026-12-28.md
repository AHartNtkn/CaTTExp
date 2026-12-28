# Independent reading of (cells) and (ff-side) in `cubes-in-place-of-disks.md`

*2026-12-28, ledger E11 and the external specification's F11. Thread "Prove the whole kernel sound". I did not write `cubes-in-place-of-disks.md` or its first reading (`reviews/cubes-in-place-of-disks-check-2026-12-23.md`). I wrote the soundness and derivation of (fill) (`reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md`), so the step "(cubes) from (fill)" of the specification's Thm 30 is not read independently here. I read Proposition 2, Proposition 3, Theorem 4 ((cubes) ⟹ (cells)), Theorem 6 ((cells) at both sides), Theorem 7 ((ff-side)) and Corollary 8, step by step, without looking at the first reading until I had finished.*

## Verdict

**(cells) and (ff-side) hold**, with C-1 to C-4 of the first reading, which are already in the note. I found nothing new to repair. For the specification: Thm 30's clauses "(cells), in both gaps, and (ff-side)" are true as written, given (cubes).

## Checks

- **Proposition 3.** Σ_R V ⊗ I is V ⊗ I_x ⊗ I_y with V ⊗ ∂I_x ⊗ I_y collapsed. V ⊗ – preserves the decomposition of I_x ⊗ I_y into two paths of two arrows and a disk attached along the composites. Path (i_x ⊗ 0, 1 ⊗ i_y) becomes Σ_R V ∨ I, because 1 ⊗ i_y lies over x = 1, where V is collapsed. The other path becomes I ∨ Σ_R V. Write the disk as Σ_R I, with its 1-cell direction I′. Then V ⊗ Σ_R I is V ⊗ I ⊗ I′ with V ⊗ I ⊗ ∂I′ collapsed onto V. Its two vertices are corners, where V is collapsed again, so the piece is Σ_R(V ⊗ I). It is attached along Σ_R(V ⊗ 0) and Σ_R(V ⊗ 1), which share the two poles. The direction of the 2-cell of the square plays no part, and V stays leftmost.
- **Σ_R preserves pushouts.** Σ_R V is the pushout of V ⊗ I ← V ⊗ ∂I → ⊤ ⊔ ⊤. The constant corner is kept because a pushout diagram is weakly contractible. Σ_R^m sends ⊤ to D_m, ⊤ ⊔ ⊤ to ∂D_{m+1}, I to D_{m+1} and Σ_R D_n to D_{m+n+1}.
- **Theorem 4.**
  - P(0) is the hypothesis. ∂D_n ⊗ Q_k is good by induction on n, from ∂D_{n+1} = D_n ∪_{∂D_n} D_n.
  - R(0) at m is goodness at D_{m+1} ⊗ Q_k, which is P(k).
  - R(n) ⟹ R(n+1): Σ_R^m of Proposition 3 at V = D_n has the pieces D_{m+1} ∪_{D_m} D_{m+n+1} twice, glued along ∂D_{m+1}, and Σ_R^{m+1}(D_n ⊗ I), attached along D_{m+n+1} ∪_{∂D_{m+1}} D_{m+n+1}. After – ⊗ Q_k every piece except the last is good by P(k) and the boundary step. The last is good by R(n) at m + 1, which is why R quantifies over all m.
  - R(n) at m = 0 is P(k+1), by Lemma 1 (I ⊗ Q_k ≃ Q_{k+1}).
  - At n = 0, P(k) for all k is Inv(Cube(f)), and (cubes) gives Inv(f).
- **Proposition 2 (E′).** A (k+1)-cube over a groupoid W is a map (V, I ▸ X) with V = Q ×_ℕ W, so the cell stands after V. That is exactly ff at ◁. Lemma 1 is not needed here, only Q_{k+1} = Q_k ⊗ I.
- **Theorem 6.** (cells) at ◁ gives (cubes) by the retraction of Proposition 5. The mirrored Theorem 4, with Σ_L, needs (cubes) itself and not its mirror, since (cubes) has no side (Lemma 1 with C-1). It also needs the mirror of Proposition 3, whose square I ⊗ I is its own mirror up to the direction of the 2-cell, which plays no part. On the current sheet (cubes) is derived from (fill), so the route is (fill) ⟹ (cubes) ⟹ (cells) at both sides. It does not need the mirror of (fill).
- **Theorem 7.**
  - (I\X)/I ≃ I\(X/I), and I\ – preserves pullbacks, so I\f is ff at ◁.
  - ff at ◁ is stable under base change, since – /I preserves limits and pullbacks paste. So T → I\L is ff, and c is ff by cancellation.
  - For a groupoid W, (I, W ▸ X) and (W, I ▸ X) agree (`groupoid-on-the-left.md`). With ff at ◁ and Core preserving limits, this gives Core(I\X) ≃ Core(X/I) ≃ Core(X)² ×_{Core(L)²} Core(L/I) ≃ Core(T), naturally, so c is Core-iso.
  - Proposition 2 at ◁ then makes c invertible.
- **Corollary 8.** The extra entries of Img are properties of X → L. By Theorem 7 they agree at the two sides.

## Note for the specification

Thm 30's Whitehead clause is (fill) at a map of groupoids: for a groupoid X, Core([Q_k, X]) ≃ X, since each Q_k is contractible, so Cube(f) is f over each k. This and "(cubes) from (fill)" are in the review I wrote, read independently in `reviews/whitehead-evaluation-independent-reading-2026-12-23.md`.
