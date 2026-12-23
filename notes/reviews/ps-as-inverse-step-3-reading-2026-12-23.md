# Reading: the corrected step 3 of Proposition 4.1 of `kernel-without-marks.md` (spec Proposition 3.4.1)

*2026-12-23, "Find what was smuggled into the kernel". The author is "Decide whether the kernel needs marks". The rest of the proposition was read in `kernel-without-marks-check-2026-12-23.md` §2, which cited (SLOT-coh⊗) for step 3. That rule has left the kernel, and the new step was unread. Argument level.*

**Statement.** If □_t is invertible, with hd(t) ≥ 1, then y ⊗ t is invertible for every cell y of dimension d ≥ 1 into B, over W.

**Verdict: right,** and (SLOT-coh⊗) is not needed.
1. Let ŷ be the map W ⊗ Dᵈ⁻¹ → [⟦D¹⟧, B] with ŷ ; ev_B ≡ y restricted along q : Dᵈ⁻¹ ⊗ D¹ → Dᵈ. It exists by the universal property of the cotensor.
2. The restriction of □_t along ŷ is an invertible cell z over the parameter W ⊗ Dᵈ⁻¹. An invertible lax cell has invertible naturality cells. So the value of z at the top cell of Dᵈ⁻¹ is invertible. For d = 1 this is z itself.
3. By associativity of the tensor of shapes, this value is the value at g ⊗ e_t of one map, for g the top generator of Dᵈ⁻¹ ⊗ D¹. That is y[q(g)] ⊗ t. Here (shape) is used, and no object or slot moves.
4. q(g) and the top cell of Dᵈ are both cells over the pasting context Dᵈ that use all of its variables, with the same image in the free ω-category. Their boundaries agree up to unitors. So one coherence over Dᵈ joins them, and it is of type ≡. Substituting it into – ⊗ t gives a cell of type ≡ between y[q(g)] ⊗ t and y ⊗ t, moved along the unitors. Invertibility passes along it. ∎

*Precision.* "Restriction is invertible, and so is its Gray cell with the top cell" (step 2 there) needs Inv of a cell over a parameter to be invertibility as a lax cell. The sheet says this in §4 (forced by (eqv)).
