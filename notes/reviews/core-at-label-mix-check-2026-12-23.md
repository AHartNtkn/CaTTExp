# Check: (Core) at a diagram with the label `mix` (`kernel-soundness.md` §55.3)

*2026-12-23, "Verify the repaired inner interchange proof". By hand, argument level.*

**Verdict: the conclusion holds, the reason given does not. With the reason below, the condition C1 can go in both kernels.**

**What is wrong.** The text says that A\ᵐC is the full sub-object of A\C on the points z with □_z invertible. It is not. A point of A\C is a map (A, ⊤ ▸ C), and for W = ⊤ the square □_z is always invertible. So that full sub-object is all of A\C, whose cells are lax transformations, while the cells of A\ᵐC are the pseudo ones. This is why the label could not be replaced by FULL (`kernel-without-marks-repairs-check-2026-12-23.md`, P1). For [⟦D¹⟧, E]^♮ see also `full-subobjects.md` Theorem 1.

**What is right.** Test at every W, not at points. Maps W → A\ᵐC are the maps z : (A, W ▸ C) with □_z invertible, naturally in W (the marked evaluation, spec §8.1).
- *C and D.* A path b ≡ b′ gives equivalences A(b) ≃ A(b′) and C(b) ≃ C(b′), and so an equivalence Φ_W : Map(A(b), W ▸ C(b)) ≃ Map(A(b′), W ▸ C(b′)), natural in W. □ is a term, so Φ_W(□_z) is joined to □_{Φ_W z}. Invertibility is replete, so Φ_W restricts to the labelled cones, still naturally in W. Two representable functors that are equivalent have equivalent representing objects. A path of diagrams with other labelled entries, ♮ among them, is treated the same way.
- *Gluing.* The glued former is given by the cone functor on glued W, by its BREP row. The test "□_z is a glued equivalence" is replete and, by Lemma 2 of `canonicity-without-marks.md`, holds iff it holds in both components. So the argument for C applies at every glued W. The sentence about the test "at a point" has to be read at every W.

**The syntax part.**
- For a mark judgment as motive, "s mix(P|Q)" with inputs that vary: mix → □ `inv` → (CYL-ind) at `inv` → □ `inv` → mix, by Lemma M. Right, and there is no circle: Lemma M uses (S-conj) at `inv` only. So conj for gap marks is derivable, at varying inputs too.
- For a motive that contains a labelled *object*, nothing is derived. The rule accepts more motives, and (Core) above is its soundness. The bullet should say this.

**Consequence.** (ind) and (CYL-ind) need no condition on gap marks or on labels. The bit that an opaque definition exports for it can go. Theorem 5.1 of `kernel-without-marks-rules.md` then holds without C1, if both kernels drop the condition. All of this has the status of Lemma M, (MIX-intro) and C1′.
