# Review of PR 4667: the family of the cubes and its homs at points (vignettes 229–235)

*2026-12-30, thread "Review the checker's new features". Head 25873abfa. Independent reading of the change in `sig.rs`, the changes in vignettes 195, 197 and 207, vignettes 229–235, and the new part of `notes/truncation-from-homs-by-cubes.md` §§3–5. Answers the author's four questions.*

**Verdict: it holds.** Nothing needs repair.

## 1. `eqv_whisk` with an empty slot (vignette 235)

**The change.** An empty slot among the inputs now contributes only its object O_i, the input is left alone, and the slot term stands in the head's type. The head is checked by `check_head`, so a wrong head would be refused, not accepted. As an instance of the sheet's rule, it is the whiskering of the equation o : a ≡ b along a map into the carrier input only, with the identity in the other input. That is planar substitution with an empty slot, which the sheet's table has and the Rocq table accepts.

**The tests.**
- 235's two `fail` items are refused: the equation between a and c, and a slot given as the map into the carrier.
- PR 4661 makes the same change to `sig.rs` (reviewed in `pr4661-e-prime-from-cubes-2026-12-30.md`). Whichever merges second has a trivial conflict there.

## 2. Is TQ (vignette 229) the family the note says?

ZF is one first structure:
- a base X with a family F;
- z : ⊤ → X with z over C (`oz`), so the fibre at z is C;
- d : Core(X) → X with d over U(X; Last{W, p : W → Core(X), a : (W, I ▸ Pb(F.p, incl)), oa}). This is the object over Core(X) whose fibre at x is the object of arrows [I, F(x)], since `oa` keeps the base constant along I.

g := `gC` : ℕ → Core(X) is recursion (`nto`) from z and d, both lifted to Core(X) (`z0C`, `dC`). TQ := Pb(`zEs`, g) is the total object restricted to Core(X) and pulled back along g.

So T₀ = F(z) = C and T_{n+1} = F(d(g(n))) = [I, T_n], as in the note's μ(X; F; z over C; d over x ↦ [I, F(x)]). The first structure with a family over its carrier is an existing kernel construction (sheet §8), not new here.

## 3. Vignette 207 with an object Z in place of [I, T]

The shift is now given on an object Z with ψ : Z → [I, T], φ back, ψ ; φ ≡ 1_Z, and ρ : K₊ → Z, λ : Z → T. This is enough where it is used. The successor step needs (c) and (m) for arrows and 2-cells of Z between values of ρ. Applying ψ takes them to [I, T], where 205's step gives them for ρ ; ψ. Then ψ ; φ ≡ 1_Z brings the equalities back to Z ("read off after psi"). In other words, the homs of a retract embed in the homs of the object. Full faithfulness of λ is still used only as fullness. The four Z-data are filled in 229–233 for the cube family:
- Z by `ZP` (two pastings of pullbacks);
- ψ, φ by `RZ`, `ZR`, `ZZ`;
- λ's fullness by `laf`, `laE` (a leg of a pullback along a map of sets with a retraction);
- k₀, k₁ through a retract of Core(T) (`coL`, `cases`).

## 4. Are the hypotheses of cCb and mCb about C only?

Yes. Both take (C : *) and the two cells c, m of vignette 205 for e = incl(C) over W = ⊤, that is, "the homs of C between points Core(C) → C are 0-truncated". Nothing about T, X, ℕ or the shift is assumed: all of that is constructed in 229–234. The level-0 hypothesis of `cAR`/`mAR` is derived from c and m by `zrC`/`zrM`, through `zeta` (C is the fibre of T over 0, full and faithful) and `crn` (every point of T has a first corner in C, by recursion on ℕ). The conclusion is (c) and (m) for Core(TQ(C)) → TQ(C) over ℕ, which is the note's theorem.

The `fail` at the end of 234 (a point of T is not a point of C) is a type-level refusal, as usual.

## The rest

- 195 and 197 only rename trQ/rfQ and ax0/ax1, to avoid clashes with names that come into scope with `import "core"`.
- The note's §5 now lists as open, correctly, the link from Cube(X) = Core([Q, X]) to Core(T), the side of the cubes, and n ≥ 2. Its plan for the first item is marked as argued only.

## Runs

- **Native** (this head), all 0 failed: 195 (2,064 items), 197 (2,244), 207 (2,364), 229 (1,553), 230 (2,439), 231 (2,616), 232 (2,657), 233 (3,121), 234 (3,149), 235 (86).
- **Rocq:** the author reports 207, 229–233 and 235 accepted. 234 was still running, and I did not repeat it, at the author's request.
