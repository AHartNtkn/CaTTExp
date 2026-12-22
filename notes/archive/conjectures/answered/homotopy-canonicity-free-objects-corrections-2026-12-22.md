# Homotopy canonicity for free objects: verified status and corrections (2026-12-22)

Files: `-prompt-`, `-analysis-` (the response) and `-fibrations-` (its companion), all dated 2026-12-22. Checked by three independent readings:
- `../../reviews/homotopy-canonicity-response-sections-1-3-6-2026-12-22.md` (§§1–3 and 6, PR 1470);
- `../../reviews/homotopy-canonicity-init-check-2026-12-22.md` (§4, PR 1483);
- `../../reviews/homotopy-canonicity-descent-check-2026-12-22.md` (§§5 and 7 and the companion, PR 1467).

All three are paper level.

**What holds.**
- Relative gluing along G = 𝓔(⊤, –) over specified syntactic data works for:
  - free objects, the coherent biclosed structure, and limits and colimits at every marking;
  - Sub in general, and Full when the body's point occurs only under core operations;
  - INIT for signatures without marked operations;
  - descent (pseudo colimits stable under base change, d strong at every depth);
  - finite marks, with no mark manufactured from a tower.
- §6.1's strictification holds.
- The companion's two coinductions hold and are not circular.

**Corrections.**
1. **INIT, posed grammar unsound.** With an operation marked `inv` whose source does not preserve limits, for example Δ = (X, d : A → X inv, p : ⊤ → X), there is no initial model. The answer "yes" is false for the grammar as posed. Repair (spec §9.3, PR 1483): the source of an `inv` operation satisfies the whole target condition, read over the target's base, and multimap entries are not marked `inv`.
2. **INIT, (8) fails for marked operations** even after the repair, since d_{KM} = b G(d) a need not be invertible (d : X → [A, X]). Replacement: a displayed signature in the slice over GM, with S′ defined by recursion on S through Gl's formers (`../../kernel-soundness.md` §34.7, checked). It covers the whole repaired source grammar, cotensors and marked limits included. The lax-level clause is derived under (PW) and needs nothing more.
3. **Full with point-dependent bodies fails.** §3's "changing representatives transports the displayed test" is false when the body's objects depend on the point. The counterexample is a tower-only g with D(y) = Full(⊤; _. θ(y) inv). This breaks the proof step, not the statement. No decidable Full can be invariant along all equivalences of 𝓔 (`../../kernel-soundness.md` §35.1). So §6.3's conservativity for the full list is open as well.
4. **Former 5** should say *pseudo* colimits are stable under base change. Lax stability is false (§7).

**Not covered, as the response says.** Raw binders with a computation cell per body (BREP-β on open bodies), and deriving monoidal coherence from separate slot cells.

**Follow-up.** `homotopy-canonicity-marked-gluing-prompt-2026-12-22.md` (gluing over non-saturated marked objects, Full with point-dependent bodies, binders).
