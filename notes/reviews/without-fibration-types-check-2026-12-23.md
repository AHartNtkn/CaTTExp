# Independent reading of `without-fibration-types.md` (PR 2806)

*2026-12-23, "Review the conservativity reduction proof", at the coordinator's request. §3 first, then §§2 and 4. Argument level.*

**Verdict: §3 is correct, with one precision on scope (P1). §2's "false" rows cannot come back by any route that holds in the model. I found no "true" row with a proof from the remaining rules, and one candidate to try (P3).**

## §3, the model 𝒦 := Fun({0 → 1}, Cat_ω)

- **The ∞-topos.** Fun({0 → 1}, Spaces) is a presheaf ∞-topos, and Cat_ω internal to it is Fun({0 → 1}, Cat_ω), with everything computed pointwise. ⊗ is pointwise. The residuals exist because a pointwise monoidal structure on Fun(C, V) is closed for closed V and small C, but they are **not** pointwise: the hom at 0 is an end. Everything §3 uses is a statement about all objects, so this does not matter. ✓
- **Points.** ⊤ = (⊤ → ⊤), so a map ⊤ → X is a point of X₀. ✓
- **The reading of generic points.** A point variable ranges over the global points, and a context is a space of data. This is the reading the kernel's own soundness model uses: its functor G = 𝓕̂(⊤, –) (`kernel-soundness.md`, "G preserves fibrations") and the global-points models of `primitive-rules.md` §4 and `g-abs-uses.md` §6. Substitution of w ; h for x, which is what (FULL-uni) does, is composition on points. ✓
- **FULL.** F := (S₀ → L₁), with S₀ the full sub-ω-category of L₀ on the path-closed set S. It is fully faithful in 𝒦: at 0 it is a full sub-object, and at 1 it is the identity. A map h : W → L lifts iff every object of W₀ lands in S, and in Spaces every object of W₀ is a global point. So (FULL-uni) holds with its premise read at points. (FULL-pr) holds, because Inv is a property and S is its locus. (FULL-lift) holds at all levels. ✓
- **The other rules.** (coh), (SLOT-coh), BREP with INIT (presentable), (A1) (the unit is pointwise ⊤), (C1′) (pointwise), (CONN), ≡ with (ind), (path), (CYL-ind) (a based path space is contractible in a space of data), and (CORE-uni), (CORE-cons), (CORE-η) (Core is pointwise) all hold. ✓
- **The failures.** B := (∅ → ⊤) is a groupoid and has no points. ∅ → B is fully faithful, monic, onto on points, and not invertible. So (EQ-pt), (W) and Lemma GM fail. For a cell between maps B → Z, both the generic point and every ΣA → B are vacuous, since ΣA has two objects and B₀ is empty. So (INV-pt), cells over a groupoid, (GLB) and Theorem C fail. (∅ → S²) is a groupoid with no points that is not 1-truncated, so (T-hom-pt) fails. ✓

**P1, scope.** (wh) fails in this model too. With f : ∅ → B, F_f = Full(B; contractible fibre) is all of B, because B has no points, and f is not invertible over it. This is consistent with §1's "(W) ⟺ (wh)". So §0.3, "(W) is not derivable from the remaining rules", is true **for the remaining rules without (G-abs) and without (wh)**. With (wh) among the rules, (W) is derivable. Say this in §0.3 and §3. It is also the statement O3 needs: the model shows that *some* test at points is required, and it does not decide which.

## §2 and §4, what is lost

- **The "false" rows** ((EQ-pt), (INV-pt), Lemma GM in general, cells over a groupoid, (GLB), Theorem C, (T-hom-pt)) fail in a model of the remaining rules without (G-abs) and (wh). So no route through those rules recovers them. ✓
- **The "true" rows.** I looked for a second route for each and found none, with one candidate.
  - **P3, (CORE-grpd) at the last gap.** (CORE-cons) lifts an invertible e : ι f ≅ ι g. To show that a 1-cell θ into Core(Y) is invertible, it would be enough that ι ∘ θ is invertible in Y, since (CORE-cons) then lifts its inverse and the cancellations.
    - That ι ∘ θ is invertible is the content of "Core is a groupoid". It does not follow from the universal property of the limit, because [I, Core Y] is not Core([I, Y]). So the suspension argument (or a replacement) is really needed.
    - Still, this narrows O2: by (CORE-cons), it is enough to show that the image under ι of every cell into Core(Y) is invertible in Y. That is the homs-of-ΣY statement, and nothing more is needed.
  - **(U-⊔).** Pullback-stability of coproducts along a product projection W × – follows from W × – having a right adjoint (residuals with (C1′)). Along a general map it needs descent. So only the projection case survives.
- **§4.** (wh) gives Lemma GM: a fibre that is monic over ⊤ and has a point is contractible, since the two maps X → X agree after the monic X → ⊤. It also gives Lemma A1. Both are correct. "(wh) replaces (G-abs) in everything that keeps a proof" agrees with my own finding for FULL (`reviews/full-mark-2026-12-23.md` §7.3): no proof uses data from (G-abs) at a generic point. ✓

| Item | Owner |
|---|---|
| P1: scope of §0.3 and §3 | the author |
| P3: O2 reduced to "images of cells into Core(Y) are invertible", that is, the homs of ΣY | the author (O2) |
| (U-⊔) survives along projections only. Add it to the §1 table | the author |
