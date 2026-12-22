# The wide relation ≈ʷ_{A,U} over two-tier L: in-house attempt (ledger S66(b))

*Thread "Verify R222's input responses", owner of S66(b) since 2026-12-16. External route: Q1 and the fallback of `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md` (S65), which already ask for the wide form. Status: **answered 2026-12-22** (`conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`, A,U part: wide A,U conservative in every finite context and dimension for the variable rule, by separate per-cut operads with functorial gap subdivisions; verified at construction level, independent check requested). Owner since 2026-12-16: thread "Settle what the surface may identify". This note records where R222's method breaks and the precise statement a proof needs.*

## 1. The question

The wide relation ≈ʷ_{A,U} has clause (i) for every pair of words equal in the free {A, U}-algebra. Unlike ≈ʳ_{A,U}, it does not require the two words to be raw-parallel. Example: (f ; g) ◁ β ≈ʷ f ◁ (g ◁ β), whose sources (f ; g) ; h and f ; (g ; h) differ. Question: is two-tier L + ≈ʷ_{A,U} conservative (inhabitation form) in every finite context and degree?

Known:
- Over pasting contexts: yes. Wide-equal words have equal 𝔉-images, and Theorem 1 (FULL) joins parallel terms with equal images.
- Over CaTT: ≈ʷ_{A,U} ⊆ ≡_sua, and conservativity of Catt_sua is R3.6–R3.11 (main steps followed 2026-12-22, no gap found).
- *2026-12-16 (`strict-surface-two-tier.md`):* yes for cells of dimension ≤ 3 in every finite context, and in every dimension at every context homotopical for L, since ≈ʷ_{A,U} ⊆ ≡_𝔉 and ≡_𝔉 is conservative there. Ownership of S66(b) moved to thread "Settle what the surface may identify".
- Not ≈ʷ-gaps, and settled: every raw-parallel instance (R222, with S66(a) and (d)).

## 2. Where R222's proof breaks

R222 gets clause (i) from strict **top** composition alone. R16 and R170 show that raw-parallel words differ only by top reassociation. For wide pairs that fails: (f ; g) ◁ β and f ◁ (g ◁ β) differ at cut 0 below the top. A model for ≈ʷ must make composition at **every** cut strictly associative and unital, whiskering included.

In R222's architecture:
1. **The site.** M(Q) would need free {A, U}-algebras at every cut. These are flattened trees with all-cut lists (R170's core algebra) instead of top lists alone, with atoms for the remaining heads. The construction of M, its pruning and the arity lifting M(P) → J(P) appear to go through. The flattened-core algebra is a globular {A, U}-algebra (R170), and the support arguments are cut-independent. Not written out.
2. **The strict replacement N.** This is where it breaks. R222 needs strict structure only on *temporal* arities (rows), where C(P, T) = Θ(P, T), restriction preserves injective fibrancy, and the rows are nerves of categories rigidified by Bergner's theorem. For all-cut strictness the strict part must live on **all** globular arities. The replacement N would be a Segal Θ-space rigidified to an object whose composites at every cut are strictly associative and unital, with interchange left weak (free in M). So the step needed is:

**(SR) Sesquicategorical rigidification.** Every injectively fibrant Segal Θ-space (or at least every one arising as a derived nerve of a raw two-tier L-algebra, relative to its directed cross-object structure) is equivalent, by a zigzag natural enough for the cylinder construction and fibrant at globe boundaries, to the nerve of an object with strictly associative and unital composition at every cut and interchange given by (invertible inside homs, directed across objects) comparison cells.

3. **Everything after N** (extension to mixed arities by right Kan extension along i, the cylinder, the return) is formal once (SR) supplies a strict replacement on the image of i.

## 3. Status of (SR)

- (SR) is not the statement Simpson's obstruction refutes. That obstruction concerns strict **interchange** with strict units. Here interchange stays weak.
- Dimension 3: Gordon–Power–Street (every tricategory is triequivalent to a Gray-category, which has strict associativity and units and weak interchange) is the 3-dimensional, invertible-interchange case.
- Above dimension 3 no theorem is known. Dorn's associative n-categories (strictly associative and unital, weak interchange by homotopy generators) are conjectured to model all weak n-categories ([nLab: associative n-category](https://ncatlab.org/nlab/show/associative+n-category); homotopy.io, [arXiv 2402.13179](https://arxiv.org/pdf/2402.13179)). The conjecture is open. Rice's thesis ([arXiv 2502.17068](https://arxiv.org/pdf/2502.17068)) recovers terms only over pasting contexts. Chanavat–Hadzihasanovic ([arXiv 2507.00146](https://arxiv.org/abs/2507.00146)) give strictly associative top composition in merge categories, which is R16's level, not all cuts. Search 2026-12-16.
- So a proof of S66(b) by R222's method contains a relative form of the open associative-n-category conjecture. That is the honest size of the problem.

## 4. Possible cheaper routes (not yet attempted)

1. **Avoid global strictness: rank induction.** R3.2–R3.5 prove ≈ʳ_{A,U,I} and Catt_sua over CaTT by rank induction with fixed lower data, rigidifying one rank at a time. For ≈ʷ, a degree-n query needs wide equations only through degree n − 2 (the variable-form rank reduction R3.19 is stated for ≈ʳ; it would have to be re-proved for ≈ʷ). Strictness of lower-cut composites at a fixed rank, with all lower data fixed, may need only the 1-categorical rigidification already used, applied in each fixed hom of the rank-r slice. **This is the next thing to try.** The question is whether lower-cut composites at rank r can be made strict over fixed rank-(r−1) data, which is a statement about whiskering actions of fixed lower cells on fixed-boundary spaces.
2. **Translate wide to raw-parallel plus coherence insertion.** A wide gap differs from a raw-parallel one by reassociation in the type's lower boundaries. In the kernel such boundaries are joined by invertible coherences, but EL fails (R1.43), so this does not give inhabitation in general contexts without a global argument.

## 4a. Route 4.1 refined (2026-12-16): (SR) is not needed rank by rank

At a fixed rank r, take the cells of rank < r as fixed, already strictified, discrete data. Then the wide {A, U} word operations of rank r form a **nonsymmetric (Σ-free) coloured operad** O_r:
- colours: the parallel pairs of rank-(r − 1) cells of the lower data;
- operations: rank-r words, with lower cells as fixed parameters, modulo A and U at every cut;
- included: whiskering by lower cells, vertical composites, and composites at positive cuts with several moving factors inside one hom. There is no horizontal composite across objects in CaTT_G.

Words are linear (each variable occurs once), so O_r has no symmetries. The raw rank-r heads act on the fixed-boundary spaces of the derived nerve. The spaces of raw writings of one O_r-operation at given faces are contractible: the lifts and comparisons at prescribed faces come from the arity trivial fibration (F1 of `raw-homotopy-variable-form.md`). So that action is an algebra over an aritywise-equivalent resolution of O_r. For Σ-free coloured operads in simplicial sets, such homotopy algebras rectify to strict O_r-algebras (Berger–Moerdijk, *Axiomatic homotopy theory for operads* and *Resolution of coloured operads and rectification of homotopy algebras*).

In a strict O_r-algebra every wide clause-(i) instance of rank r holds strictly. Its two words are parallel in the strict lower data by induction, so they are one O_r-operation at one colour. Interchange is never imposed: neither I₀ nor I⁺ is in O_r. So the weak and directed interchange survives, and the global rigidification (SR) of §2 is replaced by one coloured-operad rectification per rank.

**What remains for route 4.1.** The per-rank comparison and return: a span of raw globular trivial fibrations from a rank-(r − 1) model to a rank-r model, natural for substitutions that identify lower poles. Over ordinary CaTT this is R3.2–R3.5 for ≈ʳ_{A,U,I} (checked 2026-12-22). Its "product rigidification over finite lists of fixed lower data" (R3.5) is exactly where O_r would be used. Adapting R3.2–R3.5 to two-tier L and O_r is the next step, together with checking that the clause-(ii) coherence heads and the non-word heads of rank r enter as free generators.

## 5. Open items

| Item | Owner |
|---|---|
| S66(b) in-house: route 4.1, now reduced (§4a) to adapting R3.2–R3.5 (per-rank comparison and return) to two-tier L with the coloured operad O_r; R3.2–R3.5 themselves need verification | this thread |
| S66(b) external: S65 outbox prompt (Q1 wide with I⁺; fallback wide {A, U}), ready to send | Anthony to send |
