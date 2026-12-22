# Second collapse test: round-5 heads prompt

*2026-12-22, thread "Check the DJ over L derivation". The object is `conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md` on main at aec9bcca, after the first check's corrections (PR 1537, `semistrict-surface-heads-r5-prompt-2026-12-22.md`). I followed the rule in `conjectures/README.md`: break the stated rules, then compare them with the spec. I compared against spec §9.3 in signature form (PRs 1532–1542), §6.8, §6.9 and §9.2. This is a check by hand.*

**Verdict: ready to send.** I found no collapse from the text as written. I made four small fixes in the prompt.

## 1. Collapse attempts

- **A point of 0 = ∀(X).X.** Λ needs a cone c : W → X over Γ, (X) with W over Γ alone, and there is none. The only maps into a fixed object over Γ, Δ factor through ⊤. The reason is that targets of operations and cells are pure, and cone targets come with a given substitution θ, so they add no free cells. So no cell between the two injections of a point into A ⊔ B can be built, and DESC's disjointness gives nothing. FULL, SUB and DESC make new points only from existing maps, through ⟨h⟩ and glue. The round-4 route through an operation into a fixed object is closed, because targets are pure. The route through a cell into X ⊔ X is closed, because pure targets have no colimits.
- **A filler between arbitrary parallel cells.** No rule produces a cell without a premise that is itself a cell:
  - BREP's Λ on cells needs a transfor c;
  - FULL lifts α, and SUB lifts β only under its premise at W ⊗ Dᵏ or when β is `inv`;
  - DESC needs θ;
  - Cone and Tr_n use chosen terms with a prescribed 𝔉-image, joined only by accepted coherences.
- **An `inv` mark on an arbitrary cell.** Every mark rule has a premise that holds in the (∞,ω) reading:
  - BREP-mark marks only cells of the generic model;
  - X_i := ⊤ is a model with all its marks, because targets are pure and the sources of `inv` operations are pure;
  - FULL-mark and SUB-mark need a written factor ι, and SUB-mark needs domain ⊤ below the cofinite part;
  - SUB's higher clause asks for the components at all generic j-cells of W at levels in S, and these detect invertibility in the lax hom;
  - evidence is a finite tree of actual inverses.

  I tried Full(L; x. α) with c not depending on x. Its points need α `inv`, and it is empty otherwise, which is sound.
- **T_≈ itself.** A, U and D₀ hold strictly in 𝔉, and in every Gray-enriched model (whiskering by a 1-cell is a strict functor on homs). So conversion collapses nothing outside the computed-shape issue that Q1 asks about.

## 2. Comparison with the spec; fixes made

1. **`inv` operations.** The prompt said "source S is pure", but purity is defined only for limit-type objects. It now says "a pure limit-type object". This is the t = ⊤ case of spec §9.3 (S `lim`, d♭ : S[t] → ⊤ `inv`).
2. **SUB-mark.** As written, α ▹ v needed α to be a cell into Sub, so v had to start at Sub. The spec's use rule allows a cell α into any Y, with v : Y → L ending in ι. This is sound because α ▹ (u ; ι) is conjugate to (α ▹ u) ▹ ι. The prompt now follows the spec, which matters because Q2 asks about written forms.
3. **Fib(S), hom data.** The spec (CF-hom) puts the cartesian-fibration data on *fibred* homs at generalised elements x, y : T → E. The prompt said Hom_E(x, y) without saying where x and y live. It now gives the spec's form.
4. **The Rice citation (arXiv:2502.17068, §4.5.2, read).** Rice defines the globular set of Catt terms equal to t, whose higher cells are terms equal to identities. He says its contractibility is exactly what rehydration needs. He observes, without stating a separate theorem, that it holds over pasting diagrams because every higher cell is a single coherence; his rehydration theorem there is Theorem 4.5.3. He calls general contexts unclear. His scalar example α : id(x) → id(x) shows two failures of step-by-step normalisers along the pruning α ∗₀ id(x) ⇝ (α): the types change, and padding with right unitors is not the canonical unitor. So "Rice proves it over pasting contexts" overstated the result, and "the first obstruction" is not his phrase. Both are reworded.

## 3. Scope (no change made)

𝒦 omits several rules of the kernel:
- DESC-tr and (LOC-fib) from §9.2;
- sorts over bases, `grpd_k` and the other entry marks, nested signatures (PAR), and multimap entries from §9.3;
- the tensor of objects.

The README entry says "without sorts over bases". The other omissions are not stated anywhere. A yes to Q1 would not cover them. This is a scope note for the owner, not a defect of the prompt.
