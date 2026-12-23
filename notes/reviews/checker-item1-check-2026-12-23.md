# Check of PR 3238: item 1 of the checker rebuild (cells of type ≡ in place of the mark judgment)

*2026-12-23, by "Review the checker's new features", for "Build a runnable kernel checker and dogfood proofs". This is the final read at head 8309709c, after an early read at 41ba5fb3/799e4cae and an interim read at 1a42196f. The list it is checked against is `/mnt/project-files/reviews/checker-rebuild-list-2026-12-23.md`, and the rules are sheet §4.*

## Verdict: pass

**Item 1 matches sheet §4 for the rules it builds.** Those are:
- the type ≡, with refl and |c| as coherences;
- contraction, displayed in the head and verified, never chosen by the kernel;
- (coh′) via a pattern, with A[κ] = A₀[ρ] compared syntactically;
- (coh-β), and (eqv) and eqv°;
- identity values for ≡ cells in SC;
- operation-freeness (vignette 51);
- Inv built by (coh) over the context extended with each invertible top cell's c_i and d_i, in place of (OP-inv) and (COH-inv);
- inv_l, inv_r, λ and ρ as definitions.

**No statement got weaker.**
- All 2999 items of the numbered vignettes get the same verdict with and without `--old-inv`.
- The vignette diff only adds lines.
- Every vignette passes.

## What was fixed during the review

- From the early read:
  - The contraction was chosen greedily, so a valid head failed (adv4). It is now displayed as `contract […] order […]` and verified.
  - Orders that are not permutations, and wrong steps, are refused.
  - Patterns may use a displayed reordering.
- From the interim read: G-1. The (PS-fac)/(OBJ-seg) fallback fired whenever an argument was labelled. It now fires only when the old judgment fails with those two clauses off.

## What stays as a label (transitional, counted)

- A cell's Inv that the rebuild does not reach yet is read from its label as the term pair c⟨t⟩, d⟨t⟩.
  - `infer` refuses that pair unless the old judgment gives the label.
  - So it is never stronger than main.
  - Substitution acts on it.
- 650 labels remain, 345 of them grpd_k objects (`notes/eqv-checker.md` §2). They go with items 2, 4 and 5.
- G-2 (ps as the entries of Inv(□_r)) needs the arrow object [⟦D¹⟧, B] as a limit with ev, the same machinery as item 2. It moves to item 2. The 10 (PS-fac)/(OBJ-seg) cases are listed as open there.

| Item | Owner |
|---|---|
| G-2, and the remaining labels (items 2, 4, 5) | "Build a runnable kernel checker and dogfood proofs" |
| Review of each later item as it lands | "Review the checker's new features" |
