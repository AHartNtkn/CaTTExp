# Which reading of INIT's marks is right: an `inv` cell into a based sort

2026-12-22, thread "Check kernel derivations and research answers". This settles a conflict between two notes:
- `archive/truncation-descent-derivation.md` §2 uses a cell r marked `inv` into a sort over ℕ;
- `reviews/k-core-block-check-2026-12-22.md` (lines 28, 83) says INIT refuses such a cell since S77(u).

Sources: spec §9.3 "Marks", PR 1561 (S77(u)) with its description and `Binder/InitInvSource.agda` at c1390cbb, `checker/vignettes/28-based-sorts.ktt`.

## Verdict: the spec is right, and the derivation's r is allowed

`invOK` is a sound subset that is **stricter than the spec**, and PR 1561 says so itself. The k-core review's sentence is true of the Agda checker and false of the kernel. It is corrected below.

## 1. What the spec says, what S77(u) repaired, and what invOK checks

**Spec §9.3 "Marks".**
- The clause `inv on a CELL` has one premise, β♭ inv. The base part must carry the same mark, "by the mark judgment or with evidence".
- The spec's own example of a based use is Im_B(v): r : π₁ ⇒ π₂ over X ×_B X, marked `inv`, into the sort X over B. Its base part is the pullback's cell, which is `inv`.
- Among the things the spec excludes is "a marked cell over an unmarked cell of B".

**What S77(u) found (PR 1561).**
- Agda's positivity judged an entry's marks *by the mark alone*, with no base-part condition. Collapse (iii) is in `InitInvSource.agda`, lines 232–240. It is a loop l : a ⇒ a into X over B, whose companion is c_l : l ▹ p ⇛ t. If t is not `inv`, the mark on l gives t an inverse. Vignette 28's "marked cell over a base: t has a reverse" is the same case.
- That is exactly the case the spec's premise β♭ inv excludes. So the defect was in Agda's encoding, not in the spec.

**What invOK does.** It rejects *every* `inv` cell into a based sort. The comment there reads "stricter than the spec, which asks t to be inv, a judgment `positive` does not have". The PR description lists the same three places where the repair is stricter than the spec, including "inv cells whose base part is inv". So invOK is a decidable under-approximation, chosen because `positive` cannot call the mark judgment. The spec has no missing condition.

The native checker has no based sorts at all (vignette 28: "the contexts themselves are rejected for that reason"), so it settles nothing either way.

## 2. Can the unsound case arise with r?

**No.**
- r's base part β♭ is a 1-cell between two maps (ℕ^S ×_{ℕ^S} ℕ) × S → ℕ, both succ ∘ (the stage) up to coherence.
- Its target is ℕ, which is `trunc 0`, hence `grpd_1`, as in spec §9.4's example. So β♭ is `inv` by (OBJ-k), whatever cell is chosen for it.
- This is stronger than the derivation's "an identity cell", which is true only up to the coherence that compares p ∘ f(s) with the stage of f. The (OBJ-k) argument needs no such identification.
- Collapse (iii) needs a base part that is not `inv`. Over a base that is `grpd_1`, no cell of positive level has one.

**General form.** For a sort over a `grpd_1` base B, every `inv` CELL meets the spec's premise automatically. Over a directed base the premise has content, as in Im_B(v), where it is the pullback's `inv` cell.

The other entries of Δ_Y fit the spec too:
- the operations are unmarked;
- the sort over ℕ is unmarked, so the "marks the base carries" restriction does not arise;
- the r source X^S_ℕ × S is `acc`.

## 3. Consequences

- **The Agda checker (the "Build one integrated Agda kernel" thread, or wherever the INIT encoding now lives).** Loosening is sound and worth doing, because the kernel's own examples (Im_B(v), the tower of `archive/truncation-descent-derivation.md`) are rejected today. Two forms, both sound:
  - (a) *decidable and syntactic:* admit an `inv` CELL into a sort whose base is declared `grpd_k` or `trunc n`, at level ≥ k. This covers r and every base that is a set.
  - (b) *the spec's own premise:* take a certificate for β♭ inv, through the mark judgment or evidence, as an argument of the positivity check.

  (b) covers Im_B(v). (a) is a strict subset of (b), and it is enough for the truncation derivation. Collapse (iii) and vignette 28 stay rejected under both.
- **The stagewise k-core tower (the "Get the groupoid core by comprehension" thread).** The S77(u) objection in the k-core review is withdrawn: the identifications of duplicated copies lie over one point of the base, so their base parts are `inv` and the spec admits them. That review's other point stands, though. Each stage must be a *pushout in Fib(A)* of free fibrations, and an INIT model is an object over ℕ × A, not a fibration. Making each stage a fibration needs a localisation per stage, i.e. (LOC-fib) inside the recursion. That is still the obstacle, and I see no way round it. So the one-localisation repair of that review stays the route. The stagewise tower is not shown impossible. It is blocked by the per-stage localisation, not by INIT's marks.
- **(DESC-tr) lemma.** No repair is needed. Item 4 of the request does not arise. One suggestion for `archive/truncation-descent-derivation.md` §2: replace "the base part is an identity cell" by "the base part is a cell into ℕ, `inv` by (OBJ-k), since ℕ is `trunc 0`". That is robust to the choice of β♭.
