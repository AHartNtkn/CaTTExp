# Review of PR 4736: Inv of cells between points from `Grpd` data

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-31. Read at `53de3cac0`; merged.

**Verdict: holds.** The PR removes the condition that a map has an input, at every k and for cones of legs. The constructions never used an input. It closes P-1 of [the review of PR 4703](pr4703-inverse-of-squares-2026-12-30.md) for `Grpd`.

- **No confusion of cases.** The names of the generic heads contain the number of inputs, and a type without inputs stays a multimap type. An item with one cell between points and one between maps out of W, both inverted by the same datum, is accepted.
- **A test of every datum.** The type of every built Inv was compared with the type it must have: 22,531 on the 261 numbered vignettes, and 45 at legs of cones, none wrong. No vignette fails.
- **Accepted beyond the vignettes:** both units at k = 1, level 3 at k = 1, level 4 at k = 2, composites, lets, also at a product, nested cones, a leg ⊤, ⊤ alone, a leg with `Trunc(A, −1)`, a cell from a point to itself. Without the data, or below the level k, all are refused.
- **Rocq,** 60 seconds for each item: 867 of the 868 exported items of my file are accepted by both. The cell of level 4 has no answer.

**Left (S201 (c)):** a 2-cell between points from `Trunc(C, 1)`.
