# Review of PR 4712: the grpd_k datum of a cone of legs, for every k ≥ 2

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Read at `47b48e344`; merged with L-1 fixed (`04a008280`).

**Verdict: holds.** No rule is added: Inv of a cell of level ℓ ≥ 2 into a cone of legs is a term, built with (lift), (unit), (nat) and coherences from the data of the legs.

- **The argument** (`checker-grpd-k.md`, "A cone of legs"). At a leg π, f ▹ π and f° ▹ π are both morphisms from υ to the same τ°: the first over the leg's e and d, the second by coherences. So both are ≡ [τ°] by (unit) of the free ℓ-cell F. Only maps out of F are compared, so no cell with a fixed boundary has to be built from its legs. Then (unit) of the cone gives f° ≡ f, and Inv moves from the identity to θ along three ≡.
- **A wrong datum cannot leave the construction.** `cone_grpdk_inv` compares the types of its two entries with the wanted ones, and every step is inferred by the kernel.
- **A test of every datum.** The type of every built Inv, those at the legs included, was compared with the type it must have: 22,458 on the 248 numbered vignettes, none wrong. No vignette fails.
- **Accepted beyond vignette 260:** level 4, three inputs, one input used twice, one leg, ⊤ alone and as a leg, nested cones, legs at 1, 2, 3 and `Trunc(A, −1)` mixed, a cell into the product out of the product, the datum at 4 and that of (A × B) × (B × A) at 2, lets at composites and identities.
- **The caches.** An item without data is refused both before and after the same item with data. No two keys meet: that of the free ℓ-cell adds 2¹⁶ to the level, and the others name the construction.
- **Rocq,** 60 seconds for each item: vignette 260 has 885 items accepted by both. My two files have 1,714 accepted by both, none with another verdict, and two without an answer (the cell of level 4 and the datum at 4).

**Findings,** both on what the route covers:

- **L-1, fixed in the PR.** With `Grpd(A, 3)`, `Trunc(A, 0)` and `Grpd(B, 2)`, a cell of level 2 into A × B was refused, though the same cell into A is accepted.
- **L-2, open (S201 (c)).** A leg with only `Trunc(A, 1)` beside a leg with `Grpd(B, 2)` is refused at level 2, though a cell into A alone is accepted.
