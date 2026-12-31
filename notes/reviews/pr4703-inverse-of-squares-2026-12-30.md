# Review of PR 4703: Inv of y ⊗ t between maps with several inputs

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Merged as `d7efe0df5`.

**Verdict: holds.** With several inputs, Inv(y ⊗ t) had the type of another spelling of the cell (whiskerings over the separate inputs in place of those over their list). It now has the type of the cell itself. This is the fault found in vignette 183 (S189 (d)).

- **A test of every datum.** The type of every built Inv was compared with the type it must have: 21,056 on the 238 numbered vignettes, none wrong. No vignette fails.
- **Refused before and accepted now:** the other unit, three inputs, a composite t, a whiskered t, a composite y, one input used twice. Without the `Ps` data all are refused, as they should be.
- **The order of the generators** (`checker-psn-higher-y.md`) is argued correctly, and a wrong order could only give an error.
- **Rocq:** all 121 exported items of my file are accepted by both. Of the 84 items of vignette 183 itself, Rocq accepts 75, none has another verdict, and nine have no answer in 105 seconds each (lines 254, 258, 268, 277, 298, 345, 364, 366, 370).

**Two refusals, also there before the PR (S202):**

- **P-1.** Cells between maps without inputs, ( |> B). `inv_l(ich(u, al))` is refused with `Ps(al)`, and so is `inv_l(a)` for a cell a between points of C with `Grpd(C, k)`. The name of the cell is a point, and restricting along it should carry Inv: whiskering a point into an invertible cell already does.
- **P-2.** The interchanger over the separate inputs, `coh ics … : vcomp(mcomp(al; x), mcomp(G; u)) -> vcomp(mcomp(F; u), mcomp(al; y))`, gets no Inv, although a coherence relates each side to that of the cell that has one.
