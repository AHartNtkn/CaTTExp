# Review of PR 4673: use_k with several inputs and at every level

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Head `03d968f96`.

**Verdict: holds.** No rule is added. K-1 of [the review of PR 4630](pr4630-grpd-k-datum-2026-12-30.md) is closed: with data at two levels the lower one now gives every inverse that the higher one gives.

- **The argument.** The five steps of `checker-grpd-k.md`, "Several inputs, and levels above k", are what `curried_inv`, `curry_head` and `cube_inv` do. Currying the last k copies of I turns the cell of level k into a map followed by a cell with one input. That cell has Inv by the earlier construction, and Inv moves back along one ≡.
- **A test of every datum.** The type of every built Inv was compared with the type it must have, on vignettes 236, 212, 29 and 210 and a file of mine: about 3,000 data, none wrong.
- **Accepted beyond vignette 236:** k = 2 and k = 3 at level 5, k = 4 with two inputs, four inputs, C as all three inputs at level 3, an Inv after a map in one input, and `Trunc(C, 0)` beside `Grpd(C, 3)` at levels 1 to 3.
- **Refused as they should be:** level 2 at k = 3 with three inputs, an inner gap at levels 2 and 3, a datum of an input in place of C's, a cell into C × C, a cell out of C.
- **Refused, but derivable:** cells between maps without inputs. An earlier version of this review listed them with the correct refusals (S202, P-1).
- **Rocq,** 300 seconds for each item: vignette 236 has 836 items accepted by both, vignette 212 has 306 accepted and 1 refused by both. My file without its two items at level 5, 100 seconds each: 979 accepted by both, none with another verdict, and one without an answer (k = 4 with two inputs). The two items at level 5 had no result after 25 minutes together, and I stopped them, so only `kcheck` and the comparison of types cover these three.

**Left (S94).** C × C has no grpd_k datum at k ≥ 2 when C has one; PR 4678 builds it at k = 1 only. The same argument by components should work for every k. (Built in PR 4712, with maps out of the free ℓ-cell.)
