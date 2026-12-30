# Review of PR 4678: `Trunc(L, n)` at limits for n ≤ 1

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Head `b05216f07`, compared with main `2453b153b`.

**Verdict: holds.** No rule is added. Two sentences in the text need a correction (T-1, T-2).

## 1. Can anything be accepted that the rules do not give?

I found nothing.

- **The datum at n = 1.** `t1_datum` infers ε as a term and compares its type with the one of the sheet. Each lemma of vignette 225 is inferred again at every use, so registration with `trunc-lim` trusts nothing.
- **Inv of a 2-cell from `Trunc(C, 1)`** (`trunc1_inv`), **Inv of a cell into a cone of legs** (`cone_grpd_inv`), and the data that `rec` fills in (`sig_data`, which compares both entries with the types of the grpd_k datum). These return terms, and a use of a term is typed by the kernel part.
- **A test of every datum.** I added a comparison of the type of every built Inv and of every `Trunc` datum with the type it must have, and ran all 215 vignettes. About 13,000 data agree. One does not: an Inv(□) built from a `Ps` entry in vignette 183 has `mcomp` where the cell has `whiskL`. This PR does not touch that code (`ps.rs`), and the item that uses the datum is typed and accepted.
- **Wrong lemmas.** With tlE2, tlCv or tlP2 replaced by something else, a later lemma fails and nothing is registered. With tlP2 changed so that all lemmas still pass (a ≡ a in place of a ≡ b), the diagrams with a 2-cell or a 3-cell are refused at every n, by the type of the term.
- **Refused as they should be:** a leg without a datum, `Grpd(B, 1)` in place of `Trunc(B, 1)`, level 0 from data of level 1, an entry of dimension 4 at n = 1 and n = 0, an equation between cells of type ≡, a 1-cell into C with `Trunc(C, 1)`, a cell into A × B with data of A only, or of B at level 2, and `rec` into C with `Grpd(C, 3)` where the signature has `Grpd(X, 2)`.
- **Accepted, and not in the vignettes:** legs of levels 1 and 0 together, `comp(a, comp(f, d))` as an end, free arrows with a 2-cell and an equation between them, a product of a product for grpd₁.

## 2. Do the notes claim more than the code does?

No, except for these two sentences.

- **T-1.** `checker/README.md` says that at n ≤ 0 a cell of dimension 3 or an equation between 2-cells needs vignettes 199 and 225. A 2-cell in the diagram of a `Lim{…}` needs them too: `L2` of vignette 226 at n = 0 and n = −1 calls the lemmas of level 1.
- **T-2.** The item "Back" of `checker-lim-mu-retirement.md` lists the vignettes with weaker items and leaves out 08, which its table has.

The section "A whole diagram" matches `tlimone.rs` step by step, and its conditions are the ones that the code refuses on.

## 3. Did an item become weaker?

| Vignette | Before the removal of the old formers | Now |
|---|---|---|
| 75, "(T-lim) at a cone" | `inv_l(t)` for t into a product of groupoids | the same |
| 22, ‖A‖₁ | hub form, recursion into a 1-type | the same, with one more item (into a set) and one more refusal |
| 08, "OBJ-seg" | `inv_l(cube(al, be, ga))` | `inv_l(cubeY(…))`, with the coherence `cubeYe` from `cubeY` to `cube`. Weaker as a test of the checker, and listed |

## 4. Rocq

08, 22, 75, 226 and my own file: 2,198 items accepted by both, 12 refused by both, 4 without an answer in 20 seconds (`185:563` and `186:70`, each in two files), none with another verdict. I did not rerun 40 and 225 there.

## 5. Should it exist?

Yes. It replaces hand-written terms (vignettes 188, 193, 194, 198) by one construction over the entries of a signature, and it adds no rule. After PR 4673 there is a next step (S94): `Trunc(C, 1)` gives the grpd₂ datum, so use_k at every level should give Inv of 3-cells and above, which is refused now.
