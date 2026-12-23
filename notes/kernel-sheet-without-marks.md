# The kernel sheet with and without marks

*2026-12-23, ledger S101. By "Rewrite the kernel summary sheet". `spec/kernel-summary.md` on this branch is written for the design of `kernel-without-marks.md` (N) and `kernel-without-marks-rules.md` (R). This note compares it with the sheet for the kernel with marks, and lists the points of N and R that could not be copied to the sheet as they stand.*

## 1. Is it smaller?

**Yes, in the core rules. The fibration part is longer, and most of the rest does not change.** Counts are for §§1–10, the kernel itself. The sheet with marks was first cleared of dated remarks. One of the rules that go, (GLB), goes for another reason: it is derivable from (CONN) (`primitive-rules.md` §2).

| | With marks | Without |
|---|---|---|
| Named rules, (coh) included | 51 | 34 |
| Forms of judgment about marks | 2 | 0 |
| Reasons for invertibility | evidence grammars for `inv`, `ps` and gap marks, and closure rules that search | 5 witnesses, no search |
| Exceptions to "equal only if identical" | 1 | 0 |
| Exceptions in (coh) | 1 | 0 |
| Primitive rules that make cells of type ≡ or fibration types | – | (refl), (ind), (path); (proj), (inst), (fib) |
| Words, §§1–10 | 7741 | 6474 (−16%) |
| … invertible cells (§4) | 1857 | 971 |
| … opaque definitions (§5) | 324 | 166 |
| … binding formers (§6) | 2124 | 2011 |
| … fibrations and descent (§7) | 1202 | 1501 |

- *What goes.* The closure rules for `inv` and `ps`, five rules for schemes, (opq-mark), and five clauses for gap marks. Their content is in §11, as derived rules. (BREP-mark) is still there, as the sentence that the legs supply the entries at labels. A derivation is in `generic-model-labels.md`, unchecked.
- *What moves.* The clauses of the fibration schemes and the certificates go from §4 to §7, which is why §7 grows. Taking §§4, 5 and 7 together gives 3383 words before and 2638 after.
- *What does not get smaller.* The table of labels on signature entries, the relative object data, filler tables, and (SLOT-coh). A label is still needed at four kinds of place.
- *What the count does not show.* The checker needs no decision procedure for invertibility and no evidence checker. The elaborator needs the former instead, and terms get longer.

## 2. What the sheet had to settle

| | Point | On the sheet | For the design |
|---|---|---|---|
| K1 | N §1.1 says that (path) is the only rule that makes a cell of type ≡, besides refl and ind. The legs of a universal model at labelled entries, pr(q), and πᵢ(e) at η, n and τ also give such cells | §4 lists all forms of a term of type a ≡ b | Correct the sentence in N. Claim 2 of the soundness note runs over "every rule that concludes ≡", so its tables should have these three |
| K2 | The witness `cmp` has no fixed list. (DESC-univ) is about a map and is named nowhere, and N still names (LOC-fib), which is derived | §4 gives the list, with the exclusions of the soundness note | Read the list. If (DESC-univ) should have a witness of its own, say so |
| K3 | The elements that (DESC₀), (tr-mark) and (DESC_{k+1}) give for fibration types have no names in the raw syntax | gp°(e), λ°_c, and "a cell of Fib(S)" for the filler | Agree on names, since terms display them. The element for the filler of (DESC_{k+1}) still needs one |
| K4 | The square □_t for a gap is one cell only through the row for pairs of shapes. That row is derived, but (CONN), (C1′) and the label `mix` are primitive and mention □_t | □_t is used as defined | The checker must build □_t from a derived term, so the definition of that term becomes part of the trusted text. The order is sound if that derivation uses no gap condition. To avoid it, state invertibility of a cell with two shape inputs directly. The kernel with marks has the same dependence, in (MIX-intro) |
| K5 | R §2 has (a′) as a rule with the witness `const`. The kernel has (CEN) in its place | A cell labelled `inv` may stand at any gap, if every cell between multimaps in its boundary is labelled too | Correct R §2 and N's list for `const`. Reading: does the contraction of R §4 still derive the labelled form for bare types when the cell is not in its own gap? By (ind), a labelled cell contracts at any gap, so I expect (CEN) to be the case of a ≡-cell between multimaps. This is not proved |

K4 and K5 are the two that need an argument. The others are wording.

*Settled 2026-12-23 by "Decide whether the kernel needs marks".* K1, K2, K5 (the list for `const`) and D1–D4 are corrected in N, R and the spec. K3: the sheet's names stand. K4: □_t is now a Gray cell built with the right row, without the shape-pair row (`gaps-and-invertible-cells.md` §1, spec §8.1). K5: the contraction works at any gap, which gives (CEN) at types with bare heads (§2 there, unchecked). The clause stays for other types.

**Where the spec text of the same change differs from the sheet** (read 2026-12-23, chapters 0 to 3, 5, 6, 7 and 8 of the spec branch).

| | Place | Difference |
|---|---|---|
| D1 | Ch. 3 §3.3, the row for (INV-fac), (INV-obj) | It says that a Gray cell is invertible "if all factors have dimension 0 and **one** is". It has to be **all** of them: at dimension 0 the Gray cell is the composite f ; h, and it is not invertible when only f is. The former (INV-obj) says "every xᵢ" |
| D2 | Ch. 3 §3.2, witness `cmp` | It names (LOC-fib), which is derived, and (FIB-tr), whose comparison cells are those of (tr-lift). It does not say that the comparisons of (DESC₀) and (DESC-univ) need the premises of their rules |
| D3 | Ch. 3 §3.9, the lemma on families tested at points and arrows | "(EQ-pt) uses it" is out of date (`eq-pt-derivation.md` Step 4) |
| D4 | Ch. 1 §1.1, raw syntax | `ind` has no argument for the fibration structures on b, which ch. 3 allows. The sheet writes ind(A; d; b, q, c) |

## 3. Conditions

`rule-conditions.toml` on this branch has an entry for every rule of the new sheet, with the entries of the earlier list for the proposed rules (`rule-conditions-without-marks.toml`, now removed) taken over in the sheet's words. The entries of restated rules cite the proofs for the rules with marks. By §1 of `kernel-without-marks-soundness.md` an entry Inv(x) means in the models what `inv` on x means now, so those proofs apply. Quotes from spec chapters that the spec change rewrites have to be updated with it.
