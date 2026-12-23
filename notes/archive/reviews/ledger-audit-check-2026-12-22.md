# Check of the 2026-12-22 ledger audit

*Independent check of the closures made by PRs 1285, 1288, 1289, 1297 and 1299 (98 rows moved to `closed-issues.md`, plus sub-items closed inside open rows). Thread "Check the strict inner interchange proof".*

**Method.** Every closing reason was read against the current spec, `spec/kernel-summary.md`, `archive/agda/src/CaTTExp/Kernel.agda` and its imports, the native checker and the notes cited. The rows named below were checked at source. The others were checked by reading the row, its reason and the places in the spec that cite it. Proofs in closed rows were not redone.

**Result.** No unsound rule and no soundness claim lost its support. Four pieces of work were lost when rows were folded or closed, and are restored. Eight closing reasons were wrong although the closure stands, and are corrected.

## 1. The two conflicts with PR 1260

- **S52(a): stays closed.** Spec §9.3 fixes a decidable positivity condition, soundness is proved for that class, and both checkers accept that class or less. The question was only about a wider class, which nothing uses. The prompt stays retired.
- **C5b′, C5c: stay closed.** Soundness at tensor outputs rests on Campion's Gray tensor (spec ch. 8) and, for the strict model, on the paper Theorem S (`free-objects-proofs.md` §5.4). Neither uses the Day convolution of nerves. The prompt stays retired.

## 2. Restored

| Item | Why it was lost | Now |
|---|---|---|
| S26f, targets | Folded into S77, whose text lists only operation *sources*. Spec §9.3 also allows targets Hom_X(x, y), cotensors and finite limits. `Init.tgtOK` accepts a sort or an X-free object, and native accepts X only. | S77(q) |
| B19, C1c: cones over larger diagrams | Closed because "every cone is re-checked by the kernel". Re-checking does not produce a cone, and the limit rule needs the specified cone of its Γ. `coneShape`, which `Kernel.agda` uses, covers globular Γ; native covers dimension ≤ 2 with 1-dimensional boundaries. The spec's rule is for every finite Γ. | S77(r) |
| CF-L, and DESC beyond the discrete case, in Agda | F10f was closed as shadows of derivations, but it was also the only row naming DESC itself in Agda. `Binder/Desc0` covers discrete colimits with grpd₁ pieces. S73(a) covers the native checker only. | S77(s) |
| S64(b′) (i), (ii), and S64(d′) | (b′) was closed as unused, but step (H3) of (d′)'s lemma (H) uses it (`universe-classifiers-higher.md` §3.2). (d′) was folded into S59, whose row does not mention it. No rule depends on either. | S64, both open |

Also written into the receiving rows, which had not listed them: S53's remainder (P4 and the Agda for gap marks) in S64, and S64(c⁗)(iii)'s residue (binder laws for BREP and FULL together) in S52(b1).

## 3. Closures that stand with a corrected reason

- **C5b′:** the reason said D7g's corollary is checked. For non-identity invertible hypotheses it is proved on paper only.
- **F12c, F12e:** "coinductive objects are not in the spec" is not accurate (§9.3 discusses them as derived), and the rows said an honesty review was pending. It passed in PR 570. Both items are finished.
- **A5:** loop-free bases that are not strongly loop-free are used by §5.3.2, through Steiner's published theorems.
- **S26f, B19, C1c, F10f:** see §2. The rows stay closed and point to their successors.
- **E16** (corrected by another thread meanwhile): the prompt was answered after it was retired. The answer does not bear on C5b′ or C5c, which do not use the Agda Gray tensor.

## 4. Pointers

The spec cited closed rows as open in §0 (S19), §1 (S26f), §5.4.2 (B19), §6 (S27(e′), S43(b)), §7 (B6, B20, B21, C5a), §8 (S26e, S26i, S27(e′), S53, C5a) and §9 (S43(b), F4c, F12c, S52(a)). These now name the live row or say that the question is not pursued. §7.4 said that B6, B20 and B21 await an independent check; for globular Γ that check is done (`limits-free-soundness.md` §11.8, §11.13).

## 5. Not verified

The other closed rows were checked by reading only. The audit's decisions about which threads are idle were not rechecked.
