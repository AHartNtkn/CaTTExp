# The "cannot be removed" items, re-examined (2026-12-15)

*Thread "Map what blocks simplifying the design". Anthony (2026-12-15), on `simplification-blockers.md` §3: "'because each has a proof that it can't be removed' you prove that L-× can be generalized, so it must not be a very good proof." He is right. Each of those proofs shows something narrower: that the element is not derivable from the **other current rules**, or not from one **particular method**. None of them excludes a more general rule that has the element as a special case. This note says exactly what each proof shows, and gives the more general principle where one is visible. Standards 1, 3, 4.*

## 0. Result

| Element | What the proof actually shows | More general principle | Status |
|---|---|---|---|
| L-× (every premise form) | Not derivable from the other kernel rules, or from any intrinsic locality definition of `grpd_k` (filtered model 𝒬, Theorem 3.1) | **× is ⊗ plus marks.** A × W is the localization of A ⊗ W at its mixed cells (C1′, proved and verified 2026-11-18). One premise-free row: maps out of A × W are multimaps (A, W ▸ B) whose A|W gap is marked invertible. L-×'s three premise forms become three propagation clauses of that mark (§1) | proposal; soundness of the row and the clauses proved from verified results; spec and Agda to follow |
| `split`'s separate limit argument | No **unconditional** entry-stable family reads `split` while `ord` ⇒ `split` (Proposition 8.3) | One limit-closure argument for every atom, with the relation it preserves as a parameter: identity, invertible, or equal-when-parallel (§2) | sketch; needs an independent check |
| The finite `iord`/`split`/`ord` menu | The kernel cannot **decide** admissibility of an arbitrary law set (r8), and admissible sets are not closed under unions (r9) | Not "any law set decided by the kernel". Candidates: a decidable parametric family that contains all three, or user-supplied admissibility certificates (§3) | open |

`simplification-blockers.md` §3 is corrected to match.

## 1. L-×: × is ⊗ plus marks

### 1.1 What the non-derivability results show

- Spec §9.6: the graded and filtered countermodels satisfy every other rule and refute L-×. So L-× adds content.
- `grpd-locality.md` Theorem 3.1: defining `grpd_k` as a locality class does not derive L-× either.
- Neither result is about **replacing** L-× by a stronger rule. The graded row (2026-12-15) already did that once. It found a more general premise, but kept the shape "a row whose premise is a condition on A, W and B".
- `vestigial-review.md` §9.6 then stopped at a *form* obstruction. The exact criteria (Theorems 1.4 and 1.5 of the locality-classes answer) are conditions on maps out of A ⊗ W, and "no rule class of the kernel reads such premises". That obstruction is an artefact of the row's shape. The kernel does read conditions on maps out of A ⊗ W: an `inv` mark on a multimap's cells.

### 1.2 The general principle (proved)

**C1′** (`conjectures/gray-vs-cartesian.md`; researcher proof verified 2026-11-18). For all A, W ∈ Cat_ω, κ_{A,W} : A ⊗ W → A × W exhibits A × W as the localization of A ⊗ W at the images of the mixed generators x ⊗ y (dim x, dim y ≥ 1), along all maps Dⁱ → A and Dʲ → W. The same holds in every finite n, and for n factors.

So, for every target B with no premise at all:

```
Map(A × W, B)  ≃  { m : A ⊗ W → B  |  m inverts every mixed cell }.
```

This is the object-level form of "pseudo = L + marks" (spec §3.5). The project already uses C1′ for cells: the corrected C1″ is the reading of `ps*`, and Theorem 3.1 of `invertibility-markings.md` uses it.

### 1.3 The proposed rule

- **The mark.** A multimap m : (L, A, W, R ▸ B) has its **A|W gap marked**, written m ⊢ mix(A|W) inv, when every mixed cell across that gap is sent to an invertible cell. By the left and right rows this is a statement about the curried multimap (A, W ▸ L\B/R), so it is read in one gap, as the inv mode at time slots already is (`vestigial-review.md` §10). On a cell, with A = ⟦Dᵏ⟧, it is the `ps*` condition of C1″.
- **The row (×-out), with no premise:**
  ```
  row: H = (L, A × W, R ▸ B)   ≃   B' = { m : (L, A, W, R ▸ B) with mix(A|W) inv },     r(x) = x ∘ κ_{A,W}
  ```
  Soundness: C1′ applied to (A, W ▸ L\B/R). The mixed cells of a cut along κ are inverted, because κ inverts them (C1′, step 1). Every gap and the mirror image: × is symmetric, and "inverts the mixed cells" does not depend on orientation.
- **Clauses of the mark** (decidable, syntax-directed, each sound by a result already proved):
  1. *Target:* B (or L\B/R) is `grpd_{p+q}`, A is `linv_p` and W is `linv_q`. A mixed cell x ⊗ y has dimension dim x + dim y. If dim x < p or dim y < q, the factor is invertible. Otherwise the cell lands in dimension ≥ p + q. Soundness: Theorem 1.3 of the locality-classes answer says τ_{p+q−1}κ is an equivalence. With C1′, that means every map A ⊗ W → B into such a B inverts the mixed cells.
  2. *Source:* A or W is `grpd_1`. Soundness: Proposition 9.3 (κ is an equivalence) with C1′.
  3. *Declared:* a multimap variable declared with the gap marked.
  4. *Closure:* the mark is stable under substitution and under cuts into the other slots. Precomposition preserves inverted cells.
  
  Clauses 1 and 2 with (p, q) as in spec §9.6 are exactly the three premise forms of today's L-× row. So **L-× is derived**: (×-out) followed by clause 1 or 2.
- **Introduction with a witness** (proposal, same pattern as (GRPD-intro), `grpd-locality.md` §9). Give inverse data for m's value on the generic mixed cell, at generic cells of A and W, and get the mark. This covers what the clauses miss: Theorems 1.4 and 1.5 of the locality-classes answer, where locality depends on B's core or on the particular m. Its finitary form and its soundness are open in the same way (GRPD-intro)'s were before Lemma L. Owner: this thread.
- **The marked residual (for F8 at every target).** (×-out) gives maps *out of* A × W. The cartesian exponential also needs an object that represents the marked multimaps: W\^{mix}B, the residual of chapter 8 with its gap marked. It is the residual analogue of chapter 6's partially lax limits, which mark generators of the index. By C1″ it is the cartesian Fun(W, B) in Cat_ω, a sub-object of W\B that is not locally full in general (gray-vs-cartesian, researcher §7). With it, F8 is derived **for every B under L**, not only for `grpd_2` targets or `grpd_1` sources. Under P, F8 stops being a primitive too.

### 1.4 Comparison (standard 3)

| | Today: graded L-× row | (×-out) + gap mark |
|---|---|---|
| maps out of A × W into B | when A linv_p, W linv_q, B grpd_{p+q} | always: they are the multimaps with the gap marked |
| a pseudo-natural transformation h into a 2-category B, as a map D¹ × C → B | no | yes: a multimap (⟦D¹⟧, C ▸ B) with the gap marked is h, a `ps*` cell (C1″) |
| Cantor's diagonal ℕ × (ℕ\ℕ) → ℕ | yes | yes, with the mark from clause 1 or 2 |
| Theorems 1.4 and 1.5 (locality decided by B's core, or by the particular map) | not expressible: "no rule class reads such premises" | expressible: prove that the particular m inverts its mixed cells |
| F8, cartesian exponential | derived for `grpd_2` B, or a `grpd_1` source | derived for every B, given the marked residual |
| what is special | a row with a three-way premise on objects | one premise-free row (C1′), plus clauses of an `inv`-type mark |
| decidability | try the largest p, q | the same clauses, in the mark judgment |
| new kernel material | none beyond today | the gap mark (U1 instance), the marked residual |

The countermodels of §9.6 remain correct. They say (×-out) adds content, as L-× did. Their × and ⊗ are unrelated, so they are not models of (×-out) either.

### 1.5 Next steps (owner: this thread)

1. Independent check of §1.2–1.3: the clause soundness through C1′, cuts at every gap, and the marked residual against C1″'s corrected (not locally full) statement.
2. Spec §9.6 and chapter 8: replace the L-× row by (×-out) with the gap mark; add the marked residual; add the clauses to chapter 3's mark judgment.
3. Agda (standard 9): **done 2026-12-15, honesty review pending.** `Gray/Biclosed/ProdMarked.agda`, type-checked locally (Agda 2.6.3, `--safe`). `MixRow` is (×-out) with an abstract gap mark and no premise on A, W, B. `MixClauses` holds the graded clauses. `clauses⇒graded` derives FunSetsLoc's `LxGraded` (so every L-× premise form, via `graded⇒row`). `ExpMix` derives the cartesian exponential with ev, λ, β, η and uniqueness for **every** pair A, B from a marked residual (`MixRes`). It is 1-truncated over the abstract interface, as FunSets is. The fields' soundness is semantic (C1′, Theorem 1.3, Proposition 9.3) and is not proved in Agda, and no non-trivial instance is built.
4. The witnessed intro of the gap mark: a finitary form and its soundness.

## 2. `split`: one limit-closure argument for every atom

- **What Proposition 8.3 shows.** Saturated `ord` does not imply the equations of any *unconditional* entry-stable family containing the Split instances. So `split` cannot use Proposition 8.2's proof **as stated**.
- **What ParObsSplit's proof is** (local-marks-lax-limits answer, Part C §3–4). It is the same skeleton-wise entry induction as Proposition 8.2. The observations are the same two entry operations, postwhiskering and the cut-0 principal. There is one new input, the boundary lemma: entries of parallel transfors are parallel, given agreement on the lower skeleton.
- **The common form (Proposition 8.2′, sketch).** Let R be a relation on cells into the last object, closed under the two entry operations, and *reflected by genuine cone transfors*: if all generating entries of a transfor are related, so is the transfor. Then the mark "R holds at C" is closed under genuine lax limits over every finite computad, with any marking. The instances:
  - R = "is an identity" (`trunc n`, `ord`), by the transfor entry lemma;
  - R = "is invertible" (`grpd_k`, `iord`), by the transfor entry lemma;
  - R = "the observed pair is equal when actually parallel" (`split`), by detection plus the boundary lemma.
- So (T-lim) for all five atoms is one argument, with a per-atom stability check and a choice of which relation is reflected. Proposition 8.3 says only that `split`'s relation is the third kind, not the first two.
- **Open:** write 8.2′ with the reflection hypothesis stated exactly, and check that ParObsSplit's induction is literally an instance. Independent check. Agda: `Uniform/ObjectMarks.agda`'s `lim-innId`, `lim-innInv` and `lim-spl` would become one field. That needs the transfor model, which does not exist yet (`vestigial-review.md` §8.5). Owner: this thread.

## 3. The `iord`/`split`/`ord` menu

- **What r8 and r9 show.** The kernel cannot decide whether an arbitrary law set is admissible, and the admissible sets are not closed under unions. So "any law set, checked by the kernel" is not a decidable rule. That excludes one generalization, not every one.
- **Candidates:**
  - (a) *A decidable parametric family containing all three.* The inner-split-family answer (§10) says every subfamily of Split keeps the charge invariant. If every whiskering-closed subfamily of Split is admissible with decidable equality, the marks `split_F` (for such F) together with kill and invert would be a family with `split` at the top. The menu would then be three named points of one family.
  - (b) *Certified admissibility.* If admissibility is semi-decidable in the positive direction, a user could supply a certificate, as with (COH-cert). That depends on the exact complexity in r8, which has not been checked against this use.
  - (c) *Meets.* Non-closure under unions matters only for heads whose objects carry different marks. The kernel already handles those by the meet of their marks.
- **Next step:** read r8 and r9 for the exact statements behind (a) and (b), and attempt (a). If it stalls, it goes to the outbox as one general prompt (standards 11, 12). Owner: this thread.
