# The "cannot be removed" items, re-examined (2026-12-15)

*Thread "Map what blocks simplifying the design". Anthony (2026-12-15), on `simplification-blockers.md` §3: "'because each has a proof that it can't be removed' you prove that L-× can be generalized, so it must not be a very good proof." He is right. Each of those proofs shows something narrower: that the element is not derivable from the **other current rules**, or not from one **particular method**. None of them excludes a more general rule that has the element as a special case. This note says exactly what each proof shows, and gives the more general principle where one is visible. Standards 1, 3, 4.*

## 0. Result

| Element | What the proof actually shows | More general principle | Status |
|---|---|---|---|
| L-× (every premise form) | Not derivable from the other kernel rules, or from any intrinsic locality definition of `grpd_k` (filtered model 𝒬, Theorem 3.1) | **× is ⊗ plus marks.** A × W is the localization of A ⊗ W at its mixed cells (C1′, proved and verified 2026-11-18). One premise-free row: maps out of A × W are multimaps (A, W ▸ B) whose A|W gap is marked invertible. L-×'s three premise forms become three propagation clauses of that mark (§1) | proposal; soundness of the row and the clauses proved from verified results; spec and Agda to follow |
| `split`'s separate limit argument | No **unconditional** entry-stable family reads `split` while `ord` ⇒ `split` (Proposition 8.3) | One limit-closure argument for every atom, with the relation it preserves as a parameter: identity, invertible, or equal-when-parallel (§2) | sketch; needs an independent check |
| The finite `iord`/`split`/`ord` menu | Arbitrary law sets: admissibility is undecidable and not r.e. (r8), and not closed under unions (r9). This excludes both kernel-decided and certificate-checked arbitrary laws | Inside Split both obstructions vanish: every selection F ⊆ Split is admissible by one invariant (inner-split-family answer §10), and the selections are closed under ∪ and ∩. So `split` becomes a parametric mark `split_F`, with today's `split` as its top (§3) | proposal; needs an independent check of the §10 reading |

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
- **Exact form (Proposition 8.2′, argument level).** Work in the setting of `vestigial-review.md` §8.2. An *observed pair family* P = (P_Γ) is a set of pairs (u, v) of cells of F_V(Γ), of positive hom degree, in homs into the last object. It is closed under applying either entry operation to both components. A *relation kind* R is one of: R_id (u is an identity, v unused), R_inv (u is invertible, v unused), R_par (u = v whenever u and v are actually parallel). The mark M_R(P) holds at C if every algebra map φ with φ(aₙ) = C sends every pair of P to an R-related pair. **Claim:** M_R(P) is closed under genuine lax limits over every finite computad, with any marking. **Proof:** induct over the skeleta of the indexing computad, as in Proposition 8.2. The entries of φ(u), φ(v) at a vertex or generator are φ′ of observed pairs at the vertex objects, and they are R-related there. For R_id and R_inv, the transfor entry lemma (all-shapes answer A.1–A.4) lifts the relation to the transfors. For R_par, detection (parallel transfors with equal entries are equal) and the boundary lemma (Part C §3: agreement on the (k−1)-skeleton makes the k-entries parallel) do the same. ∎
- **The common form, in words.** Let R be a relation on cells into the last object, closed under the two entry operations, and *reflected by genuine cone transfors*: if all generating entries of a transfor are related, so is the transfor. Then the mark "R holds at C" is closed under genuine lax limits over every finite computad, with any marking. The instances:
  - R = "is an identity" (`trunc n`, `ord`), by the transfor entry lemma;
  - R = "is invertible" (`grpd_k`, `iord`), by the transfor entry lemma;
  - R = "the observed pair is equal when actually parallel" (`split`), by detection plus the boundary lemma.
- So (T-lim) for all five atoms is one argument, with a per-atom stability check and a choice of which relation is reflected. Proposition 8.3 says only that `split`'s relation is the third kind, not the first two.
- **Open:** write 8.2′ with the reflection hypothesis stated exactly, and check that ParObsSplit's induction is literally an instance. Independent check. Agda: `Uniform/ObjectMarks.agda`'s `lim-innId`, `lim-innInv` and `lim-spl` would become one field. That needs the transfor model, which does not exist yet (`vestigial-review.md` §8.5). Owner: this thread.

## 3. The `iord`/`split`/`ord` menu

### 3.1 What r8 and r9 show, exactly

- r8 Response 1: admissibility of a finite *signature extension* is undecidable (Adian–Rabin). On the original signature, the set of single Horn laws whose addition to T₁₂ is admissible is **co-r.e.-hard**.
- r9 Response 4: admissibility over V is not closed under finite unions.
- Consequences for generalizations of the menu:
  - "Any law set, decided by the kernel" is excluded.
  - "Any law set, with a user-supplied admissibility certificate" (§0's candidate (b)) is excluded as well. A co-r.e.-hard set is not r.e., so no sound and complete positive certificate system exists. That rules out a second generalization, not every generalization.
  - Both results are about **arbitrary** law sets. Neither applies inside a family that has one common admissibility invariant.

### 3.2 Inside Split, both obstructions disappear

The inner-split-family answer (verified 2026-12-14, S48(a)), §10: *"The proof works with the new charge table even if some split schemas are omitted: the existing equations still preserve charge, and fewer allowed replacements preserve the same directedness invariant."* It proves V + Split admissible, and the same proof covers every selection F ⊆ Split of split schemas. Hence:
- **Every** V + F with F ⊆ Split is admissible, by one invariant. The answer states the left-only and degree-≤ 6 selections explicitly.
- The selections are closed under unions and intersections, since a union of subfamilies of Split is again one. So r9's non-closure does not arise.
- For an effective (decidable) selection, the answer says the finite equation enumeration stays effective, so equality and reachability stay decidable. It states this for its two examples. The uniform statement for every decidable F is the reading to check.

**Proposal (S55).** Replace the single mark `split` by a parametric mark `split_F`, where F ranges over a decidable language of split-schema selections (for example: sides ⊆ {left, right}, a set of inner cuts, a degree range). `split` is the top element F = Split. The entailments are `split_F ⇒ split_G` for G ⊆ F, and `ord` ⇒ `split_F` for every F. A head whose objects carry different marks uses the meet, which is again a selection.
- *Why this does not reverse S48.* S48 removed `lsplit`/`rsplit` because the two degree-4 splits came from T₁₂ and were not canonical. It removed option D because admissibility of arbitrary laws is undecidable. The parametric family is option C (one mark for the whole composite-crossing family), taken in its most general version (standard 4). That is the version S48's own overturn condition points to. It does not bring back T₁₂'s two named laws as special atoms.
- *Limit closure (link with S54).* ParObsSplit_F is closed under genuine lax limits whenever F is closed under the two entry observations, postwhiskering and the cut-0 principal. The proof is Part C with F in place of Split. A degree-bounded selection is **not** closed under the observations, since a principal raises the degree. So the marks that act through limits (T-lim) are the observation-closed selections, and the others act on acceptance only. That is a real restriction, with a reason.
- *Open:* (i) an independent check of the §10 reading: admissibility of every F ⊆ Split, and decidability for every decidable F; (ii) which natural selections are observation-closed (left-only, right-only, cuts ≥ c are the candidates); (iii) the spec and Agda change. Owner: this thread.

### 3.3 What remains of the menu

- `ord` and `iord` kill and invert the inner letters. `split_F` equates the observed pairs of F when they are parallel. With S54 this is one grid: a relation (identity, invertible, equal-when-parallel) on a family of observed cells (inner letters, or Split_F).
- The grid has an empty corner: "the Split_F comparison cells are invertible" (an `isplit_F`). It would act on the mark judgment only, as `iord` does, since inverting creates loops. It needs a comparison cell between the two sides of a split law in V, and V has none, because Split's two sides are parallel and unrelated there. So `isplit_F` is not definable over V. This is a reason, not a gap.
