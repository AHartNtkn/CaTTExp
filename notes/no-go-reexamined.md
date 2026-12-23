# The "cannot be removed" items, re-examined (2026-12-15)

*Thread "Map what blocks simplifying the design". **Adopted into the spec 2026-12-15 after the independent check of §4, with its fixes:** S53 in ch. 8 and §9.6, S54 in §9.1, S55 in §2.3 and ch. 3. Anthony (2026-12-15), on `archive/simplification-blockers.md` §3: "'because each has a proof that it can't be removed' you prove that L-× can be generalized, so it must not be a very good proof." He is right. Each of those proofs shows something narrower: that the element is not derivable from the **other current rules**, or not from one **particular method**. None of them excludes a more general rule that has the element as a special case. This note says exactly what each proof shows, and gives the more general principle where one is visible. Standards 1, 3, 4.*

## 0. Result

| Element | What the proof actually shows | More general principle | Status |
|---|---|---|---|
| L-× (every premise form) | Not derivable from the other kernel rules, or from any intrinsic locality definition of `grpd_k` (filtered model 𝒬, Theorem 3.1) | **× is ⊗ plus marks.** A × W is the localization of A ⊗ W at its mixed cells (C1′, proved and verified 2026-11-18). One premise-free row: maps out of A × W are multimaps (A, W ▸ B) whose A|W gap is marked invertible. L-×'s three premise forms become three propagation clauses of that mark (§1) | proposal; **independent check 2026-12-15: holds, with fixes F1–F4 (§4.1)**; Agda `ProdMarked` reviewed PASS WITH FIXES (§4.2); spec to follow |
| `split`'s separate limit argument | No **unconditional** entry-stable family reads `split` while `ord` ⇒ `split` (Proposition 8.3) | One limit-closure argument for every atom, with the relation it preserves as a parameter: identity, invertible, or equal-when-parallel (§2) | argument level; **independent check 2026-12-15: holds, R_par is ParObsSplit's Part C (§4.3)** |
| The finite `iord`/`split`/`ord` menu | Arbitrary law sets: admissibility is undecidable and not r.e. (r8), and not closed under unions (r9). This excludes both kernel-decided and certificate-checked arbitrary laws | Inside Split both obstructions vanish: every selection F ⊆ Split is admissible by one invariant (inner-split-family answer §10), and the selections are closed under ∪ and ∩. So `split` becomes a parametric mark `split_F`, with today's `split` as its top (§3) | proposal; **independent check 2026-12-15: holds for schema selections; limit closure for every F, no restriction (§4.4)** |

`archive/simplification-blockers.md` §3 is corrected to match.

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

1. Independent check of §1.2–1.3: **done 2026-12-15, holds with fixes** (§4.1). The fixes are part of item 2.
2. Spec §9.6 and chapter 8: replace the L-× row by (×-out) with the gap mark; add the marked residual; add the clauses to chapter 3's mark judgment.
3. Agda (standard 9): **done 2026-12-15; independent honesty review PASS WITH FIXES, applied (§4.2).** `Gray/Biclosed/ProdMarked.agda`, type-checked locally (Agda 2.6.3, `--safe`). `MixRow` is (×-out) with an abstract gap mark and no premise on A, W, B. `MixClauses` holds the graded clauses. `clauses⇒graded` derives FunSetsLoc's `LxGraded` (so every L-× premise form, via `graded⇒row`). `ExpMix` derives the cartesian exponential with ev, λ, β, η and uniqueness for **every** pair A, B from a marked residual (`MixRes`). It is 1-truncated over the abstract interface, as FunSets is. The fields' soundness is semantic (C1′, Theorem 1.3, Proposition 9.3) and is not proved in Agda, and no non-trivial instance is built.
4. The witnessed intro of the gap mark: a finitary form and its soundness. **Proposed with soundness and exactness sketches (§1.6), pending independent check.**

### 1.6 The witnessed introduction (MIX-intro) [proposal; soundness and exactness at sketch level, 2026-12-15; independently checked, PASS with precisions (§4.5)]

This settles item 4 of §1.5 at sketch level. It follows the pattern of (GRPD-intro) (`grpd-locality.md` §9): one generic level, the higher cells reached by genericity of the surrounding objects, and Lemma L for the reduction.

**The rule.** Let m : (A, W ▸ Z). For blocks and for a general position, first curry L and R into the target (Z := L\(B/R)) and merge each block into one slot by the pair row; the mark is defined on that form (spec §8.1), so nothing is lost.
```
(MIX-intro)   Γ, X : ⋆, Y : ⋆, a : (X, ⟦D¹⟧ ▸ A), b : (⟦D¹⟧, Y ▸ W)   ⊢   w : (inverse data for sq(m; a, b), as in inv-intro)
              ─────────────────────────────────────────────────────────────────────────────────────────────
              Γ ⊢ m mix(A|W)
```
- n := m ∘ (a, b) : (X, ⟦D¹⟧, ⟦D¹⟧, Y ▸ Z), by two cuts. By the probe-pair row it is n° : (X, ⟦D¹ ⊗ D¹⟧, Y ▸ Z). **sq(m; a, b)** := n° restricted along ⟦σ_□⟧, where σ_□ : D² → D¹ ⊗ D¹ is the L substitution that picks the generating square (its 1-cell boundaries go to the two composites of the square's edges). So sq is a 2-cell at a time slot, (X, ⟦D²⟧, Y ▸ Z), and its `inv` is the existing reading at a time slot in any gap (spec §8.1: inv of the full currying (⟦D²⟧ ▸ X\(Z/Y))).
- X, Y, a, b are fresh generic variables and w is an explicit term of the extended context. This is the internal Lawvere-style ∀ that (GRPD-intro) uses (standard 5). No new judgment form, no definitional equation. The mark stays decidable in the same sense as (GRPD-intro): the derivation carries w.
- Why a and b have the D¹ next to the gap: the mixed cell that matters is e₁ ⊗ e₁ between the two time slots. With a : (⟦D¹⟧, X ▸ A) instead, X would sit between the two D¹ factors and the premise would itself be a gap mark.
- *Not Prop. 8.2's collapse* (marking-alternatives.md): the generic data a, b are cells *into* A and W, composed *before* m. A witness exists only when m's structure provides one. For a bare multimap variable m no witness exists, which is correct.

**Soundness [sketch].** Work in Campion's inductive or coinductively complete model (the same two as §4.1, F3). Suppose the premise holds, so for every X, Y, a, b the 2-cell sq(m; a, b) is invertible. Let x : Dⁱ → A and y : Dʲ → W with i, j ≥ 1. We show that m sends the top cell of x ⊗ y to an invertible cell.
1. *Collapses with D¹ at the gap.* Prop. 6.6(ii) of `ordinary-math.md` gives q_{1,k} : D¹ ⊗ Dᵏ → Dᵏ⁺¹ with e₁ ⊗ e_k ↦ e_{k+1}. Its odd dual gives q_{k,1} : Dᵏ ⊗ D¹ → Dᵏ⁺¹ with e_k ⊗ e₁ ↦ e_{k+1}: the duality (–)^op reverses the order of the Gray tensor and fixes the globes up to iso. (Directly: on Steiner complexes send e_k ⊗ 0 and e_k ⊗ 1 to e_k^∓ or e_k^±, by the parity of k, so that the chain map commutes with ∂; it sends basis elements to basis elements or 0.)
2. *Instantiate.* X := D^{i−1}, Y := D^{j−1}, a := x ∘ q_{i−1,1}, b := y ∘ q_{1,j−1}. (At i = 1, X = D⁰ is the unit and q_{0,1} is the unitor.)
3. *Two-sided Lemma L.* Let α : X ⊗ D² ⊗ Y → Z be invertible as a 2-cell of X\(Z/Y). Its transpose D² → X\(Z/Y) factors through σ₂ : D² → D¹ (completeness: invertible iff it extends along D² → D²_inv ≃ D¹). Transposing back, α ≃ α′ ∘ (X ⊗ σ₂ ⊗ Y). The map X ⊗ σ₂ ⊗ Y sends the top cell e_X ⊗ e₂ ⊗ e_Y to a degenerate cell (Steiner: a tensor with a degenerate factor is degenerate). So α's top cell is equivalent to an identity, hence invertible. This is §9.3′ Q1's argument with a residual on each side; it needs that X ⊗ – ⊗ Y preserves equivalences, which holds as in Q1.
4. *Chase the top cell.* σ_□ sends e₂ to e₁ ⊗ e₁. So the top cell of sq = n° ∘ (X ⊗ σ_□ ⊗ Y) is the image under n of e_{i−1} ⊗ e₁ ⊗ e₁ ⊗ e_{j−1}. Under a ⊗ b = (x ⊗ y) ∘ (q_{i−1,1} ⊗ q_{1,j−1}) this goes to the image of e_i ⊗ e_j, the top cell of x ⊗ y. By step 3 its image under m is invertible. ∎

The images along *all* globe maps x, y are covered, which is what the mark asks (S(A, W) of §4.1). Citations owed are exactly Q1's: completeness of the two Campion models, and that the Gray tensor of globes is Steiner's.

**Exactness [sketch].** The converse also holds: if m inverts the mixed cells, then every sq(m; a, b) is invertible. So the premise, read in a model with X, Y, a, b ranging over everything, is *equivalent* to the mark, and (MIX-intro) loses nothing semantically. Proof: by C1′, m ≃ m′ ∘ κ_{A,W}. Naturality of κ gives n ≃ m′ ∘ (a × b) ∘ κ_{P,Q} with P := X ⊗ D¹, Q := D¹ ⊗ Y. The transpose of κ_{P,Q} ∘ (X ⊗ σ_□ ⊗ Y) is a 2-cell of X\((P × Q)/Y) ≅ X\(P/Y) × X\(Q/Y) (the homs are right adjoints). Its first component is X ⊗ (π₁ ∘ σ_□) ⊗ !_Y, and π₁ ∘ σ_□ : D² → D¹ is σ₂ (the square's 2-cell goes to the identity on e₁). So the component factors through σ₂ and is an identity 2-cell; the second is the same. Hence the pair is an identity 2-cell, and sq is its image under the functor (m′ ∘ (a × b)) ∘ –, an identity, so invertible. ∎

**What it derives [sketch].** Each derivation builds w in the generic context.
- *Target clause at p = q = 1* (Z `grpd_2`). sq is a cell of hom-dimension 2 at a time slot with output Z, so it is `inv` by (OBJ-k) read in any gap (spec §8.1), and the inverse data are its (DES) projections.
- *Target clause at higher (p, q).* Not derived: the generic a, b range over all of A and W, and only Theorem 1.3 uses `linv_p` of A to bound the dimensions. The graded clause stays a clause. That is expected: the clause is a decidable shortcut, the intro is the general rule.
- *Source clause* (A `grpd_1`). a is a hom-dimension-1 cell at a time slot with output A, so `a inv` by (OBJ-k). The inverse of sq is the square of (a⁻¹, b), whiskered by the unit witnesses of a. This needs the Gray tensor's functoriality in each variable up to coherence cells (the square of a composite is the pasting of the squares; the square of an identity is an identity), which L's coherences provide at these shapes. Mirror for W `grpd_1`.
- *Declared and closure clauses* are unchanged.
- *Theorems 1.4 and 1.5 of the locality-classes answer* become instances: whenever the particular m or B's core gives a term inverse for the generic square, the mark follows. This is what the graded row could not express (§1.4, fourth line of the table).

**Open.** Independent check of this section; then spec §8.1 (replace "proposed and open"); Agda (abstract interface, as `Locality/GrpdIntro.agda`: the intro as a hypothesis, the derivations of the clauses above, a non-vacuity model). Owner: this thread.

## 2. `split`: one limit-closure argument for every atom

- **What Proposition 8.3 shows.** Saturated `ord` does not imply the equations of any *unconditional* entry-stable family containing the Split instances. So `split` cannot use Proposition 8.2's proof **as stated**.
- **What ParObsSplit's proof is** (local-marks-lax-limits answer, Part C §3–4). It is the same skeleton-wise entry induction as Proposition 8.2. The observations are the same two entry operations, postwhiskering and the cut-0 principal. There is one new input, the boundary lemma: entries of parallel transfors are parallel, given agreement on the lower skeleton.
- **Exact form (Proposition 8.2′, argument level).** Work in the setting of `vestigial-review.md` §8.2. An *observed pair family* P = (P_Γ) is a set of pairs (u, v) of cells of F_V(Γ), of positive hom degree, in homs into the last object. It is closed under applying either entry operation to both components. A *relation kind* R is one of: R_id (u is an identity, v unused), R_inv (u is invertible, v unused), R_par (u = v whenever u and v are actually parallel). The mark M_R(P) holds at C if every algebra map φ with φ(aₙ) = C sends every pair of P to an R-related pair. **Claim:** M_R(P) is closed under genuine lax limits over every finite computad, with any marking. **Proof:** induct over the skeleta of the indexing computad, as in Proposition 8.2. The entries of φ(u), φ(v) at a vertex or generator are φ′ of observed pairs at the vertex objects, and they are R-related there. For R_id and R_inv, the transfor entry lemma (all-shapes answer A.1–A.4) lifts the relation to the transfors. For R_par, detection (parallel transfors with equal entries are equal) and the boundary lemma (Part C §3: agreement on the (k−1)-skeleton makes the k-entries parallel) do the same. ∎
- **The common form, in words.** Let R be a relation on cells into the last object, closed under the two entry operations, and *reflected by genuine cone transfors*: if all generating entries of a transfor are related, so is the transfor. Then the mark "R holds at C" is closed under genuine lax limits over every finite computad, with any marking. The instances:
  - R = "is an identity" (`trunc n`, `ord`), by the transfor entry lemma;
  - R = "is invertible" (`grpd_k`, `iord`), by the transfor entry lemma;
  - R = "the observed pair is equal when actually parallel" (`split`), by detection plus the boundary lemma.
- So (T-lim) for all five atoms is one argument, with a per-atom stability check and a choice of which relation is reflected. Proposition 8.3 says only that `split`'s relation is the third kind, not the first two.
- **Open:** ~~check that ParObsSplit's induction is literally an instance; independent check~~ done 2026-12-15 (§4.3: it is, with R_par's reflection proved by the skeleton induction itself). Agda: `Uniform/ObjectMarks.agda`'s `lim-innId`, `lim-innInv` and `lim-spl` would become one field. That needs the transfor model, which does not exist yet (`vestigial-review.md` §8.5). Owner: this thread.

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
- *Limit closure (link with S54).* ~~Only for F closed under the entry observations.~~ **Corrected by the independent check (§4.4):** ParObsSplit_F is closed under genuine lax limits for **every** selection F. Its observed family is closed under the entry operations whatever F is, because the closure step only appends an observation; the observed pairs need not be F-instances.
- **Moved to metatheory (2026-12-16, S63, `archive/split-kernel-form.md`).** The parametric mark was adopted in the spec on 2026-12-15 and replaced the next day by one kernel mark `split`, with the family theorem (this section and §4.4) and a new degree-compactness theorem carrying the generality. Reasons: entailment between selections needs a description language with decidable inclusion, the mark lattice per object became infinite (spec Q3.3), and no development or model class needs a proper sub-selection as a hypothesis.
- *Open:* (i) ~~independent check of the §10 reading~~ done 2026-12-15 (§4.4: holds for selections of whole substitution schemas; decidable for every decidable F); (ii) ~~which selections are observation-closed~~ moot, since limit closure holds for every F (§4.4); (iii) the spec and Agda change. Owner: this thread.

### 3.3 What remains of the menu

- `ord` and `iord` kill and invert the inner letters. `split_F` equates the observed pairs of F when they are parallel. With S54 this is one grid: a relation (identity, invertible, equal-when-parallel) on a family of observed cells (inner letters, or Split_F).
- The grid has an empty corner: "the Split_F comparison cells are invertible" (an `isplit_F`). It would act on the mark judgment only, as `iord` does, since inverting creates loops. It needs a comparison cell between the two sides of a split law in V, and V has none, because Split's two sides are parallel and unrelated there. So `isplit_F` is not definable over V. This is a reason, not a gap.

## 4. Independent check (2026-12-15, thread "Check the (×-out) replacement for L-×")

*Checked against the sources, not against this note's summary of them: `conjectures/gray-vs-cartesian.md` (C1′ and the corrected C1″, researcher response and verification), `answered/gray-cartesian-locality-classes-2026-12-15.md` (Theorems 1.1–1.5), `vestigial-review.md` Proposition 9.3 and §10, spec §8.1, §8.3, §9.6, `archive/conjectures/answered/local-marks-lax-limits-2026-12-14.md` Part C, `archive/conjectures/answered/inner-split-family-2026-12-14.md` §§5–10.*

### 4.1 S53: (×-out) and the gap mark. Verdict: holds, with four fixes

**The row at every gap (holds).** By the left and right rows, (L, A × W, R ▸ B) ≃ (A × W ▸ L\(B/R)), and (L, A, W, R ▸ B) ≃ (A, W ▸ L\(B/R)). C1′ with target X = L\(B/R) gives Map(A × W, X) ≃ {m : A ⊗ W → X inverting S(A, W)}, where S(A, W) is the set of images of the mixed top cells u_p ⊗ u_q along *all* maps Dᵖ → A, D^q → W (p, q ≥ 1), not only along generators. The mark as §1.3 defines it, read on the full currying in one gap, is exactly this condition. So the row holds with no premise, for every L, R, including time slots in L or R. The mirror orientation holds because C1′ is stated for both orders and A × W ≅ W × A.

**Cells and "not locally full" (holds, and must be kept).** Cells between maps out of A × W are multimaps with a time slot in L or R. In the curried reading the slot sits inside the target L\(B/R), and an r-cell of D¹\B is invertible only if its endpoint components *and* its naturality component are. So a cell (⟦D¹⟧, A, W ▸ B) whose two endpoints are marked need not be marked: send a mixed 2-cell x ⊗ y to identities at both ends and the 3-cell u ⊗ x ⊗ y to a non-invertible θ. This is C1″'s B = I, C = D³ counterexample moved one gap over. The proposal's reading is already correct here. The spec must keep it: **(GB-dcut) for (×-out) and for the marked residual takes the mark on the cell b itself, with its slot inside the curried target, never on u⁻, u⁺ alone.** A rule that checks only endpoints would make the marked hom locally full, which C1″'s correction refutes.

**Clause soundness (holds).**
- *Clause 1.* Theorem 1.3 of the locality-classes answer: if every cell of A below dimension p and of W below q is invertible (A `linv_p`, W `linv_q`, finite p, q ≥ 1), then τ_{p+q−1}κ_{A,W} is an equivalence. So every map A ⊗ W → X with X ∈ Cat_{p+q−1} factors through κ, and κ inverts S(A, W) (C1′, step 1). Hence every such map inverts the mixed cells. The hypotheses match spec §3.1's `linv_p` and §3.3's `grpd_k` (= lies in Cat_{k−1}) exactly.
- *Clause 1 at a general gap reads B, not L\(B/R).* For B ∈ Cat_{k−1} and any L, R, L\(B/R) ∈ Cat_{k−1}, because τ_{k−1} is a monoidal localization (Campion Thm 3.14, Cor. 3.15), so Cat_{k−1} is an exponential ideal for both Gray homs. The time-slot case of spec §9.6 (B/Dᵏ ∈ Cat_{p+q−1}) is the special case. So the clause can test `B grpd_{p+q}` on the actual target and needs neither the (T-exp) certificate nor a mark on the residual.
- *Clause 2.* Proposition 9.3: κ_{A,W} is an equivalence when A or W is `grpd_1`. Then S(A, W) is already invertible in A ⊗ W, so every m inverts it, at every target. C1′ is not needed for this clause.
- *Clause 4 (closure).* A cut into an L or R slot changes the curried map by postcomposition with a restriction functor L\(B/R) → L′\(B/R′), and functors preserve invertible cells. A unary cut g : (A′ ▸ A) into the A slot maps S(A′, W) into S(A, W) or to identities, because S is taken along all globe maps. Both hold.
- *Wording, not substance.* The gloss "if dim x < p the factor is invertible" is not itself a proof: an invertible x does not obviously make x ⊗ y invertible in A ⊗ W. The proof is Theorem 1.3 (through the marking criterion, Theorem 1.1). And "exactly the three premise forms" should read "every premise form of the graded row" (clause 1 covers all finite (p, q); clause 2 is p = ∞ or q = ∞).

**L-× is derived (holds).** Spec §9.6's row is (A × W, S ▸ B) with S empty or one time slot in the last gap. It is (×-out) with L empty and R = S, plus clause 1 (or 2) read at B/S, which is in Cat_{p+q−1} by the exponential-ideal fact above.

**The marked residual against corrected C1″ (holds, with fix F1).** Representing the marked multimaps gives Map(X, W\^{mix}B) ≃ Map(W × X, B), so W\^{mix}B is the cartesian Fun(W, B) by Yoneda, as (20) of the C1′ response says. Its r-cells are marked (W, ⟦Dʳ⟧ ▸ B), and since S(W, Dʳ) contains the mixed cells on the faces of Dʳ, the mark tests the boundary faces, which is exactly the corrected C1″ (strong iff the adjunct inverts every mixed cell, faces included). It is a non-full sub-object of W\B, as §1.3 says. F8 then follows as in Agda `ExpMix`: ev from the counit by (×-out), λ from the swap on × plus representability, β, η, uniqueness from the two equivalences.

**Model scope (holds, with fix F3).** C1′'s proof uses Campion's cube density, which is proved for the *inductive* Cat_ω (2209.09376, §0.1), and every finite n. The coinductively complete model follows by the same step as finite n: its reflector L preserves the localization pushout, its tensor is L(A ⊗ W) and its inclusion preserves products (Campion Thm 3.14, Cor. 3.15; the same transfer is in the locality-classes answer, proof of Theorem 1.1). So (×-out) is sound in both models the spec names.

**Fixes (all go into the spec change, item 2 of §1.5):**
- **F1. The mark must be on block gaps, not only single gaps.** The marked residual's row at a general position reads (L, X, R ▸ W\^{mix}B) ≃ (W, L, X, R ▸ B) marked between W and the *block* (L, X, R). A single-gap mark sees only W|L. Likewise a multi-input cut g : (A₁, A₂ ▸ A) into the A slot turns mix(A|W) into a mark between the block (A₁, A₂) and W, which no single gap expresses, so clause 4 is closed only under unary cuts into A or W. Define mix(P|Q) for any two consecutive blocks P, Q of inputs: the full currying (⊗P, ⊗Q ▸ L\(B/R)) inverts S(⊗P, ⊗Q). It is sound by the same C1′ argument, reduces to §1.3's mark for singleton blocks, agrees with the pair row (U ⊗ V in one slot ↔ the block U, V), and makes clause 4 closed under every cut. This is the most general version (standard 4).
- **F2. (GB-dcut) reads the mark on the cell** (see "Cells" above).
- **F3. State the model scope** (inductive by proof, coinductive by transfer) in spec §9.6's semantics.
- **F4. Clause 1 tests B**, with the exponential-ideal justification; fix the two wording points.

Still open, unchanged: the witnessed intro of the gap mark (§1.3, item 4 of §1.5; owner thread "Map what blocks simplifying the design").

### 4.2 S53 Agda: `Gray/Biclosed/ProdMarked.agda` (PR 898). Verdict: PASS WITH FIXES

- Type-checked locally, Agda 2.6.3, with the library's `--safe` flag. No `postulate`, no pragmas, nothing imported that postulates (FunSets, FunSetsLoc, Model checked).
- The statements match the claims: `clauses⇒graded` really produces FunSetsLoc's `LxGraded`, and `ExpMix` gives ev, λ, β, η and uniqueness at every pair from `MixRow` + `MixRes`. `MixRow.unK-l` has no premise, which is stronger than `ContrLoc`'s and sound (x ∘ κ is always marked).
- What the module does not show, now stated in its header and here: (a) the derivation of L-× is a repackaging, since `mix-graded` is `LxGraded.loc` in pointwise form; the content is in the fields, whose soundness is §4.1, on paper. (b) It covers only binary multimaps with L, R empty and no time slot, 1-truncated, so neither the row at every gap nor the cell-level mark (F2) nor block gaps (F1) are represented. (c) No instance is built.
- Fixes applied: the header states (a)–(c); the module is added to `archive/agda/src/Everything.agda`.

### 4.3 S54: Proposition 8.2′. Verdict: holds; the R_par case is Part C §3–4

- P_Split = observation words (postwhiskering by a 1-cell, cut-0 principal with the previous value moving, same auxiliaries on both sides) applied to contextual Split pairs. It is closed under the two entry operations, because the closure step only appends a letter. M_{R_par}(P_Split) is ParObsSplit (Part C §1).
- The induction of 8.2′ is Part C §4 step by step: vertex entries q_v ▷ a, q_v ▷ b are parallel by functoriality and are observed pairs, so the vertex mark equates them; at a k-generator the entries are E(a, λ_α), E(b, λ_α), observed pairs again, made parallel by the boundary lemma (Part C §3) once the lower skeleton agrees; detection by the genuine cone isomorphism concludes; the empty computad is immediate; markings only restrict cones.
- One precision for the "common form": for R_par, "reflected by genuine cone transfors" is not a per-entry check. It is a lemma proved by the skeleton induction itself (detection plus the boundary lemma), because the k-entries are parallel only after the lower entries are equal. R_id and R_inv are Proposition 8.2 with v unused. The boundary lemma's caveat about auxiliary heads (Part C §3, last paragraph) carries over unchanged.

### 4.4 S55: `split_F`. Verdict: the reading holds with one condition; the limit-closure restriction is not needed

- **Admissibility of every F (holds for schema selections).** Re-reading §§5–8: charge conservation (requirements 1, 2) holds for any subset of the split equations; directedness (requirement 3) survives fewer replacements (§10); requirement 4 holds because every split law is already true in the Gray and strict quotients, so (V + F)/inner ≅ V/inner by the same universal-property argument (§5); the guard argument of §5 uses only positivity of charges. **Condition:** requirement 5 (substitution closure) uses that "every added equation is a full typed substitution schema" (§8). So F must be a set of *schemas* (side, cut, degree, each with all its substitution instances), not an arbitrary set of instances. The proposed selection language (sides, cut sets, degree ranges) satisfies this.
- **Decidability for every decidable F (holds, in-house extension).** The answer states it only for its two examples. In the equality algorithm (§7.3) only step 5 depends on F: the edges are the F-instances among finitely many candidates, and an instance determines its side, cut and degree, so the edge list is computable when membership in F is. Reachability (§8) has the same shape. So decidability is uniform in decidable F.
- **Unions (holds).** A union of schema selections is a schema selection, admissible by the same invariant; this does not contradict r9 Response 4, which concerns arbitrary laws.
- **Limit closure needs no condition on F (correction).** Define ParObsSplit_F as Part C's predicate with contextual F-pairs in place of Split pairs. The observed family is all observation words on F-pairs, which is closed under the entry operations for *every* F, since closure only appends a letter. The other inputs of Part C hold for every F ⊆ Split: `ord` ⇒ ParObsSplit_F (each side has identity image in the Gray quotient), ParObsSplit_F ⇒ (I)_F (empty word), and every V + F object satisfies it. So by §4.3, ParObsSplit_F is closed under every genuine finite lax limit, with any marking, for every selection F, degree-bounded ones included. That a principal raises degree is irrelevant: the observed pairs need not be F-instances. §3.2's "limit closure only for observation-closed F" is withdrawn; with the ParObsSplit_F reading, (T-lim) holds for every `split_F`. (Under the plain equational reading (I)_F, limit closure is not known even for F = Split, which is why ParObsSplit is the reading.)

### 4.5 S53: (MIX-intro), §1.6. Verdict: sound and exact at sketch level; PASS with four precisions

*Checked against `grpd-locality.md` §9.3′ Q1, `ordinary-math.md` Proposition 6.6(ii), `conjectures/gray-vs-cartesian.md` (C1′ and its verification), spec §8.1 and the §8.3 row table.*

**Setup (holds).** The probe-pair row (spec §8.3) turns n = m ∘ (a, b) into n° : (X, ⟦D¹ ⊗ D¹⟧, Y ▸ Z). sq is a 2-cell at a time slot, and its `inv` is the existing any-gap reading of spec §8.1. Currying L, R into Z and merging blocks by the pair row agrees with the block-gap definition (F1, §4.1). The premise has no new judgment form, and its genericity in X, Y, a, b is the same as (GRPD-intro)'s.

**Soundness (holds).**
- *The collapse q_{k,1} : Dᵏ ⊗ D¹ → Dᵏ⁺¹ exists.* I checked it directly on Steiner complexes, with ∂(x ⊗ y) = ∂x ⊗ y + (−1)^{dim x} x ⊗ ∂y. Send e_k ⊗ e₁ ↦ e_{k+1}. Send e_k ⊗ 1 ↦ e_k⁺ and e_k ⊗ 0 ↦ e_k⁻ for k even, and the reverse for k odd, so that (−1)^k(f(e_k ⊗ 1) − f(e_k ⊗ 0)) = e_k⁺ − e_k⁻. Send x ⊗ 0, x ⊗ 1 ↦ x and x ⊗ e₁ ↦ 0 for the lower cells x.
  - This commutes with ∂. On x ⊗ e₁ with dim x < k, both sides are 0, since (−1)^{dim x}(x − x) = 0.
  - It sends basis elements to basis elements or 0, so it is an ω-functor by Steiner's theorem.
  - q_{1,k} is Proposition 6.6(ii) as stated.
- *The instantiation is well typed.* a = x ∘ q_{i−1,1} : (D^{i−1}, ⟦D¹⟧ ▸ A) and b = y ∘ q_{1,j−1} : (⟦D¹⟧, D^{j−1} ▸ W). At i = 1 or j = 1 the collapse is the unitor.
- *The two-sided Lemma L holds.* It is §9.3′ Q1 applied to the object X\(Z/Y). Invertibility of the transpose D² → X\(Z/Y) gives a factorization through σ₂, by completeness of the model. Transposing back gives α ≃ α′ ∘ (X ⊗ σ₂ ⊗ Y). The top atom e_X ⊗ e₂ ⊗ e_Y goes to a chain that is 0 in its own degree, which is an identity cell. So the top cell of sq is an identity of Z, hence invertible in Z, which is where the mark reads it (the curried target, §4.1).
- *The top cell is chased correctly.* σ_□(e₂) = e₁ ⊗ e₁, and the Gray tensor of two functors acts on atoms factorwise, so (q_{i−1,1} ⊗ q_{1,j−1})(e_{i−1} ⊗ e₁ ⊗ e₁ ⊗ e_{j−1}) = e_i ⊗ e_j. The images run along every globe map x, y, which is the full family S(A, W).

**Exactness (holds, as a semantic statement).**
- *The factorization holds.* m ≃ m′ ∘ κ_{A,W} by C1′. Naturality of κ gives κ_{A,W} ∘ (a ⊗ b) = (a × b) ∘ κ_{P,Q}.
- *The product split holds.* X\(–/Y) is a right adjoint, so X\((P × Q)/Y) ≅ X\(P/Y) × X\(Q/Y).
- *The first component is a collapse.* It is (P ⊗ !_Q) ∘ (X ⊗ σ_□ ⊗ Y) = X ⊗ ((D¹ ⊗ !) ∘ σ_□) ⊗ !_Y. The projection D¹ ⊗ D¹ → D¹ sends e₁ ⊗ e₁ to a degenerate cell and both boundary paths to e₁, so (D¹ ⊗ !) ∘ σ_□ = σ₂.
- *Both components factor through σ₂, so the pairing does.* The transpose of sq is postcomposition by m′ ∘ (a × b) applied to that pairing, by naturality of the adjunction. So sq is an identity 2-cell.

**Derivations (hold at sketch level).**
- *Target clause at (1, 1).* This is (OBJ-k) at a time slot in any gap, with the output tested on the actual target B (F4).
- *Source clause.* `a inv` follows by (OBJ-k) with A `grpd_1`. Then sq(a⁻¹, b) pasted with sq(a, b) is sq of a ∘ a⁻¹ ≅ 1, up to whiskering. The square at an identity edge is 1 ⊗ e₁, which is degenerate. This gives both one-sided inverses. The pasting law for the square of a composite holds strictly in Steiner's tensor (D¹ ∪_{pt} D¹ ⊗ D¹ is two squares pasted). The kernel needs L's coherence at that shape, which the sketch says L provides.
- *The higher-(p, q) clause is not derived.* §1.6 says so honestly. It stays a clause.

**Precisions (no change to the verdict):**
- **P1.** Exactness is about the premise read in a model, with X, Y, a, b ranging over everything. It does not say that a term w exists whenever the mark holds. A mark that holds with no witnessing term is still available through the declared and closure clauses, as for (GRPD-intro). §1.6's "loses nothing semantically" is correct with this reading. Spec text should say "semantically exact", not "complete".
- **P2.** One of the two citations §1.6 lists as owed is already discharged. "Campion's tensor of globes is Steiner's" is step 1 of the C1′ verification (`gray-vs-cartesian.md`: Campion Example 3.2, Cor. 3.5). Only completeness of the two models (invertible iff the cell extends along σ_k) remains as a citation, shared with Q1.
- **P3.** The parity rule for q_{k,1} is now written out above. The "odd dual" route is right too, but the direct map is the one to cite.
- **P4.** The source-clause derivation needs the pasting and identity laws for the generic square at the shapes (D¹ ∘ D¹) ⊗ D¹ and 1 ⊗ D¹ as L coherences. That is the natural first target for the Agda encoding of the intro (§1.6, Open).
