# Independent check of `residuals-unary.md` §2–§4, §6 (ledger S40(i)), and honesty review of PR 1067

*Thread "Check the multimap-free residuals", 2026-12-16. This reviewer did not write the note. Version checked: `notes/residuals-unary.md` as merged in PR #1065 (commit 81bac40d). Read against spec ch. 8 (§8.0–8.4), `chapter8-brep.md` §2, §7.1–7.2, §7.8–7.9, `primitive-audit.md` §4.1, and `archive/agda/src/CaTTExp/Binder/Multimap.agda`.*

## Verdict

| Claim | Verdict |
|---|---|
| Prop. 2.1 (swap pair does not fix the Gray residual) | **Passes once (SW)'s higher clauses are restricted to maps and invertible cells (R6).** With directed higher clauses neither the Gray nor the cartesian hom satisfies (SW). |
| Prop. 2.2 (swap pair cannot derive functoriality) | **Not proved as labelled (R7).** The argument is a sketch. It is not load-bearing. |
| §3, ccoh and readback | **Incomplete as a definition (R2, R3, R4, R5).** The curried form κ is defined only for types with at most one time slot. Marks are not covered: no clause for ccoh outputs, gap marks, C1′, (×-out), \ᵐ. "Up to the checker's equations" is undefined. Soundness with read-back boundaries is not argued. |
| Prop. T (S1 ≃ S2^cl) | **Not established as stated.** It is plausible at argument level for the fragment with at most one time slot and no gap marks, given R4 and R5. Multi-slot types (mixed cells), marks and S1′'s BREP instances with list apices are not translated (R2, R3, R9). |
| §6, (a′) derived from ccoh | **Does not pass as a derivation from ccoh with the current checker (R1).** Step 4 needs a ccoh instance whose admissibility, on the only route found, is the probe-pair row at (D¹, Dⁿ). The spec removed that row from the template set and now derives it *from* (a′). With GB-probe kept in ccoh's checker (as in the Agda `Gray/Biclosed`), §6 goes through. Then (a′)'s content has moved into the checker's templates, not gone away. So "S78(e) is moot under S2^cl" does not follow. |
| §0 item 2 (Manzyuk precedent) | **Correct, with a scope note (R8).** The precedent covers one-sided closed structure, not the biclosed case. |
| PR 1067, `Binder/ClosedExamples.agda` | **Honesty review: pass** (§H). |

What survives: S2^cl is a coherent proposal for the single-slot fragment. The Eilenberg–Kelly maps, A\g and their level-0 structure are mm/ccoh instances (confirmed in Agda by PR 1067). No S43(b)-style functor former is needed for them. The two claims that make S2^cl better than S1′ in the comparison table ("one cell notion", "(a′) is a ccoh consequence") are the ones that do not hold as stated.

---

## R1. §6 step 4 conflates two cell structures (major)

Step 4 claims ccoh_{x.c(x)}(π ∘ κ_n) ≅ ccoh_{x.c(x)}(ê) as "ccoh applied to the invertible (n+1)-cell β as a cell entry (GB-cut at level n+1 with an inv ball)". As a ccoh instance this is:
- Φ = (x₀, x₁ : n-cells of 𝒦(W, T), β : invertible (n+1)-cell x₀ ⇒ x₁), with W := T/⟦Dⁿ⟧;
- type: a 1-cell c(x₀) ⇒ c(x₁) of 𝒦(W, T/⟦Dⁿ⟧);
- side condition: infer must derive, over Φ♮ = (x₀, x₁ : (W, ⟦Dⁿ⟧ ▸ T), β : (W, ⟦Dⁿ⁺¹⟧ ▸ T) inv), a cell of type (W ▸ T/⟦Dⁿ⟧) at a fresh slot ⟦D¹⟧, i.e. (W, ⟦D¹⟧ ▸ T/⟦Dⁿ⟧) ≃ (W, ⟦D¹⟧, ⟦Dⁿ⟧ ▸ T).

Here c is the right row with A := ⟦Dⁿ⟧. In that row x is a level-0 multimap of type B = (W, ⟦Dⁿ⟧ ▸ T), with ⟦Dⁿ⟧ as a data input. A cut ball of level 1 for that row is a cell of B at a fresh slot ⟦D¹⟧ in some gap of B: a two-slot multimap such as (W, ⟦D¹⟧, ⟦Dⁿ⟧ ▸ T). β is instead a one-slot globular cell (W, ⟦Dⁿ⁺¹⟧ ▸ T), an (n+1)-cell of the hom in which x is an n-cell. "GB-cut at level n + 1" of the right row would give an (n+1)-cell between maps W → T/⟦Dⁿ⟧, not the 1-cell step 4 needs.

To turn β into a ball of the right level-1 type, the only template route found is: restrict β's slot along the collapse σ : D¹ ⊗ Dⁿ → Dⁿ⁺¹ (an L substitution), giving (W, ⟦D¹ ⊗ Dⁿ⟧ ▸ T). Then split the slot with the probe-pair row, giving (W, ⟦D¹⟧, ⟦Dⁿ⟧ ▸ T), and apply (GB-dcut) or (GB-cut) of the right row. The collars are exact, since σ restricted to the ends of D¹ is s, t. The probe-pair row is GB-probe. Spec §8.0 item 3 and §8.2 removed it from the primitive templates, and `chapter8-brep.md` §7.9 derives it from (a′). The audit's diagnosis (`primitive-audit.md` §4.1) is exactly this step: turning a globular cell of the hom into a cell of the multimap space where x is a point. The note's §6 says S2^cl removes the "second cell notion". But the side condition runs a checker whose cut balls are slot-inserted cells, so that notion is still there, inside ccoh.

Consequences:
- If ccoh's checker is the current spec's (no probe templates), step 4 is unjustified, and §6 is circular if probe is supplied through (a′).
- If ccoh's checker keeps the probe-pair templates (the Agda `Gray/Biclosed` still has p primitive), §6 goes through. But then S2^cl replaces the (a′) clause by GB-probe templates inside ccoh's side condition. §7.9 already showed the two are equivalent. This may still be a better rule class: a template in a coh-style side condition, not a separate `inv` clause. But it is a relocation, not a derivation.
- S78(e) is not moot. Its S2^cl form is: are the probe-pair templates needed in ccoh's checker, or does ccoh without them (with INIT, lim and the horn form) derive them? That has the same shape as the open question in S1.
- §0 item 4, the §7 table rows "Separate `inv` clauses" and "Cell notions between maps W → T: one", and worked example 5 need restating accordingly.

Also: §6 steps 3–5 use cross-hom kernel composites (c(x) ∘ y, x ∘ y, π ∘ κ_n) in ccoh types. These are outside §3.2's readback domain, which allows only L's coherences inside one hom. §7 "What would overturn" item 2 says so itself. Readback must be extended at least to composition of maps and whiskering of a cell by a map, both read as planar substitution. That extension looks routine. Horizontal composites of two positive-dimensional cells across objects are not routine: they read back to two-slot multimaps, which is R2's problem.

**Repair asked of the author thread:** either exhibit an `infer` derivation of step 4's instance without probe templates, or restate §6 as "(a′) follows from ccoh whose checker includes GB-probe", and restate §0 item 4, §7 and §8 (S78(e) not moot).

## R2. The curried form is undefined for several time slots (major)

§3.1 defines κ only for "a multimap type with at most one time slot". Under one sort, spec §8.1 calls every input holding a representable ⟦Θ⟧ a time slot. So these S1 types have no curried form: mixed cells (X, ⟦Dᵐ⟧, Y, ⟦Dⁿ⟧ ▸ Z), (MIX-intro)'s sq(t; a, b), probe-pair instances, and the level ≥ 1 cut balls of any row whose type already holds a slot. Treating all but one ⟦Dᵏ⟧ as data inputs is possible, but the choice changes the kernel type. (W, ⟦Dⁿ⟧ ▸ T) can be an n-cell of 𝒦(W, T), a map ⟦Dⁿ⟧ → W\T, or a map W → T/⟦Dⁿ⟧. In S2^cl these are related only through INIT's higher clause, Λ, and (for the cells between them) R1's content. Prop. T (i)–(iii) are argued only for the one-slot fragment. Worked example 6 asserts a ccoh comparison between an n-cell of 𝒦(⟦Dᵐ⟧, T) and an m-cell of 𝒦(⊤, T/⟦Dⁿ⟧). Those inhabit different types, so it is ill-typed as written.

**Repair:** fix a canonical κ for every type (e.g. the rightmost representable input is the slot, all others data). State the comparison between choices as a lemma, with its proof or its dependence on GB-probe. Restate Prop. T for the fragment actually covered, or extend it.

## R3. Marks are not covered (moderate)

Not stated: (a) a mark clause for ccoh outputs, i.e. when an instance is `inv` (presumably iff the checker's goal is an invertible goal, ε or a cut on an `inv` ball). Prop. T (iv) and §6 step 4 ("the mark carries") depend on it. (b) gap marks mix(P|Q). Their definition uses the full currying (⊗P, ⊗Q ▸ L\(Z/R)), a two-input type, and "mixed cells", which are two-slot. (c) C1′, which is phrased with a multimap entry μ(X, m : (A, W ▸ X) mix(A|W)), and the (×-out) and marked-evaluation rows. The §7 table lists C1′ as kept in S2^cl without saying what it becomes. §5 points to \ᵐ but not to the marks.

## R4. "Up to the checker's equations" (moderate)

§3.3 says both boundaries of a flattening or comparison instance "read back to the same biclosed term up to the checker's equations". GB-dec has no equational theory: it matches templates up to renaming and builds r(c) syntactically. If the side condition compares read-back terms modulo the rows' β/η, that is definitional β/η inside type checking (project standard 5), and the decidability claim then needs a normalization procedure that is not given. **Repair:** readback must produce terms that are compared syntactically (up to renaming). The places where uncurrying is inserted then carry explicit ε cells, as instances. Also record that ccoh's side condition inspects the structure of nested heads in its type, which coh's support check does not. That bears on the table's "matches published CaTT rule classes: yes".

## R5. Soundness with read-back boundaries (moderate)

"Soundness … unchanged from S1" skips one step. A ccoh instance's type has boundaries that are kernel terms. In a model, the chosen filler must have those terms' interpretations as boundaries, not the checker's own boundary cells, and the two agree only up to invertible cells. This is condition (b) of Proposition C′ (`limits-free-soundness.md` §10.1): choices in dependency order, fillers with prescribed boundary, typically from relative lifting with `glue` collars. It looks fillable but is not argued.

## R6. Prop. 2.1 needs (SW) restricted to maps and invertible cells (minor; conclusion survives)

With "higher clauses" read as BREP's (Λ on W ⊗ Dᵏ), the Gray residuals fail (SW): k-cells of 𝒦(W, A\C) are (A, W, ⟦Dᵏ⟧ ▸ C), those of 𝒦(A, C/W) are (A, ⟦Dᵏ⟧, W ▸ C), a different gap. This is spec §8.3's own counterexample to the naive bijection. The cartesian homs fail too. On maps and invertible cells (the underlying ∞-groupoids) both hold, and the proof given is a proof of that. Restate (SW) that way. The conclusion (the swap pair does not determine the Gray residual) stands.

## R7. Prop. 2.2 is a sketch (minor; not load-bearing)

The proof inspects only rules with a residual in the conclusion. A map A\C → A\C′ can also factor through other objects (limits, INIT objects, composites). Excluding those needs an induction over all kernel rules (a cut-elimination-style argument) or a countermodel. Relabel as [sketch].

## R8. Manzyuk's theorem is one-sided (minor)

arXiv:0904.3137 / TAC 26 (2012) no. 5: the 2-category of Eilenberg–Kelly closed categories is equivalent to a full 2-subcategory of closed multicategories (those with a unit object). Closedness there is one-sided. The biclosed case needed here, with the compatibility (A\C)/B ≅ A\(C/B), is not covered by the citation. The citation is still a fair precedent for one residual. The UVZ citation (arXiv:2101.03809, skew prounital closed categories) is correct.

## R9. Prop. T and S1′'s BREP instances (minor)

The spec's chapter 8 is now S1′: BREP read in the multimap judgment, with list apices (E1) and multimap entries (E2). Prop. T translates the chapter 8 templates but not (E1)/(E2) instances in general, e.g. ⊗ = μ(X, m : (U, V ▸ X)) or bound contexts with multimap entries. Curried, these put X under a residual in a BREP target, which is §5's positivity extension. Prop. T should either include §5's extension as a hypothesis or restrict its claim to the template fragment.

---

## §H. Honesty review of PR 1067 (`archive/agda/src/CaTTExp/Binder/ClosedExamples.agda`)

**Verdict: pass.** Merge is fine from the honesty side.

- **Type-checked locally:** Agda 2.6.3 with the library's `--safe` flag (from `cattexp.agda-lib`). Checked on the PR head (branch `claude/project-thread-1zn9b6`): no errors, no unsolved metas, 22 s.
- **No postulates or escapes:** none in the module or in the modules it imports from `Binder/` and `Gray/Biclosed/` (searched for postulate, TERMINATING, NON_TERMINATING, trustMe, type-in-type, NO_POSITIVITY). `--safe` would reject them anyway.
- **The checks are real:** `L-ty`, `Ag-ty` are `refl` proofs that the kernel's `infer` returns the stated arrow type. `mmApp` goes through `sideM`, which calls `mmTy`, which runs `Gray.Biclosed.Typing.infer` on the head's own term after the well-formedness and scope checks. `L-wf`, `Ag-wf` re-check the inferred type with `checkTy`. Two mutation tests: replacing (X\Y) by (Y\X) in L's expected type makes `L-ty` fail (`0 != 1`); swapping the evaluation's atoms in `gev` makes `Ag-ty` fail (`nothing != just …`). Both edits were reverted.
- **The statements are what is claimed:** L : Y\Z → (X\Y)\(X\Z) is built as two curries of e^ℓ_{Y,Z} ∘ (e^ℓ_{X,Y}, 1). A\g : A\C → A\C′ is the curry of g ∘ e^ℓ_{A,C}. Both types follow `conventions.md` (A\C has evaluation (A, A\C ▸ C)). The header says exactly what is not covered: the Eilenberg–Kelly axioms, the coherence cells, anything whose boundaries are composites of heads (readback). The PR body says the same. Nothing is claimed beyond typing.
- **Scope remark (not a defect):** these are level-0, one-slot instances. They support the uncontested part of S2^cl and say nothing about R1 or R2.

---

## Addendum (2026-12-16): re-check of §9 and honesty review of PR 1067 step 1

*Version checked: PR 1067 head 9c9e2f69 (`residuals-unary.md` §9, `Binder/MultimapReadback.agda`, `Binder/MultimapReadbackExamples.agda`).*

### §9 against R1–R9

| Item | Status |
|---|---|
| R1 | **Closed.** §0 item 4, §6's heading, the §7 table, worked example 5 and §8 now say that (a′) is relocated into ccoh's checker as probe templates, not derived. S78(e) is not moot. |
| R2 | **Closed by restriction.** There is a canonical κ (the rightmost representable input is the slot). Prop. T is restricted to the one-slot fragment without gap marks, and it extends further only under the probe-template hypothesis. Example 6 is corrected. |
| R3 | **Partly closed.** There is now a clause for ccoh output marks. Gap marks, C1′, (×-out) and \ᵐ are recorded as open, owned by the author thread. *New point:* §9.3 phrases C1′ with A\ᵐ, while §5 allows \ᵐ to be "the old (exp) rule over C1′'s product". Taking both readings together is circular. Fix \ᵐ as the marked ccoh evaluation, or phrase C1′ without \ᵐ. |
| R4 | **Closed.** The comparison is syntactic (`GB.eqTm`), with explicit ε sub-instances. The rule-class row now notes that the side condition inspects nested heads. |
| R5 | **Recorded, open** (argument level, not written out). That is acceptable as recorded. |
| R6–R8 | **Closed.** |
| R9 | **Closed.** The positivity extension of §5 is an explicit hypothesis. |

### Honesty review: `Binder/MultimapReadback`, `Binder/MultimapReadbackExamples`

**Verdict: pass, with one recommended strengthening.**

- **Type-checks locally:** Agda 2.6.3 with the library's `--safe` flag. Both modules: no errors and no unsolved metas (18 s). No postulates, pragmas or escapes.
- **The claims are accurate.** `readbackSpec` is a `HeadSpec` instance, so the binder laws and the honest (op) rule come from `HeadSpec.Laws`. The header says the presupposition law is not proved. The example (`nested-boundary`, `nested-wf`) really types the curried 2-cell whose source is the curry head on the kernel composite `comp2`. The four rejections (the same data as an mmc head, a presentation that reads back wrongly, a result presented with the wrong target, and a presentation on a 1-cell entry) all evaluate to `false`. Mutation test: swapping p and q in `nested-boundary`'s expected type is rejected (`4 != 5`). The edit was reverted.
- **Recommended strengthening (not a cheat).** `validR` does not check the endpoint formulas X, Y, Z of `rcomp X Y Z f g` against the types of f and g, and `rb` ignores them. So a head whose presentation has a wrong middle object passes the side condition. A review probe was accepted: `rcomp AB o2 o2 (rvar 0) (rvar 1)` gives `is-just (rmrTy rBad) ≡ true`. Its arity, read by `trR`, contains `comp2` at mismatched types, so it is not a well-formed context. The probe confirmed that the head then cannot be applied (`infer` fails), so no ill-typed term is derivable through it. This is exactly the missing presupposition law, which the header discloses. Still, it is a concrete obstruction to proving that law. A cheap fix: in `validR`, require `GT.infer Φ (rb f)` to be the unary type X ▸ Y, and `rb g` to have type Y ▸ Z. The header could also name this case.
