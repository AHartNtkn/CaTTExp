# Decisions to revisit now that two-tier L is the kernel (2026-12-16)

*Thread "Revisit decisions forced by uniform L". Anthony (2026-12-16): "Since we are using two-tier L, any decision made due to the limitations of uniform L need to be revisited." Background: two-tier L was chosen as the kernel the same day, in the thread "Compare uniform L and two-tier L as the kernel" (`archive/kernel-uniform-vs-two-tier.md`). That thread restates the spec over 𝔉 and retires the uniform-only ledger rows. This note handles the decisions **downstream** of the switch: each choice whose reason was a limitation of uniform L is re-decided here under two-tier L, with the options compared (standards 3, 4).*

*Sources swept: `design-decisions.md` §1–§15, `surface-conservativity.md` §4–§5, `vestigial-review.md`, `archive/simplification-blockers.md`, `archive/design-ambiguity-map.md`, `archive/kernel-uniform-vs-two-tier.md`, `archive/split-kernel-form.md`, `trust-policy.md`, `universe-cost.md`, spec chapters 0–9 with their open surface questions, `walkthrough-progress.md`, `open-issues.md`, and the conjecture outbox.*

## 0. Result

The decisions fall into three groups.

**A. Decisions that change** (§1). Each one was shaped by something that fails over V and holds over 𝔉.

| # | Decision | Uniform-L reason | Under two-tier L |
|---|---|---|---|
| A1 | Surface strictness against coherence insertion (Q0.3, S19) | ≈_{A,U} is unsound over V (r4), so a strictness switch could only apply at all-`ord` contexts | ≈_{A,U} is conservative in every context (R222). Under the trust policy (S62), a strictness switch would have to emit kernel terms anyway, so the two options coincide: insertion with a completeness promise. The promise is upgraded (§1.1). |
| A2 | What insertion guarantees for **inner interchange** | inner interchange was directed, so it could never be part of any surface equality | inner interchange is strict in 𝔉. Whether the binary surface with A, U and inner I is conservative is a new open question. Outbox prompt written (§1.2). |
| A3 | Colimit heads kept, pending S37(e′) | coTr_n needed `ord` on the apex in uniform L (E13) | coTr_n is derived in two-tier L for every pasting Γ and n (PR 888). The colimit heads leave the head table outright (§1.3). |
| A4 | `inv`: certificates (COH-cert) in the kernel, clause list above it (§6.7, Option B) | `inv` over V is not decided by any letter rule (h(A, B)·e₁) | the top-row test is exact (Prop. 6.1). It is the kernel rule; (COH-cert) and Option B go. S49(b) shrinks to the coinductive certificates (§1.4). |
| A5 | "Prove once, get the op-dual free" only in the `ord` fragment; cartesian fibrations have no dual route (S64(b)) | only D_∅ preserves uniform-L derivations (Theorem D4) | four dualities are core symmetries, among them D_{2,3,…}, which sends the cocartesian definition to the cartesian one at the core level. S64(b) is reopened as a duality question about chapters 6–9 (§1.5). |
| A6 | Q3.3 (how object marks are supplied) and its mark lattice | the lattice none / `iord` / `split` / both / `ord` existed for inner interchange | those five points are gone; object marks are `grpd_k` and `trunc n` only. Option E disappears; settled by measurement as A + D, with B only as a lint (`surface-decisions.md` Q3.3). |
| A7 | Q2.3 (how a failed side condition is reported) | option B needed a printer for decorated V-words | supports are readable sets everywhere, so option B is cheap for every head. Settled by evidence as B + C (`surface-decisions.md` Q2.3). |

**B. Decisions that become moot** (§2). They existed only to manage objects with directed inner interchange: the forced lift and generator support, the split marks (including S63(a), (b)), the mixed-`ord` device, `iord`, S61, S62(c), S60(a′), S59(b), S49(g), S3a, S50, and the uniform versions of the insertion propositions.

**C. Decisions that mention uniform L but do not change** (§3): DJ and CF-L (S58), Gray cylinders in DESC (S59(a)), "interchange is never strictified" (now: across objects), Q2.2, L-× and the (×-out) row, BREP, chapter 8's multimaps, the coherence-case form.

## 1. Decisions that change

### 1.1 A1: Surface strictness and the insertion promise (Q0.3, S19)

**What was said (corrected 2026-12-22).** This section said that on 2026-12-14 Anthony chose coherence insertion (T) over strictness switches. That was wrong. Anthony's words (2026-12-14, replying to a description of an elaborator that inserts associators and unitors as kernel terms): "hmm, if that can be done everywhere, then this is more convenient than switches. It's essentially something like an "auto" proof feature. If the choice is between this and switches, I'd want this." On 2026-12-22 Anthony said that reading this as a decision was wrong ("I never agreed to that"). The remark is conditional on insertion working everywhere. That is not yet the case, since the filler refuses some holes (`notes/conservativity-reduction.md` §7.3). It was also made when the kernel was uniform L. In Anthony's words (2026-12-22): "that question was asked when we were using the old Uniform L design, which was significantly more restrictive in terms of its options. In particular, we disproved the possibility of having proper semi-strictness in that setting, which is why this question even came up." So the remark has no standing over two-tier L, where semistrictness has not been disproved. **Q0.3 is open.** The menu he was offered had switches "each allowed exactly where its conservativity theorem holds". Over uniform L that meant ≈_{A,U} only in contexts whose objects are all `ord` (option R1), because r4 showed ≈_{A,U} non-conservative over V and every partial Gray quotient. Under an unmarked default that reach was small. That is the sense in which uniform L shaped the menu. (`archive/kernel-uniform-vs-two-tier.md` §8.3 calls it a preference. It was a conditional remark.)

**What changes.**
1. *Reach.* Over two-tier L, ≈_{A,U} is conservative in **every finite context and degree** (Response 222 of round 1, `archive/conjectures/answered/semistrict-surface-conservativity-partial-2026-11-24.md`; researcher's proof, not independently verified). So a strictness switch would be one global switch with full reach.
2. *Trust.* Since S62 (2026-12-16, `trust-policy.md`), every producer is untrusted and its output is re-checked by the kernel checker. A surface that converts along ≈_{A,U} must therefore hand the kernel a term of the expected type. That term is exactly what insertion computes. **So under S62 a strictness switch is not a separate design: it is insertion with the promise "every ≈_{A,U} gap is closed".** The only design content left is that promise and its cost.
3. *Completeness.* Over CaTT_G = two-tier L, the insertion-algorithm answer (`conjectures/answered/coherence-insertion-algorithm-2026-12-14.md`, verified) gives a terminating search with a total recursive bound for every ≈_{A,U} gap in every finite context and degree, given R222's existence theorem. Over V the same problem was Σ₁-complete. So the error branch of T, which over V had to cover gaps with no witness, now covers no ≈_{A,U} gap at all.

**Options.**
- **T₀ (current promise).** Guaranteed core (one-head insertion; Theorem B transport on pasting contexts; local steps; certified filler tactics), then a bounded search, then an error.
- **T₁ (upgraded promise).** T₀, then, for a gap whose two sides are ≈_{A,U}-equal, the complete search of the insertion answer as a fallback under a user-visible budget. An error is reported only for gaps that are not ≈_{A,U}-equal, or when the budget runs out on one that is (and the report says which).
- **T₂ (switch).** A global "strict associators and units" mode in which the surface never shows the gap. Under S62 this elaborates by T₁, so it is T₁ with the gap hidden.

**Worked examples.**
1. *A lemma about (F₁ ; F₂) ; F₃ used where F₁ ; (F₂ ; F₃) is expected.* All three: one-head insertion of the associator (guaranteed core). Same kernel term.
2. *The round-4 context* (`surface-conservativity.md` §5.1: Γ = (x₀ –f→ x₁ –g→ x₂, θ₀ θ₁ : L → L, Z : θ₀ → θ₁), the type X ; M → 1_Q). Over V it had no kernel inhabitant, and T correctly failed. Over 𝔉 every object is ordinary and the separating algebra is not a model, so R222 gives an inhabitant. T₀ may fail (the gap is not local: the middle object x₁ is not in a pasting arity with a generator spanning L). T₁ and T₂ find it, at non-elementary worst-case cost.
3. *A reversed interchanger across objects*, (α ▷ g) ; (f′ ◁ β) where (f ◁ β) ; (α ▷ g′) is expected. Not ≈_{A,U}-equal; no kernel cell. All three report the gap, and the report can name the accepted reverse direction.

**Comparison.**

| | T₀ | T₁ | T₂ |
|---|---|---|---|
| Closes every raw-parallel ≈ʳ_{A,U} gap (pure or opaque heads) | no (only local ones guaranteed) | yes, given R222 and enough budget | yes, given R222 and enough budget |
| Worst-case cost | bounded by the user's search limit | total recursive, not elementary | same as T₁ |
| What the user sees | inserted terms on request; errors on non-local gaps | the same, fewer errors | no gaps shown |
| Rests on unverified mathematics | no | for the promise, R222 (the output is still kernel-checked, so never for soundness) | the same |
| ~~Matches Anthony's stated preference~~ (row withdrawn 2026-12-22: no such preference was stated, only the conditional quoted in §1.1) | – | – | – |

**Scope of the promise (narrowed 2026-12-16 after the independent check of R222, `reviews/r222-two-tier-2026-12-16.md`, ledger S66).** Throughout this section "≈_{A,U} gap" means **a gap of the raw-parallel relation ≈ʳ_{A,U}** (clause (i) only for words with syntactically equal types), **in pure two-tier L or with opaque heads** (review §3, Lemma 3.3, argued). That is what R222 proves. It never reassociates below the top cut. A gap such as (f ; g) ◁ β ⇛ (f ; g) ◁ β′ wanted at f ◁ (g ◁ β) ⇛ f ◁ (g ◁ β′) is kernel-inhabited but is a gap of the wide relation ≈ʷ_{A,U}, for which existence is open over two-tier L (S66(b), now Q1 of the S65 prompt). Gaps that need congruence under a head, binder or mark (limits, ⊗, BREP, DES) are not covered (S66(c)). For those, T₁ promises only T₀'s guaranteed core and bounded search. R222's own inputs (R3, R4, R16, R50, R51, R170, R183) were checked on 2026-12-16 and hold (`archive/reviews/r222-inputs-2026-12-16.md`, S66(a)). But they give R222 for the **full-support** coherence rule only. For two-tier L's variable form, the raw model structure those proofs use is unproved, so the promise holds **given S66(d)**. S66(d) is argued in `raw-homotopy-variable-form.md` (from Theorem 1), and its independent check is pending.

**Update 2026-12-16 (`strict-surface-two-tier.md`, Corollary 3).** Independently of R222, every gap whose two sides have equal 𝔉-images (wide associativity, units, inner interchange; never a cross-object interchanger) is kernel-inhabited when the gap's type has dimension ≤ 3, in every finite context, and in every dimension over contexts homotopical for L (finite globular contexts, one-cut strong-Steiner computads, single-suspension cylinders and cocones). So T₁'s complete-search fallback may also be promised for those gaps; the search terminates because image equality in 𝔉 is decidable.

**Update 2026-12-22 (`conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`).** Given that answer and its pending independent check, the existence theorem behind T₁ also covers **wide** ≈ʷ_{A,U} gaps, such as (f ; g) ◁ β ⇛ f ◁ (g ◁ β′), in every finite context and dimension, in pure two-tier L or with opaque heads. Inner-interchange gaps are different: with units, any inner exchange fails at dimension j + 4. So T₁ promises them only where `strict-surface-two-tier.md` Corollary 3 and the rank bound (dimension ≤ j + 3) apply. Beyond that, an I⁺ gap may have no kernel inhabitant, and the elaborator reports it as such.

**Update 2026-12-22 (whisker distribution).** The wide relation may also use D₀: f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b) for k ≥ 1, with its mirror image, which says that whiskering across an object distributes over composition. Wide ≈ʷ_{A,U,D₀} is conservative in every finite context and dimension, at construction level (`reviews/whisker-distribution-wide-2026-12-22.md`, independently checked in `archive/reviews/whisker-distribution-check-2026-12-22.md`). So T₁'s promise covers gaps that differ by associativity, units and distribution of whiskering, wide, with the same scope (pure two-tier L or opaque heads). The check drops one convention of the A,U proof: h ∘ 1_a is read as 1_{h·a}, with its own chart. Exchange (I_j) is still promised only up to dimension j + 3, and I₀ never.

**Decision: T₁.** It is T₀ plus a fallback that can only add successes, and it makes the R1-style convenience available everywhere without a switch. T₂ differs from T₁ only in display, which is a surface question, not a kernel or trust question. Soundness never depends on R222, because the kernel checks the output. The *promise* "no ≈_{A,U} gap fails" does depend on R222, which is why A2's prompt asks for a proof of a statement that contains it (§1.2).

**Consequences for the insertion work.** `surface-conservativity.md` Prop. 5.4 (uniform kernel, equal-image gaps) and the Agda images in F_V (S50: `Uniform/FreeAll.agda`, `FreeUnit.agda`, `Surface/ImageFree.agda`) were the uniform route. They are kept as a record. The two-tier route needs: Theorem B's whiskering interface over 𝔉 (the text of Prop. 5.4 notes it is built for plain CaTT and two-tier L), Corollary 4.4 (EL on pasting contexts for two-tier L in the variable form), and an implementation of the complete search as a budgeted fallback. Directed gaps are now only cross-object, so the bounded search for directed gaps reduces to Gray interchangers and naturality cells, whose acceptance is the 𝔉 side condition.

### 1.2 A2: Inner interchange in the insertion guarantee (new question)

**Why it was never asked.** Over uniform L, interchange inside a hom was directed, so every surface equality containing I failed, and §4.4 of `surface-conservativity.md` treated I as one law. Its counterexample (Proposition 4.6) is interchange *across objects*, along a 0-cell, which stays directed in two-tier L. Interchange along a k-cell with k ≥ 1, inside one hom, is strict in 𝔉. The round-1 prompt defined I for every j ≥ 0, so no answer separates the two.

**The question.** Let I⁺ be the whiskering form of interchange along j-cells with j ≥ 1 only. Is ≈_{A,U,I⁺} conservative over CaTT_G in every finite context and degree?
- *Evidence for.* Over CaTT, every binary ≈_S with S ⊆ {A, U, I} is conservative in every finite context and degree (round 3, R3.2–R3.5; researcher proofs, not independently verified). A hom of 𝔉 is a free strict ω-category, so inner I⁺ is CaTT's I one dimension up. In dimension 3, Gordon–Power–Street's coherence theorem (every tricategory is triequivalent to a Gray-category: homs strict 2-categories, outer interchange weak) is the semantic analogue of exactly {A, U, I⁺} over a directed outer interchange (*Coherence for tricategories*, Mem. AMS 117, 1995; Gurski, *Coherence in Three-Dimensional Category Theory*, CUP 2013).
- *What fails nearby.* Full image equality ≡_𝔉 is not conservative (GRC refuted: the suspended Eckmann–Hilton braid ΣE(a, a) and Σ1_{a∗a} have equal 𝔉-images and no Gray 5-cell joins them). That pair is not ≈_{A,U,I}-equal over CaTT (round-1 R1, the weight model), so it is not a counterexample to I⁺.
- *Consequence either way.* A yes gives T₁ a larger guarantee: every gap that differs by associativity, units and interchange inside homs is closed, and only cross-object interchange gaps are ever reported. It also contains R222 (by downward closure), so it supplies the independent proof the A1 promise rests on. A no locates exactly which inner gaps insertion must leave to the user.

**Outbox (answered 2026-12-22, `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`):** Q1 false for the wide relation (units with any inner exchange fail at dimension j + 4); wide A,U conservative everywhere; follow-up on the raw-parallel relation in `conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md`. Original prompt `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`: the general statement (the maximal conservative binary surface over CaTT_G, with I⁺ as the main case), with {A, U} as a fallback only (standard 11). Literature search done (§5). In-house attempt owned by this thread.

**In-house attempt: where a proof has to work.** At pasting contexts there is nothing to do: a single coherence over the common support closes every gap whose two sides have equal 𝔉-images, and I⁺ steps have equal images. Away from pasting contexts the obstruction is non-locality, as for R222. An I⁺ redex inside one hom gets whiskered across objects into a cell whose arity has no pasting context containing both the redex and the whiskering object (the shape of the round-4 example). So a proof cannot be a local insertion argument. It has to be global, as R3 (rank induction with spans of raw globular trivial fibrations, over CaTT) and R222 (a model with strictly associative temporal products and Kan boundaries) are. The plan is to run R3's rank induction with Gray-enriched raw algebras in place of raw ω-categories. The I⁺ clauses only touch the hom-wise structure, which in 𝔉 is a free strict ω-category, the setting where R3 applies. The step to check is that R3's span construction can be made compatible with the strict outer whiskering functors 𝔉(a, b) → 𝔉(a, c). Not started beyond this analysis. *Update 2026-12-16 (thread "Settle what the surface may identify", `strict-surface-two-tier.md`):* ≈_{A,U,I⁺} ⊆ ≡_𝔉, and ≡_𝔉 is conservative through dimension 3 in every finite context and in every dimension at homotopical contexts (Corollary 3.4 with the Gray relative-coherence answers). So the question is open only for types of dimension ≥ 4 over non-homotopical contexts.

### 1.3 A3: Colimit heads leave the head table (S37(e′))

`design-decisions.md` §7 adopted C2 (colim and ⟦Γ⟧ are INIT, now BREP, instances), with one gap: deriving couni's coTr_n syntax. In uniform L that derivation needed `ord` on the apex c (E13), so `archive/simplification-blockers.md` row 7 kept the colimit heads in uniform L. PR 888 (2026-12-15, independently checked with three amendments) derives coTr_n in two-tier L **for every pasting Γ and every n**, conditional on E5 r5 §3, which has since been reviewed twice with no gap (`archive/simplification-blockers.md` §1).

**Decision.** The colimit heads (colim, ucocone, couni) leave the head table; couni with its coTr_n premise is a derived rule of BREP for every pasting Γ. Nothing remains open for pasting Γ. *Correction:* `archive/kernel-uniform-vs-two-tier.md` §2 says coTr_n is "open for Γ with 2-cells"; that predates PR 888. For non-pasting Γ the kernel never had a coTr_n premise, so nothing is lost. The spec text belongs to the restatement thread; this note records the decision and its evidence.

### 1.4 A4: How `inv` is decided

`design-decisions.md` §6 and §6.7 (Option B, partial) put (COH-cert) in the kernel and the clause list above it, because over V no letter-by-letter rule decides `inv` (the r2 example h(A, B)·e₁) and decidability of `inv` in F_V is open (E15(a), S37(a)). Over 𝔉, Proposition 6.1 shows the clause list is exactly the top-row test, which is finite and exact.

**Decision.** The kernel decides `inv` by the top-row test (the two-tier clauses of spec §3.3 with (PART-ord), which under two-tier L is just the partial case of the same test). (COH-cert), (INV-fac_V), (PS-fac_V), (INN-fac_χ), (OBJ-seg) and Option B leave the kernel. S49(b) ("the `inv` clause list against (COH-cert), and where certificates live") shrinks to the certificate mechanisms that are not about V: inv-intro/`can` and (INV-clock), the coinductive invertibility towers (S21). `archive/simplification-blockers.md` row 2 closes; row 3 remains, without (COH-cert).

**Worked example.** On ΣD¹ ∨ ΣD¹ with α marked `inv`, the interchanger α ⊗ β is `inv` by (INV-fac): one factor of positive dimension is marked. Under uniform L the same head without `ord` needed (INV-fac_V)'s tree criterion, and other heads needed a certificate. Now there is one test.

### 1.5 A5: Dualities and cartesian fibrations (S64(b) reopened)

**What was decided and why.** Spec §2.7 (Theorem D4): D_J preserves uniform-L derivations only for J = ∅. So "prove once, get the op-dual free" held only in the `ord` fragment, and `universe-cost.md` §3.1 concluded that cartesian fibrations, the contravariant Yoneda lemma and their descent "are not supplied by any duality" and need their own rules (S64(b)).

**What changes.** In two-tier L the ambient dualities that are symmetries are exactly J ∈ {∅, {2,3,…}, odd, {1,2,4,6,…}} (`closed-structure.md` D8, Agda `GrayDuality.agda` for the sign classification). On homs D_J acts as K = J − 1. For J = {2,3,…}, K = all, which commutes with ⊗ (Proposition D1), and maps between objects keep their direction.

**Why D_{2,3,…} is the candidate.** It reverses every cell of 𝒦 of dimension ≥ 2 (transformations, modifications, …) and keeps the orientation of the Gray interchanger (it is a symmetry). In the Riehl–Verity style definition used by CF-L, q : E → C is cocartesian when r : [D¹, E] → q ↓ C has a left adjoint with invertible unit. Reversing 2-cells exchanges left and right adjoints and units and counits, and exchanges the two commas q ↓ C and C ↓ q. The image is "r′ : [D¹, E] → C ↓ q has a right adjoint with invertible counit", which is the cartesian definition. So at the level of the core, the cartesian side is the D_{2,3,…}-image of the cocartesian side.

**What remains to check (S64(b′)).** D_{2,3,…} is a symmetry of chapters 1–2. Chapters 6–9 add formers whose universal properties mention 2-cells: lax limits (a lax cone cell f q_v ⇒ q_w becomes q_w ⇒ f q_v, an oplax cone), the lax cotensor, INIT/BREP, DESC. So the duality extends to the whole kernel iff each former's dual is derivable. First step, done here for one case: the oplax limit of a single arrow f : a → b is the pullback of the lax cotensor [D¹, b] → b × b along (1, f) : b × a → b × b, with the cotensor's 2-cell read from b-leg to f-leg. So oplax cones over 1-cells are finite limits of lax data. The general case needs the same for higher generators of the diagram, where the cone entries are lax squares of the cotensor, and for DESC's Gray cylinders. If it goes through, S64(b) closes by duality: cartesian fibrations, contravariant Yoneda (DJ_L's dual) and their descent come with no new rule. Owner: this thread (in-house), since S64 is unowned.

**Progress (2026-12-16, same thread) [argued].** Restricting to the formers that CF-L and DJ_L actually use (`dj-over-l.md` §2.3, §5) is enough for the fibration half.
1. *The formers CF-L and DJ_L use:* ⊤, pullbacks and other limits with every diagram cell marked (cone cells invertible), the comma p ↓ X, the lax cotensor [D¹, E] and the marked comma and cotensor of (♮).
2. *Their D_{2,3,…}-duals are again kernel limits, at level 0.*
   - Marked limits: the dual reverses invertible cone cells, which stay invertible. The dual cone is a cone of the same diagram after inverting its cells.
   - The comma f ↓ g is the lax limit of the cospan a –f→ c ←g– b with the g-leg marked: cells q_a f ⇒ q_c ≅ q_b g. The dual cone has q_c ⇒ q_a f, so q_b g ⇒ q_a f. That is the comma g ↓ f, the lax limit of the same cospan with the f-leg marked. So the dual of p ↓ X is X ↓ p.
   - [D¹, E] is the lax limit of 1_E: a cone is (s, t, a 2-cell between them). The dual cone is the same data with s and t exchanged, so the dual of [D¹, E] is [D¹, E] composed with the swap.
3. *Higher levels.* (uni) at level n is filled over Horn_n, built from transfors W ⊗ Dⁿ. On homs D_{2,3,…} acts as K = all, which commutes with ⊗ (`closed-structure.md` Proposition D1, Agda-checked sign arithmetic), and Dⁿ with every cell reversed is isomorphic to Dⁿ. So the dual of a horn of the shapes in item 2 is a horn of the dual shape, in the same factor order. The comparison cells over marked generators stay `inv`.
4. *The definitions.* CF-L asks that r : [D¹, E] → p ↓ X have a left adjoint ℓ with invertible unit, together with (♮). Reversing 2-cells and above turns the adjunction around and exchanges unit and counit. With items 2 and 3, the dual of CF-L reads: r′ : [D¹, E] → X ↓ p has a right adjoint with invertible counit, and the marked restriction (♮)′ holds. That is the Riehl–Verity cartesian definition with the (♮) repair.
5. *The theorems.* DJ_L's proof (`dj-over-l.md` §5) uses CF-L, the comma's universal property, (♮), (INV-fac) and left cancellation. Each one dualizes by items 2–4, and (INV-fac) is a rule of the core, which D_{2,3,…} preserves. So the cartesian DJ (DJ-sec, DJ-uni for X ↓ a → X), which is the contravariant Yoneda lemma, holds at the same level of rigour as DJ_L itself. DJ_L is a sketch with one open point, DJ-sec_L with h strongly cocartesian (S58), and the dual inherits that open point.

**Update 2026-12-22:** settled in `kernel-duality.md` (argued): D extends to all of chapters 1–9 except the descent block, whose D-image DESC^∘ is sound and is recommended as a rule. (i) and (iii) are done there.

**Still open in S64(b′):**
- (i) A written check of item 3 for the transfor comparison cells, rather than the appeal to Proposition D1.
- (ii) DESC: its k-cells of Fib(S) are Gray cylinders (S59(a)). Their dual is cylinders with every cell reversed, which by Proposition D1 are again Gray cylinders in the same factor order, but DESC's gluing (INIT-based total spaces) has not been dualized. *Update (2026-12-16, from the S64 thread, `universe-classifiers.md` §2):* in Cat_ω the total dual satisfies (A ⊗ B)^∘ ≅ A^∘ ⊗ B^∘ (Ara–Maltsiniotis's op and co rules), so (–)^∘ is an isomorphism 𝒦 ≅ 𝒦^{hom-∘}. Hence the D_{2,3,…}-dual of every rule sound in 𝒦 is sound in 𝒦, DESC included. DESC^∘ (gluing cartesian fibrations) is therefore **sound**. Over groupoid bases it is DESC itself. What stays open in (ii) is only whether DESC^∘ is *derivable* from the existing rules. If it is not, it can be added as a rule with no soundness obligation of its own.
- (iii) The general claim: is the dual of every lax limit (an oplax limit over an arbitrary finite Γ) derivable? The sketch is that oplax cones are transfors in the other Gray factor order, which chapter 8's second residual expresses. Only (i) and (ii) are needed for S64(b).

### 1.6 A6: Q3.3, how object marks are supplied

Q3.3 exists because "under uniform L, inner interchange is directed in every object unless marked". Its options A (per declaration), B (inference of weakest marks), D (sections) and E (`ord` by default) were all about the lattice none / `iord` / `split` / both / `ord`.

**Under two-tier L.** That lattice is gone; every object is ordinary. Object marks that remain are `grpd_k` and `trunc n` (with cell marks `inv` and `ps`). Option E disappears (there is nothing to default). The question survives for the h-level marks: is `C grpd_1` written per declaration, inferred, or given by a section? The spec's recommendation (D with used-only scoping, combined with B) stands. B's search changes shape: the h-level marks form chains (`trunc n` ⇒ `trunc (n+1)`, `grpd_k` ⇒ `grpd_{k+1}`), so for each object the weakest sufficient mark is a single least level, not a set of incomparable minima. The EH example of spec §3.6 (where {C `iord`} and {C `split`} were incomparable minima) no longer arises. *Superseded the same day:* the measurement found several incomparable minimal markings for 15 of 20 marked checks, so B is only a lint and the decision is A + D (`surface-decisions.md` Q3.3).

### 1.7 A7: Q2.3, error reports for the side condition

Option B ("report the two strict images and their supports") was costed as "useful in the Gray fragment … in V + S the cells are decorated normal words and need their own printer". Under two-tier L every head is in the Gray fragment, so option B costs one printer for sets of Steiner basis tuples, for every head. Option C ("the nearest accepted type", for the reversed interchanger) now concerns cross-object interchangers only, and the nearest accepted type is decided by one 𝔉 side-condition call on the reversed head. Settled by evidence as B + C (`surface-decisions.md` Q2.3).

## 2. Decisions that become moot

Each item below was a decision about objects whose inner interchange is directed. With every object ordinary it has no instances. The material stays in the notes and in `archive/agda/src/CaTTExp/Uniform/` as a record of the studied alternative (the restatement thread moves the spec text).

| Decision | Where | Why moot |
|---|---|---|
| Forced lift (D), then (D-gen) with generator support | `archive/design-decisions.md` §5 (S11) | 𝔉 is loop-free and full-support cells are unique (Lemma 2.2.1), so every lift is forced; the 𝔉 row keeps basis support |
| Switch settings, then split marks per object, then one `split`, then `split_F` selections as theorems | `design-decisions.md` §1.6–§1.9, §11, §12, §14 (E12, S31, S48, S55, S63) | `ord` entails every Split law, so `split` is vacuous on ordinary objects |
| S63(a): independent check of Lemma D, Theorem D and §3.3 of `archive/split-kernel-form.md`; S63(b): finer used-schema selection | `archive/split-kernel-form.md` | both are about the `split` mark, which has no instances. **Closed as moot, no check needed.** Degree compactness is a true statement about uniform L and stays in the note as a record |
| S54 (one limit-closure argument for every atom), S55 (the mark menu as one family), the locality analysis | `no-go-reexamined.md`, `vestigial-review.md` §8 | about `iord`, `split`, `ord` as distinct atoms; `trunc n` and `grpd_k` keep their (T-lim) by entry-stability (Proposition 8.2), which needs nothing from V |
| `iord` | spec §3.6 | inner letters are identities, so invertible-only is the same as trivial |
| Mixed-`ord` device V + S(Δ); E15(a) | spec §2.3 | no head mixes ordinary and non-ordinary objects |
| S61 (`ord` closure under ⊗, glue, ∀Δ.Φ) | `archive/kernel-uniform-vs-two-tier.md` §4 | `ord` holds of every object by the kernel's axiom; the question was what uniform L derives. **Closed as moot** |
| S62(c): step certificates for the side condition's reachability search, with a soundness proof in `Uniform/` | `trust-policy.md` | under two-tier L the side condition is a support computation in 𝔉 (`Gray/Fast`), with no search to certify. Its replacement, cross-checking the native 𝔉 port against the certified Agda checker, is part of S62(b). **Closed, folded into S62(b)** |
| S62(a)'s "uniform marks" in the shared input format | `trust-policy.md` | the shared format covers the remaining marks (`inv`, `ps`, `grpd_k`, `trunc n`) and the binder heads; the uniform marks drop out |
| S60(a′): the exact dcoh_S criterion at non-`ord` B | spec §9.8 | the support criterion holds verbatim for every B (within one hom two-tier is strict) |
| S59(b): chapter 9 soundness in non-`ord` algebras | spec ch. 9 | those algebras are not models |
| S49(g): is V least for a reason in the aims; outbox `archive/conjectures/retired/weak-models-directed-interchange-every-level.md` | `archive/vestigial-review.md` §4.3 | the device is 𝔉, the free Gray-enriched category, whose weak models are in the literature. The prompt should move to `retired/` (restatement thread, which owns S49(g)) |
| S3a: an F_V checker in every degree; S50: Agda images in F_V | ledger | the certified 𝔉 checker is the kernel checker |
| Prop. 5.4 and Theorem B over uniform L (insertion) | `surface-conservativity.md` §5.5 | replaced by the two-tier route of §1.1 |
| Option E of Q3.3 and the five-point lattice | spec §3.8 | §1.6 |
| (COH-cert), Option B of §6.7 | spec §3.6 | §1.4 |

## 3. Mentions of uniform L that do not change a decision

- **DJ, CF-L and their consequences (S58).** The three counterexamples are in 2-Cat with lax transformations, which is a two-tier model. The failing step is cross-object interchange. The CF-L repair stands as is.
- **Gray cylinders in DESC (S59(a)).** Lax cells between maps; the same in both kernels.
- **"Interchange is never strictified" (Proposition 4.6).** True as stated, and the counterexample is across objects. Under two-tier L the accurate statement is "interchange across objects is never strictified"; inside homs it is the question of §1.2.
- **Q2.2 (writing a horizontal composite across objects).** Cross-object, unchanged.
- **L-×, (×-out), mix(A|W).** The mixed cells of A ⊗ W are cross-object; unchanged.
- **BREP, INIT, chapter 8's multimaps, the GB-shape rule, homotopicality of bases.** No uniform dependence found.
- **Coherence-case form.** Spec ch. 2 states the coherence case in the variable form (⟦t⟧ = ⟦u⟧ and Var(t) = Var(u) = Var(Γ)), and the implemented `graySide` keeps the full-support form (`lax-sc-completeness.md` §3.3–§4). The variable form was chosen for two-tier and uniform L alike, to make EL provable by a single-head argument, so it is not a uniform-forced choice. But now that the kernel checker *is* the two-tier checker (S62), the two must agree. The variable form derives strictly more (the βα / βα₂ head on ΣD¹ ∨ ΣD¹, `Gray/CohCaseGap.agda`) and is machine-checked as L^V (`lax-sc-completeness.md` §4.1), so standard 4 picks it. The checker thread confirmed (2026-12-16) that the native checker is a port of `graySideV` (the variable form) and that its Agda cross-check instantiates `CheckWith` at `graySideV`, so checker and spec agree.

## 4. Open items from this note and their owners

| Item | Owner |
|---|---|
| A1: implement T₁'s budgeted complete-search fallback; Theorem B's whiskering interface over 𝔉 in Agda | thread "Build a runnable kernel checker and dogfood proofs" (insertion is a producer under S62); this thread tells it |
| A2: is ≈_{A,U,I⁺} conservative over two-tier L (contains R222)? Answered 2026-12-22 for the wide relation (false); raw-parallel follow-up `conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md` ready to send | thread "Settle what the surface may identify" |
| A3, A4, A6, A7: spec text (colimit heads out of the head table; `inv` by the top-row test; Q3.3 and Q2.3 facts) | thread "Compare uniform L and two-tier L as the kernel" (spec restatement) |
| A5: S64(b′). Definitions and DJ_L dualize (argued, §1.5). Open: (i) a written check of the level-n horns; (ii) DESC's gluing; (iii) general oplax limits (not needed for S64(b)) | this thread |
| Coherence-case form in the native checker: already the variable form (`graySideV`), confirmed | closed |
| Retire uniform-only ledger rows and the S49(g) outbox prompt | thread "Compare uniform L and two-tier L as the kernel" |

## 5. Literature search for A2 (2026-12-16)

Searched for conservativity or coherence results for semistrict structures whose homs are strict and whose outer interchange is weak or directed, in every dimension:
- Gordon–Power–Street (1995) and Gurski (2013): every tricategory is triequivalent to a Gray-category. Dimension 3, semantic, invertible outer interchange.
- Bourke–Gurski, *Gray tensor products and lax functors of (∞,2)-categories* (2021) and Campion–Kapulkin–Maehara on cubical Gray tensors: semantic Gray structure, no type-theoretic conservativity.
- Finster–Reutter–Rice–Vicary (Catt_su, 2020), Finster–Rice–Vicary (Catt_sua, 2023), Rice's thesis (2025): strict units and associativity over CaTT, pasting contexts, no interchange.
- Benjamin, Finster, Markakis, Rice on CaTT dualities and strictification: no Gray variant.

No result states conservativity of strict inner interchange over a type theory with directed outer interchange, in any dimension above 3. The question goes to the outbox.
