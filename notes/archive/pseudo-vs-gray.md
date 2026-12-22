# Pseudo ambient (P) vs Gray-style core (L): archived sections

**Archived 2026-12-22.** Sections moved out of the live note [`../pseudo-vs-gray.md`](../pseudo-vs-gray.md), with their old numbers. Reason: it settles disagreements between early notes, and its conclusion (pursue uniform L) was replaced by the choice of two-tier L; the plan is finished or was replaced, and the questions are answered.

## Reconciliation with the other notes

*Added 2026-11-18. This note is now the single pseudo-vs-lax comparison for the project. The comparison sections in `limits-representables.md` (PR #2 §3) and `internal-hom.md` (PR #3 Part I) point here. Below, each point on which they and this note disagreed is settled on the merits. "Option A/B" in PR #3 are P/L here.*

### R1. Can the L side condition be stated, and is it decidable?

- **Earlier claims.**
  - PR #2 §3.3: "side conditions stop being purely free-variable checks… an orientation condition, not a free-variable condition."
  - PR #3 I.4: "a new kind of side condition… its correctness is the central open problem."
  - PR #3 I.7, experiment 2, asks whether a free-variable-style test that permits CaTT minus interchange can be found.
- **Settled.** Yes, it can be stated, and it is decidable (§3.3).
  - The test is still "the sides use exactly these generators". The generators are now those of the Gray unfolding of the pasting scheme rather than its raw variables.
  - Orientation is not a separate check. The two whiskered composites of an interchange have *different* supports (∂⁻ and ∂⁺ of the unfolding), so the coherence case cannot relate them, and the operation case relates them in one direction only (§3.4).
  - On a single hom the test is expected to coincide with Finster–Mimram's Var **[conj]**, which is step 2 of the plan in §7.1.

  So experiment 2 has an answer in the CaTT aesthetic.
- **What PR #2 and PR #3 got right.** Stating the test is not the same as knowing it is *correct*. Correctness is lemma S1: in the intended models, any two parallel terms with full support over a Gray unfolding are connected by an invertible cell. When PR #2 and PR #3 were written, nobody had attempted it. §3.6 now attempts it:
  - for the strict model it is proved modulo three combinatorial lemmas;
  - for (∞,ω) models it is reduced to the scope of Campion's pasting theorem;
  - uniform L first needs a construction.

  The earlier summary of this note ("a small, decidable change") was accurate about the rule and silent about S1. The summary now says both.

### R2. Does L need a new class of context shapes?

- **Earlier claims.**
  - PR #2 §3.3: "Gray tensors of pasting schemes are not pasting schemes… the core would need a new shape class, whose well-formedness and contractibility are open for n > 1."
  - PR #3 I.6 lists "the same Gray shapes" as new machinery for both options.
- **Settled.** Not in the kernel.
  - L's contexts stay pasting schemes. The Gray tensor is computed on chain complexes, only to evaluate side conditions.
  - Every source and target needed, including the Gray cube's hexagons, is an ordinary term over pasting schemes (§3.4).
- **Where the n > 1 problem really lives.** Typing Gray-shaped *contexts* (PR #3's G1; Mikhail's open n > 1 case) is needed by **P**, for its lax function objects [Θ, C]ₗₐₓ. Under L, Gray-shaped diagrams are maps out of free objects into native lax homs. That they are derivable is a conjecture (§4.2), which replaces G1 rather than adding to it.

### R3. Is there a semantics?

- **Earlier claims.**
  - PR #3 I.4: "the intended model, ω-categories enriched over the Gray tensor, is expected to exist but is not in the literature in a usable form."
  - PR #2 §3.3: "no published weak-ω notion."
- **Settled.**
  - **∞-categorical target (two-tier L): in the literature.** Campion builds the Gray tensor on (∞,ω)-categories as a monoidal biclosed structure, and Gepner–Heine (2025) define categories enriched in it ("oriented categories") and treat ∞Cat as one (§2.1).
  - **Strict test model: in the literature** (Ara–Maltsiniotis).
  - **Algebraic, CaTT-style notion: not in the literature.** This means a coherator, i.e. what "a model of L" would be in the Grothendieck–Maltsiniotis sense. PR #2 and PR #3 are right about that. But the same gap exists for P: no one has shown that ωCat itself is a model of CaTT.
  - **Uniform L: no semantics of its own** (§2.5).

### R4. What carries over from existing CaTT metatheory?

- **Earlier claims.** PR #2: "none directly; each needs reproving." PR #3: "most existing CaTT results need to be redone."
- **Settled: partly.**
  - The single-hom fragment of two-tier L *is* CaTT (given the [conj] in R1). So the existing checker, models of hom-ω-categories, suspension, and the invertibility argument for the coherence case all carry over.
  - What needs new work is everything about composition across objects: computads, models, S1, and the interaction with markings.
  - Anthony has said redoing results is not a cost, so this matters only as a schedule question.

### R5. Dualities

- **Earlier claim.** PR #3 I.4: "Half the dualities stop being symmetries. Reversing dimension-2 cells turns lax into oplax."
- **Settled: PR #3 is right, and §5.4 of this note understated it.**
  - Under L, an opposites meta-operation that reverses the order of composition across objects sends the lax theory to the *oplax* theory, not to itself. By the Gray tensor's duality formulas (AM Props. A.20, A.22; `conventions.md` §3.3), the odd dual (X⊗Y)^op ≅ Y^op ⊗ X^op and the even dual (X⊗Y)^co ≅ Y^co ⊗ X^co swap lax and oplax, while the total dual (X⊗Y)° ≅ X° ⊗ Y° is a symmetry of the lax theory. By AM Remark A.21 no other duality gives an isomorphism of this kind.
  - Practical consequence: a lemma proved once and dualised may land in the oplax theory, so a second proof may be needed. CaTT's proof-size savings from opposites shrink accordingly.
  - Mitigation: a kernel parameterised by orientation, so proofs transfer between the lax and oplax theories. This reduces the loss but does not remove it.
  - Which reversals survive is a short computation, and it is PR #3's experiment 3. Under two-tier L, dualities used only inside one object (e.g. the Eckmann–Hilton development) are unaffected.
  - **Done (2026-11-18, `closed-structure.md` Part D, Agda `GrayDuality.agda`).**
    - Symmetries of two-tier L: J ∈ {∅, {2,3,…}, odd, {1,2,4,6,…}}.
    - Lax ↔ oplax swaps: J ∈ {{1}, all, even, {3,5,7,…}}.
    - Every other J lands in a mixed-orientation theory L_ε.
    - The orientation-parameterised kernel is the family L_ε, on which all dualities act. Implementing it costs one sign per dimension in the support computation.

### R6. "P and L coincide for functors into 1-categories" (PR #2 §3.2)

- **Semantically true.** Into a 1-category, every interchange cell is invertible.
- **Syntactically, L does not know this.** It needs either a mark ("C is a 1-category") or a propagation rule from invertibility of C's cells (Example 5 above). So for ordinary math the difference is annotation cost, not expressiveness.

### R7. Staging: "build P first, then test elaborating L into it" (PR #2 §3.4)

- **Settled: the cheap direction is the other way round.**
  - P sits inside L as the marked fragment (§2.4). Embedding is cheap.
  - Elaborating L into P would require P to have lax homs for arbitrary domains, Gray composition maps between them, and all their coherence cells via `uni`. Those are the most expensive parts of P, so this direction is costly.
- **PR #2's underlying aim survives.** Its aim was to start from existing foundations. Two-tier L does that: step 2 of §7.1 *is* the existing checker, re-expressed through supports.
- **The Agda thread agrees** (PR #4, finding 4 and suggested next steps):
  - it lists "a Gray-CaTT whose invertible fragment is CaTT" as option (c), which is this note's conclusion;
  - it proposes the same first experiment: orient the full-coherence case and check that naturality typechecks in one direction only.

### R8. Where lax transformations are actually needed

- **Earlier claim.** PR #3 I.1 and I.6 list "lax limits, lax algebras, monad morphisms" as uses of lax transformations.
- **Correction.**
  - The 2-cells in lax algebras and lax monad morphisms are ordinary non-invertible 2-cells of the ambient. Every option has those, P included, since P's 2-cells are directed and only their *naturality* is invertible.
  - Lax limits likewise need only non-invertible cone cells (Mikhail; Example 3).
  - Lax *transformations* matter when naturality itself is directed. That covers lax naturality squares, maps into lax function objects, (op)lax twists (JFS), Grothendieck-type constructions, and composing such things.

  So P covers more of the "lax" programme than PR #3's table suggests. The difference between P and L is concentrated in Examples 1–2 above.

### R9. Mimram's CCCaTT (PR #3 §5.7)

- **Neutral between P and L.** It supplies the closed structure in CaTT style. A cartesian-closed version is published (1-dimensional). The planar/linear version, which a Gray-closed (lax) hom would need, is unpublished.
  - **P** needs the cartesian one for its native hom and a planar/linear one for lax homs of arbitrary domain.
  - **L** needs the planar/linear one for currying its native (lax) hom, and gets the pseudo hom from markings plus products.

  Either way both flavours appear.
- **One connection.** L's support condition and CCCaTT's planar/linear pasting types both express the same "no duplication, no cancellation, order matters" principle, the linearity theme of survey §13. That is a reason to expect the two to fit together, not a decision criterion.

### R10. Option C (two kinds of 2-cell)

PR #3 I.5 considers a double structure with both pseudo and lax 2-cells. Agreed: it is heavier than both P and L. It is subsumed by L with markings, where pseudo 2-cells are marked lax ones.

### Settled conclusion

1. **Stating L is solved.** The coherence side condition for lax interchange can be stated in the CaTT aesthetic, as an equality-of-supports test on pasting-scheme contexts, and it is decidable. No new context shapes are needed.
2. **Correctness of L: the attempt is in §3.6.**
   - **Two-tier L, strict model.** Proved, modulo three combinatorial lemmas about Steiner complexes that are stated as a self-contained problem. This covers soundness, non-degeneracy (the reverse interchanger is not derivable) and conservativity over CaTT on a single hom.
   - **Two-tier L, (∞,ω) models.** Reduced to whether Campion's pasting theorem covers Gray tensors of pasting diagrams (a second problem).
   - **Uniform L.** Needs a definition before it can be proved: §2.5's recursive formula was wrong. Stated as a construction problem.
3. **Practical trade-off.** P is cheapest for pseudo-heavy and standard work and clumsy for lax transformations. L reverses this. Uniform L adds marks inside objects.
4. **Real losses of L that remain:**
   - fewer dualities (R5);
   - annotations for pseudo work and for 1-categorical targets (R6);
   - non-canonical horizontal composites.
5. **Recommendation.** Pursue uniform L, and work on the open problems of §3.6 in parallel rather than treating them as gates (§7).

### 7.1 Work plan

1. **Fix conventions.** *Done (2026-11-18): `conventions.md`.* Choose lax vs oplax, i.e. the factor order in U, once, consistently with Mikhail and with PR #3 §4.1.
2. **Supports and conservativity (Agda).**
   - Implement Steiner chains for pasting schemes and the Gray unfolding.
   - Prove that on a single hom, supp = Var. Then L restricted to one hom *is* the existing PR #4 checker.
3. **Two-object cases.**
   - Check §3.4 mechanically: D²∨D² (interchanger accepted one way, rejected the other); D¹∨D² (whiskering); D²∨D²∨D² (the cube's 4-cell typed from ps-terms only).
   - Validate against the strict AM model.
4. **Invertibility markings.** Port ICaTT's judgment, add the interchange propagation rule, and state "pseudo transformation".
5. **The §3.6 problems,** in parallel: lemmas (A)–(C), the (∞,ω) transfer (D)–(F), and the uniform construction. Each is posed in `notes/conjectures/` for external analysis, and attempted internally as well.
6. **Representables and lax homs.** Restate PR #2's R-B and PR #3's §5.4 hom rule over L. Check the [conj] in §4.2 that Gray-shaped diagrams are derivable.
7. **Uniform L,** in parallel with steps 2–6.
   - Use the construction of the free structure with lax interchange at every level (§2.5) as it develops, and add the "ordinary ω-category" marking.
   - Re-run steps 2–3 for the case Σ(D¹ ∨ D¹) *inside* an object, i.e. directed Eckmann–Hilton-type interchange.
   - Check that marking an object restores exactly plain CaTT inside it.

**If something is refuted.**
- A counterexample to (B) would mean the support rule has to be refined, e.g. to compare chains instead of supports, which is still decidable. The worked cases of §3.4 do not change.
- A refutation of (D)/(E) would mean (∞,ω) models need a different rule, while the strict theory stands.
- A negative answer to the uniform construction problem, i.e. a proof that no free structure with properties 1–3 exists, would be a genuine reason to stop at two-tier. The one no-go proved so far (2026-11-18) is for raw higher interchange cells, which uniform L does not need; it is not such a negative answer.

Each of these is a finding to act on. An open status is not.

## 8. Questions for Anthony

1. *(Answered 2026-11-18: "lax by default" means the most general version until there is a concrete reason otherwise. This note now recommends uniform L, reached through two-tier L.)*
2. **Marking ergonomics.** Under uniform L, plain CaTT reasoning inside an object needs the "ordinary ω-category" marking. Should objects be unmarked by default (most general), with the marking opt-in, as recommended here? Or should the surface syntax assume the marking unless told otherwise?
3. **Horizontal composition.** Is it acceptable that composing transformations across objects has no canonical result, with a surface-syntax default layering, or should the surface hide interchangers more aggressively?
