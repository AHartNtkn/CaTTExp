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

**Second group, archived 2026-12-22:** these compare P with L, and that choice is made; the outcome and reasons are in `design-decisions.md` §17.

## Practical gains and losses

This section answers one question: what can a user write, construct and prove under each option, and how much bookkeeping does each force? The technical comparison starts at §0.

The three options, in one line each:
- **P:** plain CaTT. The ambient's 2-cells are pseudo transformations.
- **Two-tier L:** the ambient's 2-cells are lax transformations. Inside each object, plain CaTT.
- **Uniform L:** like two-tier L, but composition is laxly interchanged inside objects too.

A "mark" below means an annotation the user writes, such as "this cell is pseudo" or "this object is an ordinary ω-category". Under it, coh treats the relevant interchange cells as invertible.

### Example 1: a lax transformation and its naturality cell

Take F, G : B → C, an element x of B (a map ⊤ → B), and an arrow f : x ⇒ y of B.

**P.** A lax transformation is not a cell. The user declares

```
α  : B → [⟦D¹⟧, C]ₗₐₓ
e₀ : ev₀ ∘ α ≅ F        e₁ : ev₁ ∘ α ≅ G          (invertible 2-cells)
```

- **Component at x.** First take (α ∘ x)♭ : ⟦D¹⟧ → C. This is an arrow of C from ev₀(αx) to ev₁(αx). It becomes an arrow F x → G x only after composing with (e₀x)⁻¹ and e₁x.
- **Naturality at f.** First take (α ∘ f)♭ : ⟦D¹ ⊗ D¹⟧ → C, a lax square. Then extract its 2-cell generator and whisker it with e₀ and e₁ at x and y.
- So every use goes through two transport isomorphisms and the Λ/♭ rule.

**Two-tier L and uniform L.**

```
α   : F ⇒ G                                   (a context variable)
α_x := α ∘ x                                  (whiskering coh)
α_f := the interchange coh of α with f        (one term; the reverse direction is rejected)
```

**Verdict:** L is one line, P is about five steps with two isomorphisms carried through. If α is a *pseudo* transformation, P is one line (α is a variable and naturality is a coh in both directions). Two-tier L is then one line plus a "pseudo" mark on α.

### Example 2: composing lax transformations

Take α : F ⇒ G and α′ : G ⇒ G′, both from B to C, and β : H ⇒ K from C to D.

**Vertical composite α′·α.**
- **P.** Four steps:
  1. Pair α and α′ into B → [D¹, C] ×_C [D¹, C]. This is a pullback map, and it needs an isomorphism ev₁α ≅ ev₀α′ built from e₁ and e₀′.
  2. Identify the result with [D¹∨D¹, C].
  3. Restrict along the composite D¹ → D¹∨D¹.
  4. Build the new endpoint isomorphisms.

  Associativity and unit laws are restrictions along coherences, followed by comparing the endpoint data.
- **L.** α′·α is a coh. Associativity and units are coh.

**Horizontal composite of α and β.**
- **P.** Compose [D¹, β] ∘ α : B → [D¹, [D¹, D]]. Curry to [D¹⊗D¹, D], then restrict along one of the two diagonal paths of the square. The interchange between the two choices is restriction along the square's 2-cell. Endpoint isomorphisms for HF and KG are built by whiskering the e's.
- **L.** Write (βG)·(Hα) or (Kα)·(βF), one coh each. The directed interchanger between them is one more coh.
  - The user must pick one of the two. Laws such as middle-four interchange then hold in one direction only.
  - If β or α is marked pseudo, the two choices become interchangeable.

**Verdict:** for lax transformations L turns a multi-step universal-property construction into single coherences, and P never lets coh see these laws. The cost of L is choosing an order for horizontal composites.

### Example 3: comma objects and lax slices

- **All three options.** f ↓ g, the lax slice C//c, and other lax or partially lax limits are the same cone context (Mikhail's rules plus markings). Constructing them, and their 1-dimensional universal property, look the same.
- **Where they differ: the 2-dimensional universal property.**
  - Under P, the cells of Hom(X, f ↓ g) are built from pseudo transformations. The question "what does a *lax* transformation into C//c correspond to?" can be asked only through [D¹, –]ₗₐₓ again.
  - Under L it is a direct statement about native cells.

- **Correction (R11, verified).** Under P, Mikhail's rules as written force the arrows of a comma or hom object built this way to be *invertible*. P must restrict cone morphisms to pseudo ones, and still needs the Gray machinery for genuine hom objects (whose arrows are non-invertible). Under L the unrestricted lax rules are compatible, given the orientation fixed in §3.1 and the printed `ctrf` repair needed in either option.

**Verdict:** not a wash, as an earlier version said. L gets comma and hom objects directly from the limit rules. P needs modified rules plus Gray tensors for them.

### Example 4: adjunctions and monads between ω-categories

The standard notions (adjunction L ⊣ R : A ⇄ B, monad T on C) use pseudo transformations for η, ε, μ.

- **P.** Written exactly as in CaTT, with no annotations. Triangle laws and higher coherences (the swallowtail; associativity of μ at arity 4, which uses μ ⋆ μ) are cohs, and horizontal composites like μ ⋆ μ are canonical.
- **L, unmarked.** η, ε and μ are lax, so the user gets a weaker notion: a "lax adjunction" or "lax-natural monad". All of its theorems also hold for real adjunctions and monads. But some standard theorems need invertible naturality and fail for it, for example the hom-isomorphism Hom(Lx, y) ≅ Hom(x, Ry) being natural in both variables. The higher coherences involve μ ⋆ μ and η ⋆ ε, which have two non-equivalent layerings, so the user must write them in a specific orientation.
- **L, with "pseudo" marks on η, ε, μ.** Behaves like P. The cost is one mark per structure cell, plus a marking-propagation rule that makes every interchanger involving them invertible. Higher structure cells (e.g. modifications in the triangle laws) need their own marks, because pseudo-ness does not propagate upward (§2.4).
- **Gained by L:** monads and adjunctions whose structure cells are genuinely lax become statable directly. These are rare in practice.

**Verdict:** P wins on the standard notions. L matches it only with marks. L's advantage here is narrow.

### Example 5: a group or ring (ordinary math)

- **Group.** Present BG as an object from a computad with invertible marks, e.g. BZ from (x, s : x → x) with s invertible. Reasoning about elements of BG (composing, inverting, proving equations) happens *inside one object*.
  - P and two-tier L: identical, plain CaTT.
  - Uniform L: horizontal composites inside BG are directed. Every cell of BG is invertible, so with a propagation rule ("an interchanger with an invertible factor is invertible" **[conj]**) nothing changes. Without that rule the user marks BG ordinary.
- **Ring.** R with + and · : R × R → R (products are finite limits) and equation witnesses: invertible 2-cells between maps R³ → R.
  - P: those witnesses must be marked invertible anyway, since ambient 2-cells are directed in P too.
  - Two-tier L: the same marks suffice, given the propagation rule.
  - Neither option proves R discrete; that needs an h-level discipline in all three.

**Verdict:** P and two-tier L cost the same. Uniform L costs nothing extra *if* invertibility propagates automatically, and one mark per object otherwise.

### Example 6: structure inside an object (where uniform L differs)

A monoidal category M as a one-object 2-category BM: f ⊗ g is the horizontal composite of two 2-cells.

- **P and two-tier L.** f ⊗ g is a canonical coh, and Eckmann–Hilton and the braiding argument go through as in CaTT.
- **Uniform L, unmarked.** f ⊗ g has two layerings, (f⊗1)(1⊗g) and (1⊗g)(f⊗1), connected by a directed cell. So BM is a monoidal structure whose ⊗ is only laxly functorial. Ordinary monoidal reasoning needs "BM is ordinary".
- **Gained by uniform L:** objects whose own composition interchanges only laxly are first class. Examples are monoidal-like structures with a non-invertible interchanger, and ωCat_lax itself (or a lax universe) as an object. P and two-tier L can describe such things only through maps out of Gray tensors.

### What none of the three gives

**Lax functors**, meaning maps preserving composition only up to a directed cell. In all three options functors preserve composition up to invertible cells. Lax functors would need yet another rule (e.g. Gray-shaped "lax functor" contexts) in any of them. *Update 2026-11-18:* `ordinary-math.md` §7 proposes maps out of glued orientals for finite loop-free shapes (no new rule) and a directed refinement-coherence rule for lax-functor variables (`archive/conjectures/lax-functor-refinement.md`).

### Gains and losses, side by side

| | **P** | **Two-tier L** | **Uniform L** |
|---|---|---|---|
| Lax transformations | 1-cells into [⟦D¹⟧, C]ₗₐₓ plus two endpoint isomorphisms. Every component and naturality cell is unpacked by hand. | context variables; components and naturality are cohs | same as two-tier |
| Composing lax transformations | universal-map constructions (pullback pairing, currying, restriction); laws not checked by coh | cohs; pick an order for horizontal composites | same |
| Standard notions (adjunction, monad, equivalence) | exactly as in CaTT | one "pseudo" mark per structure cell, or you get the weaker lax notion | same |
| Reasoning inside an object (elements, groups, rings) | plain CaTT | plain CaTT | plain CaTT after an "ordinary" mark or automatic propagation; otherwise directed |
| Objects with lax internal composition | not expressible as objects | not expressible as objects | expressible |
| Bookkeeping falls on | lax work (heavy) | pseudo work (one mark each) + layering choices | pseudo work + ordinary objects (one mark each) |

### The practical trade-off

- P is cheapest when most transformations are pseudo, which is the case in standard (∞,n)-category theory and ordinary math. It is clumsy wherever lax transformations are the point: lax naturality, lax colimits and Grothendieck constructions, (op)lax twists, lax slices.
- L reverses this. It moves the annotation cost from lax work to pseudo work.
- **Surface defaults are a lever.** The kernel can be uniform L while the surface syntax assumes "objects are ordinary, transformations are pseudo, unless declared lax". The user then writes P-style code for standard work and opts into laxness where it matters. The kernel cost is the marking and propagation machinery, which P also needs for marked limits.

## 5. Decidability, cost, usability

### 5.1 Decidability

- **P.** Plain CaTT is decidable: the pasting-scheme check is linear and the Var checks are set computations. The CaTT_lim side conditions are syntactic too.
- **L.** Still decidable.
  - Supports are computed in the strict Gray model through Steiner chains, i.e. integer linear algebra.
  - Gray unfoldings of pasting schemes are generated, never recognised, so no molecule recognition is needed.
  - The rule never asks for coh over a molecule (§3.4).

### 5.2 Cost

- U for a row of n horizontally composable 2-cells is the n-cube, with 3ⁿ cells. Computed naively, supports blow up exponentially in the *horizontal width* of a pasting scheme.
- ~~Computed symbolically … the cost should be polynomial in term size **[conj]**.~~ *Corrected (2026-11-18):* false for explicit supports, since the coh over n side-by-side 2-cells is a term of size O(n) with support of size 3ⁿ. The restated question (polynomial in shared term size) is E9′ in `invertibility-markings.md` §5.
- In practice horizontal width is small. Plain CaTT has no such cost.

### 5.3 Usability

- **L: no canonical horizontal composite.** A user composing transformations across objects must pick a whiskering order. Laws relating the two orders are directed interchangers, the bookkeeping familiar from Gray categories.
  - This is intrinsic to lax transformations: P's users meet it too, the moment they use lax transformations, and there coh does not help them.
  - L's users meet it even for pseudo transformations, unless they mark them.
  - Mitigation: surface syntax with a default layering, plus automatic invertibility propagation from markings.
- **L: interchangers in low-dimensional math.** For "ordinary math" objects (1-category-like, groupoid-like), interchangers are *semantically* invertible, but L only knows that from markings. A property like "C has only invertible 2-cells" would need to propagate to interchangers with cells into C. Neither option has such a property-propagation rule yet. Under P the question never arises.
- **P: two kinds of cell for one concept.** P's users handle lax transformations as 1-cells into [⟦D¹⟧, C]ₗₐₓ, a different kind of thing from the ambient's 2-cells. Laws for them come from universal properties, and coh does not apply to the outer level. This is a large ergonomic cost if lax transformations are common, and "lax by default" says they are.

### 5.4 Metatheory and semantics

| | P | L |
|---|---|---|
| Models | GM/BFM weak ω-categories; computads (Dean–Finster–Markakis–Reutter–Vicary); Benjamin–Markakis–Sarti contexts-as-computads | to build: "Gray-coherator" models. Target notion exists (Gepner–Heine). Markakis's generalised signatures ([2303.11978](https://arxiv.org/abs/2303.11978): sorts form a direct category; free algebras on computads are the cofibrant objects) may cover the computads **[conj; see `semantics-gaps.md` §5]**. |
| Strict test model | strict ω-Cat with the cartesian hom (strictly natural transformations) | strict ω-Cat with the AM Gray tensor. This model is exactly the one used to compute supports, so the side condition and the test model coincide. |
| Is ωCat itself a model? | strictly, only with strict 2-cells; (∞,ω) open (algebraic weak ω-cats vs (∞,ω)) | strictly yes: AM's ∞-Cat_lax, by Theorem 1 of §3.6; (∞,ω) open, same gap. Details in `semantics-gaps.md` §4 |
| Invertibility, Σ, opposites, naturality meta-operations | done | to redo. Σ is admissible (§3.4). Some opposites swap lax and oplax instead of being symmetries (see R5). The naturality meta-operation (BMOSV) becomes the interchange coh. |
| Biggest open lemma | G1 for Gray contexts (PR #3 §4.3). "Pseudo = marked Gray" is now proved (§2.4). | Steiner lemmas (A)–(C) and the (∞,ω) transfer (D)–(F), §3.6 |

## 6. Side-by-side

| | **P: pseudo ambient** | **L: two-tier Gray-CaTT** | **L: uniform** |
|---|---|---|---|
| Internal language of | Cat_ω with pseudo transformations | ωCat_lax, an oriented category (Gepner–Heine) | structures with directed interchange at every level; ωCat_lax is one model |
| Core rule | CaTT, unchanged | CaTT syntax; side conditions on Gray supports | same, with the unfolding applied recursively |
| Lax transformations | constructed (cotensor + pullback) | native | native |
| Pseudo transformations | native | lax + marking | lax + marking |
| Inside one object | plain CaTT | plain CaTT | directed, unless C is marked as an ordinary ω-category |
| Generality | strongest theory | P + nothing; P = it + marking **[conj]** | weakest; both others = it + marking **[conj]** |
| Gray tensor of contexts | primitive context former (G1 open) | algorithm inside the side condition. Gray diagrams are derived **[conj]**. | same |
| Coherence of lax composition | via universal-property rules | via coh | via coh |
| Horizontal composite | canonical | chosen across objects; laws are directed | chosen everywhere unless marked |
| Internal hom with cartesian currying | yes (pseudo) | yes for the marked pseudo hom | yes for the marked pseudo hom |
| Internal hom, lax | needs Gray tensor of objects | native; currying needs Gray tensor of objects | same |
| Limits | CaTT_lim restricted to pseudo cone transfors (marked declarations); hom objects need Gray tensors (R11) | unrestricted lax CaTT_lim over L's base, with the interchange orientation fixed by the cones (R11) | same, with uniform Gray shapes for higher transfors |
| Free objects, elements | yes | yes; naturality comes out lax | yes |
| Future universe | kind-correct (pseudo) | pseudo only (mismatch) | kind-correct (lax) |
| Established semantics | (∞,ω)-categories | oriented categories | none of its own yet; frontier (bioriented) |
| Decidable | yes | yes; cost grows with horizontal width | yes; cost grows at every level |
| Central open problems | G1 | (A)–(C), (D)–(F) | the same, plus constructing the free structure with lax interchange at every level |

## 7. Recommendation

*Replaced 2026-12-16 on one point: the kernel is two-tier L, not uniform L (`kernel-uniform-vs-two-tier.md`). The reasons for L over P below still hold.*

**Revised recommendation: uniform L as the kernel**, with two markings:
- "C is an ordinary ω-category": interchange inside C is invertible;
- "this transformation is pseudo".

Two-tier L and P are then fragments obtained by marking. The working rule is "steer toward the most general version until there is a concrete reason otherwise", and §2.5 found no decisive reason against uniform L. The one reason found against going further, dropping interchangers altogether, is concrete: it loses naturality cells that every lax transformation has.

**How the open problems are handled.** Following the project standard, an unproved step is investigated, not used as a reason to stop short or fall back. The three open problems of §3.6 are worked on in parallel:
- the Steiner lemmas (A)–(C);
- the (∞,ω) transfer (D)–(F);
- the construction of the free strict structure with directed interchange at every level.

The implementation work (§7.1) proceeds at the same time. A refutation would change the plan. An open problem does not.

The reasons for L over P (first version, still valid):

1. **It is the internal language of the stated target.** "Internal language for the ω-category of ω-categories" with lax transformations names an oriented category, not an ω-category. Under P the target is a derived structure whose coherences coh never sees. With redoing results set aside as a cost, P's remaining advantage is mostly that it works in a different, easier ambient.
2. **It removes P's hardest open item rather than adding one.** P needs Gray contexts as a primitive, with G1 open. L gets lax squares, cubes and lax homs from native interchangers, and keeps the Gray tensor as a chain-complex computation in the side condition.
3. **It is weaker and more general.** Every CaTT model is an L-model, and P is (conjecturally) L plus one marking. So L does not foreclose anything P offers. Choosing P forecloses the lax ambient.
4. **The target and the test are concrete.**
   - The semantics is Gray-enriched (∞,ω)-categories (Campion's monoidal structure; Gepner–Heine's oriented categories).
   - The strict AM model is exactly what the side condition computes in, so every rule can be tested mechanically against it.

*The first version advised against uniform L because "it describes something other than ωCat_lax". Under the generality principle that is not a reason: ωCat_lax remains a model. The dimension-4 literature (Crans; Bourke–Lobbia) is a risk for its semantics (§2.5), not a refutation.*

**Open problems** (none of them is a reason to delay):
- the lemmas and constructions of §3.6, now posed in `notes/conjectures/`;
- the usability of directed horizontal composition, which will show up in practice in the §7.1 experiments;
- the universe question (§4.7), which uniform L addresses once its free structure exists.
