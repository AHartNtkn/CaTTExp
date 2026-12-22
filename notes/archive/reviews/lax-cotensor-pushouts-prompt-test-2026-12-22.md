# Test of `outbox/lax-cotensor-pushouts.md` (PR 1701): fixes

*2026-12-22, thread "Check the DJ over L derivation". All four README tests were run on the whole text, and each question was tried cheaply.*

**Verdict: NOT READY.** No collapse was found. Two questions are mislabelled or ill-posed, and rule 2 fails test 4.

## Test results

- **Test 1 (collapse).**
  - *Empty object:* T has no colimits or initial object, so there is no point of ∅ to find.
  - *Arbitrary fillers:* rules 2 and 4 only produce Λ's and comparisons.
  - *Inv on an arbitrary cell:* rule 3's clauses are all sound. Whiskering an inv cell gives an inv cell, and Λ of inv components is inv.
  - No collapse.
- **Test 2 (compare with the spec).** F3, F4, F5 and F6 below.
- **Test 3 (two presentations).** C_K is defined on computads. Two computads presenting the same shape, such as D² against the collapsed I ⊗ D¹, give C's whose comparison is exactly the question (Q2 at j = 1). So there is no hidden inconsistency, but the test is the question itself.
- **Test 4 (chosen comparisons).** Rule 2 lists β and η as independent chosen cells with no triangle, and Λ on cells only between Λ's. This is the shape that made heads r5 false, and the spec is being repaired the same way (F2).

## Exact fixes

**F1 (Q1 and Q2 labels; Q2 is not an instance of Q1 as written).** Q1 asks for "a pushout along an inclusion Θ₀ ⊆ Θ₂". Q2 sets Θ₀ = E ⊗ Dʲ and Θ₂ = E, but E ⊗ Dʲ is not a subcomplex of E: the inclusion is into Θ₁ = I ⊗ Dʲ. Replace in Q1 "along an inclusion Θ₀ ⊆ Θ₂" with "along an inclusion Θ₀ ⊆ Θ₁ and an arbitrary map Θ₀ → Θ₂".

**F2 (rule 2: derive η, give Λ on cells in horn form).** Replace "invertible cells β : legs ∘ Λ(cone) ≅ cone and η : f ≅ Λ(legs ∘ f); Λ on cells (a modification between cones gives a cell between the Λ's)" with:

> invertible cells β : legs ∘ Λ(cone) ≅ cone; and Λ on cells in every dimension, with prescribed boundary: for maps (or k-cells) f, f′ into lim Θ and a modification μ between the cones legs ∘ f and legs ∘ f′, a cell Λ(μ) : f ⇒ f′ with an invertible comparison legs ∘ Λ(μ) ≅ μ (pasted with the β's at the boundary). η is not a separate rule: η_f := Λ(β) between Λ(legs ∘ f) and f, so its triangle with β is Λ's comparison. Naturality of Λ in the apex is likewise Λ of the evident modification.

**F3 (rule 1 drops CaTT's operation case).** "Each side uses every variable" is only the coherence case, and on its own it gives no composites: f ∗₀ g : x → z does not use y. Replace the sentence with:

> Every coherence is an instance of one rule `coh` over a pasting context Γ, with type t → u, in two cases: (operation) t uses exactly the source-boundary variables and u the target-boundary variables, and the term is a full-support cell of the free Gray ω-category on Γ; (coherence) t and u each use every variable and have the same image in the free Gray ω-category on Γ. Only the coherence case is invertible; the Gray interchanger is an operation, not invertible.

**F4 (pseudo pullbacks need marks).** "Pseudo pullbacks are finite limits" does not say how a cone cell is forced to be invertible. Add to rule 2:

> A generator of Θ may be marked; a cone must then have an inv component there (partially lax limits). The pseudo pullback is the limit of a cospan with both arrows marked.

**F5 (cone contexts).** "An explicit cone context built from Θ by induction on its generators" is not given, but it is needed for Q1's general Θ and for I ⊗ Dʲ. Add:

> For a generator x of dimension 0, p_x : c → x; for a generator t of dimension m ≥ 1, p_t : p_{τt} → p_{σt} ∗_{m−1} (p_{σ²t} ∗_{m−2} (⋯ (p_{σᵐt} ∗₀ t))) (Mikhail, Thm 3.3). When a boundary of a generator is a composite rather than a generator, the component at that composite is pasted from the components of its factors by coherences.

Also say that **restriction along a map of computads K → K′**, sending generators to composites, is Λ of the restricted cone, so that the comparison maps in Q1 are terms of T.

**F6 (rule 4 names objects T does not have).** "(via a structure map between the free objects on Δ, Θ and on their Gray tensor Δ ⊗ Θ of contexts)" refers to free objects, which T lacks. Replace with "(a derivable equivalence C_Δ C_Θ Y ≃ C_{Δ⊗Θ} Y, natural in Y)". Also state the orientation once, as Map(W, C_K Y) ≃ Map(W ⊗ K, Y) with W on the left. Then (★) and rule 4 use the same order, which matters because Dᵐ ⊗ Dⁿ ≅ (Dⁿ ⊗ Dᵐ)^op.

**F7 (the pushout hypothesis).** "(so that it is also a pushout in Cat_ω)" does not follow in general. Strict pushouts of computads need not be ∞-pushouts, as the Eckmann–Hilton computad shows. Replace with "and assume the square is also a pushout in Cat_ω (as it is for (★), by Campion's Lemma 3.8), with all four complexes loop-free Steiner".

**F8 (Q1's fallback hint is unlikely to work).** "By a model of rules 1–4 in which the comparison is not an equivalence" will probably fail:
- in any model where lim interprets genuine lax limits, the weights glue, so the comparison is an equivalence;
- in strict Gray models, the restriction along an inclusion is a folk fibration, so the pseudo pullback agrees with the strict one.

A negative answer needs a model that separates derivability from truth, such as a term model or a model with non-standard Λ. Replace the parenthetical with "(for instance a model of rules 1–4 whose lax limits satisfy β and Λ on cells but in which restriction C_{Θ₁}Y → C_{Θ₀}Y has no transport along invertible cells)".

**F9 (project context).**
- In "Why it matters", drop "A positive answer to Question 1 removes a primitive invertibility rule; a negative one says which extra rule is needed". Keep one neutral sentence: "The answer decides whether the property 'cells over invertible cells are invertible above level k' can be characterised by one cotensor square with its use rule derived at every level."
- In "Literature search (2026-12-22)", drop the date and the search-terms line. Keep the references.

## Cheap attempts at the questions

- **Q1 when Θ₀ = ∅ or Θ₀ → Θ₂ is an identity: trivially yes.** The cone context of a disjoint union is the concatenation. So say "for instance Θ₀ ≠ ∅" or leave it: it is not the lead's literal reading.
- **Q1 for a union of two subcomputads.** The inverse must transport a cone along an invertible cell at Θ₀. One step is an interchanger with an inv cell. Its inverse comes from the interchanger with the destructor and a naturality coherence, which looks derivable but is not trivial. So the lead question is genuinely open.
- **Q2 at j = 1** is the same transport problem plus the collapse comparison. It is not trivial either.
- **Q3** is fine as conditioned.

## Re-read after PR 1715

**Verdict: READY TO SEND.** All nine fixes are in the text. Re-running the four README tests found no collapse and no new rule mismatch.
- F1: Q1 is now stated over an inclusion Θ₀ ⊆ Θ₁ with an arbitrary map Θ₀ → Θ₂, and Q2's (★) is an instance of it. Its inclusion is E ⊗ Dʲ ⊆ I ⊗ Dʲ, and its map is the collapse E ⊗ Dʲ → E.
- F2 and F3: η = Λ(β), Λ on cells in every dimension with prescribed boundary, and both cases of `coh` are in place.
- F4 and F5: the marks give the pseudo pullback, and with both legs `inv` its cone is the pseudo one. The cone contexts and restriction-as-Λ make every comparison map a term.
- F6 to F9: the orientation is fixed, and rule 4 names no free objects. The Eckmann–Hilton caveat explains the pushout assumption. The model-separation remark stays, and no project context remains.

One optional point, not blocking. Rule 2 defines C_K Y as the limit over K° and calls it the lax cotensor, which implicitly claims that cones with apex W over the constant K°-diagram are the maps W ⊗ K → Y in the fixed orientation. A researcher may check it, because reversing every direction also swaps the factors of ⊗ (Ara–Maltsiniotis). A clause saying "with this convention, cones with apex W are the maps W ⊗ K → Y" would make the claim explicit.
