# Soundness of `invertible-cells-by-coherence.md` (PR 2789), §6, with §2's rule

*2026-12-23 (S3 updated for the second version of the note, PR 2813), by "Get the groupoid core by comprehension", at the coordinator's request. Argument level. Read against `pseudo-vs-gray.md` Theorem 2 (the soundness of the present (coh), row 2 of `kernel-soundness.md`), `mark-schemes.md` 8b (formers act on paths), and `inverses-for-different-reasons.md` §3. "Decide whether the kernel needs marks" reads §§2 and 4.*

## Verdict: sound, in complete models, with S1–S5 and one repair (S3′)

The argued soundness of §6 holds. The step the author flags holds, but by a different and simpler route than "the wider class of terms": the present (coh) is sound by a statement about **all** cells of the free model, and that statement covers the new terms once two small facts are stated (S1). (E) needs its side condition made explicit (S2). (eqv) is sound in complete models (S3). Lemma E has a gap between steps 2 and 3, and making (eqv)'s arity take two inverses repairs it (S3′). Path-functoriality is the input already used by (ind) and (CYL-ind) (S4). The rule gives no inverse of a directed cell or of the interchanger (S5).

## S1. Parallel cells with equal values, for the wider class (the flagged step)

The present (coh) is sound by Theorem 2 of `pseudo-vs-gray.md`. The coherence case goes to "the invertible cells that (D) provides between parallel cells with equal strict image". Here (D) says: the free (∞, n)-category on the generators of K is equivalent to ν(K) (Campion; the hypotheses are discharged in that note). That is a statement about **every** cell of the free model W(Θ₀), not about a class of terms. So the wider class needs no new coherence theorem, only two facts:

- **(a) The new terms are cells of W(Θ₀), with the strict images the rule assigns.** A coherence over a mixed context Θ′, at pure indices over Θ₀, is interpreted by extension along the equivalence ⟦Θ′⟧ ≃ ⟦Θ′₀⟧. That interpretation is natural in morphisms of models, since it is a section of a family over the space of Θ′-tuples. So in any model M with σ₀ : Θ₀ → M, it is the image of the same construction in W(Θ₀) under the induced map W(Θ₀) → M. Its image in ν(K) is computed with every ≡-cell sent to an invertible cell of ν(K).
- **(b) ν(K) has no invertible cells other than identities.** K is a Gray tensor of pasting diagrams, a loop-free Steiner complex. A cell of ν(K) has a top chain with non-negative coefficients in the basis. If x and y compose to an identity, their top chains add to zero, so both are zero. So "a term of type ≡ and an arrow |c| have the value of an identity", and "a coherence over a mixed context has the value of its contraction", are exactly the images under W(Θ₀) ≃ ν(K).

With (a) and (b), two parallel terms of the wider class with equal values in 𝔉(Θ₀) are images of parallel cells of W(Θ₀) with equal image in ν(K). So they are joined, by (D). **The step holds.** For the slot case, the planar pasting contexts of (SLOT-coh), the same argument applies with that row's soundness in place of Theorem 2. *Write (a) and (b) into §6.*

## S2. (E): Δ → Γ₀ is an equivalence

For c : u ≡_B y, the space of pairs (y : B, c : u ≡ y) is the based path space of the core of B's object at u. It is contractible. So the restriction ⟦Γ₀⟧ → ⟦Δ⟧ is an equivalence, and a term of A[κ] over Γ₀ extends uniquely, up to contractible choice, to a term of A over Δ. This is the step used for (ind) already. **It holds.** The side condition should be stated precisely, because the examples depend on it:
- "u does not depend on y" must be read **transitively**: no variable in the support of u, or in that of B, depends on y.
- y and c are variables, and c does not occur in u or B.
- The permutation that brings y next to c moves only entries that do not depend on y into the support of u.

The refused loop c : x ≡ x fails the first point, as it should.

## S3. (eqv), in complete models (second version; it replaces the old (B))

*The first version of this review checked the contraction (B). The second version of the note, PR 2813, drops (B), and this section now checks (eqv) instead.*

(eqv) is sound in complete models. Let t be an arrow with s, l : s ; t ≡ 1 and r : t ; s ≡ 1. Then t is an equivalence. By completeness, t is |e| for an invertible cell e : x ≡ y, unique up to contractible choice. So setting eqv := e and eqv° := the given cell is a legal choice, made uniformly in the arity. The note's reason for making (eqv) an operation instead of a contraction is correct. With a single s, the space of (s, l, r) over an equivalence t is not contractible: once (s, l) is fixed, r ranges over a space equivalent to the loops on 1_x. So contracting that group would be unsound. As an operation, (eqv) only picks a cell, and that needs no contractibility.

The caveat on models stays. Any model used for counterexamples must be complete, or (eqv) must be dropped there. That includes strict ω-categories with ≡ read as equality, independence models, and the models of `kernel-without-marks.md` Theorem 2.1. The note says this for the bare core. State it in §6 too.

## S3′. Lemma E, step 2 → 3: a gap, with a one-line repair

Step 2 joins two data D, D′ for one t only in the reading with two inverses, (s, l) and (s′, r), each of which is contractible. But ê takes (eqv)'s single-s data (s, l, r). As shown in S3, r is not determined by (t, s, l) up to ≡. So two single-s data for one t need not be joined. Step 3 moves ê along a path of single-s data, and step 2 does not give such a path. The conclusion is still true in complete models, because |–| from ≡ to the core of → is an equivalence. But the derivation as written does not reach it.

**Repair (recommended):** give (eqv) the arity with two inverses: x, y, t, s, l : s ; t ≡ 1_y, s′, r : t ; s′ ≡ 1_x. It is just as sound, since this space is contractible over equivalences. Then step 2 gives a path in the arity space itself, and step 3 goes through as written. *Alternative:* define ê on data with two inverses, as (eqv) at (t, s, l, r̃), where r̃ is r moved along s ≡ s′ (s ≡ s ; t ; s′ ≡ s′). Either way, `completeness.py` should run step 2 with the two-inverse data.

## S4. Every former acts on paths of its parameters

The extension along ⟦Γ₀⟧ ≃ ⟦Δ⟧ needs ⟦A⟧ to be a family over the space ⟦Δ⟧, for A built from any formers. This is the semantic fact of `mark-schemes.md` 8b, which the (Core) condition of (CYL-ind) and the soundness of (ind) use already. It comes from each former's interpretation:
- formers with a universal property are determined up to contractible choice, so they form families (`inverses-for-different-reasons.md` §3);
- limits are pseudo;
- residuals and multimap objects are objects;
- coherences are sections.

I found no former whose formation reads the syntax of a parameter. SC reads syntax, but only of the pattern A₀ over Θ, never of A over Δ. **It holds.** One thing to watch: the new rule applies to every cell type, whereas (ind)'s motive had restriction P9 (not ⋆). The rule asks "A a cell type", so ⋆ is excluded here too, and nothing changes.

## S5. No inverse of a directed cell or of the interchanger

- *Semantically:* by S1–S4 the rule is sound in ∞Cat with lax transformations. There a directed generator and the lax interchanger of two directed cells are not invertible, so no derivation can give their inverses.
- *Syntactically,* the cases I tried:
  - The inverse g → f of α : f → g over a pasting context fails the operation case (its source does not have the support ∂⁻Θ₀). The type f ≡ g fails the coherence case (the values differ).
  - Adding an ≡ to swap the ends, Δ = (…, α : f → g, c : f ≡ g) with type α ≡ |c|: contracting g := f gives α : f → f. That is not a pasting context, and no pattern (Θ, A₀) with Θ contracting to a pasting context matches, so it is refused. This is correct: α and c are unrelated.
  - With c : f ≡ g, the type g → f is accepted, as the transport of 1_f, that is |c⁻¹|. This is correct.
  - The reverse interchanger of α and β: its two sides differ in the two-tier Gray-strict 𝔉, so it is refused. With one factor invertible (c : f ≡ f′), contraction makes both sides equal, and the invertible interchange is accepted. That is pseudo-naturality at an invertible cell, which is sound.

**It holds.**

## Remaining

- §6 *Canonicity* is not worked out (the author says so). Owner: the author, with "Prove the whole kernel sound" for the row.
- The side condition is the present two-tier one. The uniform side condition still depends on the conjectural 𝔉ᵤ of `pseudo-vs-gray.md`. The new rule inherits that, and adds nothing to it.
- The fibration structures (O10) are outside the rule, as §6 says. Owner: "Settle the kernel mark judgment".
