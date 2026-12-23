# Reading of `literature-rows-written-out.md`: §1, Theorems 5, 5a, 6a and 10

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. Read against today's `spec/kernel-summary.md`.*
- *First reading:* §1 (Theorems 1–2, Lemma 3, Proposition 3a), Theorem 5 in its first form, and Theorem 10.
- *Second reading (PR 3691):* Theorem 5 with a chosen groupoid K of objects, Proposition 5a, Theorem 6a, and Propositions 3b–3d.

## First reading

**§1 holds.**
- E is a first signature: λ into Hom_X(a, a) unfolds as a target that is a limit, and its cells are ≡-cells between maps.
- H(σ) is a last structure: (W, D ×_ℕ P ▸ Y) has fixed objects beside W, and the boundary condition is an ≡-cell.
- *Theorem 2.* λ takes the filler at l(p) and reads it through Lemma 3. Lemma 3 puts I in front, which is why it takes off the first factor. The ends are a_p, because σ at l(p) is (a_p, a_p), and λ(a), λ(b) are the second clause of the definition. Uniqueness is by (lift).
- *Lemma 3.* The base case is right. The step holds because ⊗ preserves the quotients and is associative. The Steiner boundary gives source and target {0} ⊗ D_n and {1} ⊗ D_n in every dimension, so the orientation agrees with D_n ⊗ I with its ends collapsed. "For all n at once" needs a locus over ℕ, which is available.
- *Proposition 3a.* (1) is by contraction, (2) by composition, (3) by the system of pairs. Both witnesses are again composable pairs.

**Theorem 5, first form: false** for an A with isomorphisms that are not identities.
- The signature reads A only through C_k = Core([⟦[k]⟧, A]), so it is invariant under equivalence. Bénabou's lax functors are not.
- The indiscrete category on S is equivalent to ⊤, so it gives monads and not V-categories.
- This led to the form with K.

**Theorem 10 (Quillen B) holds.**
- |B| is the pushout B ← V ⊗ I → V, by Lemma 10 at all arrows. That is the right object because B is an (∞,1)-category.
- The descent to L′ is the derived descent along a localisation.
- Step 3 is universality at ≡, with E ⊗ I ≃ E × I for groupoids E (Theorem C′, so (C1′)). The pushout inverts the lifts, and the vertical arrows are already invertible.
- The adjunction a ↦ (a, f a, 1) is correct.

## Second reading

**Theorem 5.1 against Bénabou, for K a set.**
- A is a 1-category and K a set, so C₁ = Σ_{x,y ∈ K} Hom_A(a x, a y) is a set, and so is every C_k.
- A structure on a 2-category B consists of:
  - u(x) for x in K;
  - m(f) for each arrow;
  - c(f, g) : m(f) ; m(g) → m(f ; g) and e(x) : 1 → m(1_x);
  - associativity over C₃ and the two unit laws over C₁, with the associator and unitors of B as coherences.
- Bénabou's definition for a 1-category source has exactly these data. The functoriality of F_{x,y} and the naturality of φ are empty for discrete homs. His three axioms are the three equations. B is a bicategory up to biequivalence, here X : ⋆^{≤2}.
- **So 5.1 agrees with Bénabou, for the category with object set K and homs A(a x, a y).**
- The indiscrete case (A = ⊤, K = S) gives C_k = S^{k+1}, which is V-categories with object set S. ✓ 5.2 and 5.3 hold.

**Proposition 5a holds.**
- The entries x_{k,S} for |S| ≥ 2 are ≡-cells whose boundary, after contracting the lower ones, is a sphere of coherences. So their type is inhabited by a coherence, and the choice they add is contractible.
- The structures are therefore the normalised lax functors up to equivalence of the data.
- The n = 3 example matches the count: cells of dimension n + 1 are ≡, and higher ones are left out.

**Theorem 6a holds.**
- *Encode.* G is the free fibration on K → K × Q, with fibre Hom_Q([k₀], x) after contracting over the groupoid K. Encode sends 1 at [k] to 1_k.
- *Decode.* B′ is a 1-category, since maps of families of sets form sets. P is the pullback of [I, B′], with propositional homs over arrows of Q. Its sections are the maps E → G: the classifier with a directed parameter, through descent at →. P is a Q-structure, because [f m] ≡ [f] ; [m].
- *Step 5.* It uses Img of the (−1)-truncation, a section by uniqueness, then (E′) and (img).
- *Step 6.* Hom equivalences at the [k] extend to all objects, since being an equivalence is a proposition and every object is merely some [k].
- The final remark holds, because an isomorphism of a 1-category Z is a path by (eqv).

**Propositions 3b–3d hold.**
- *3b.* The witness for (φ, g) is a list of three letters:
  1. the g-letter of ρ(d) whiskered by (g ; d), from g ; d to h ; d ; g ; d;
  2. λ(d) whiskered by h and d;
  3. ρ(d).
  (φ, h) is the mirror image. The witnesses of lists are lists, by 3a.2, and the recursion is on lists.
- *3c.* "Theorem 1 read from right to left" needs the map E → Hom(a, a) to send a to d ; g and b to 1, which an ω-equivalence (d ; g) → 1 gives. Two out of three uses g ; d ∼ 1, which follows from 3b.
- *3d.* The inverse data entries have sources in a last structure, the maps from E into homs of Z, with Z only in targets. That is allowed in a first signature. Their targets unfold into entries that end in Z. Completeness at n = 0 gives maps E → Y ≃ maps ⊤ → Y, so ⊤ has the universal property of Ê.

No corrections are needed in the second reading.
