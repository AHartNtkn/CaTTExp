# Reading of `opetopic-tower-of-a-category.md` (S125-H3, T-1)

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. I read Lemma 4, Proposition 5 and §5 first, as the author asked, and then §§1, 2 and 4. It builds on `free-operads-and-slices.md`, which I read just before (`free-operads-and-slices-check-2026-12-23.md`).*

## Verdict

**Theorem 1 holds, and with it Theorem 9 of `free-operads-and-slices.md` for categories, with k a variable.** I found no break. Three points need repair, and all three are written into the note in the same PR:

- **T-2 is a real circularity in how §4 is written**, though the repair is a reordering.
  - The note *defines* W_n := ∫N_d(Id⁺ⁿ). For a variable n, that is exactly the recursion with values in operads that the note sets out to avoid.
  - The rest of the note never uses Id⁺ⁿ. §5 uses only the recursion W_{n+1} ≃ ∫N_d(Com⁺) ×_Ω W_n.
  - So W must be *defined* by that recursion on codes, with ∫N_d(Com⁺) and Ω coded once for all n. W_n ≃ ∫N_d(Id⁺ⁿ) is then a consequence: it is §5 for the terminal category, where 𝔹_n = Id⁺ⁿ.
  - Theorem 6 needs only sets of codes and homs that are sets. So the rigidity of opetopes is not needed for the construction either.
- **T-1 (Lemma 4, existence on arrows).** "By κ̂ these subtrees are composable in the way of t(S′, κ′)" is asserted for a general map of Ω. It holds, but the argument should go through the generators:
  - Every map of Ω is a composite of isomorphisms, degeneracies, inner faces and outer faces (Moerdijk–Weiss).
  - I checked the generators. An inner face leaves t unchanged. An outer face at a leaf vertex replaces a subtree by a corolla. Cutting off the root gives a subtree. A degeneracy at a vertex with no inputs, where T_v = η, gives a degeneracy. An isomorphism permutes.
  - Uniqueness, which comes from the values at the leaves of S′, then makes the composites agree, so the general case follows. Written in.
- **T-3 (§5, the category J(w)).** "An arrow from each object of the copy to its image" does not say how these arrows compose.
  - J(w) has to be the *collage* (cograph) of the functors J(e) → J(t w) and J(e) → {e⁺}. That means Hom(j, k) = Hom_{J(t w)}(image j, k) for j in a copy and k in J(t w), and one arrow to e⁺.
  - The functoriality of J in w has to carry the cocone along: for w′ → w, the cocone components commute with ℓ(w′) → ℓ(w). Otherwise q is not natural.
  - With both, the limit formula for ℤ is right. Written in.

## Lemma 4, which I was asked to press

- *t on objects.* Each vertex of S has a tree T_v whose vertices are the inputs of v and whose composite is the output corolla. t substitutes the T of the vertex above each input, so the vertices of t(S, κ) are the leaves of S.
  - At an edge alone, t is the corolla. A vertex with no inputs needs T_v = η, with a unary output.
- *κ̂.* An edge e goes to the subtree t(S_e). A vertex w goes to T_w as a tree of those subtrees. Over Com⁺ this gives back κ, so κ̂ is over κ.
- *Arrows.* A map S′ → S sends each leaf ℓ of S′ to an edge e of S. The map F(t(S′)) → F(t(S)) is then fixed by sending the vertex ℓ to t(S_e). Uniqueness is right, because κ̂′ sends the leaves of S′ to the generators. For existence see T-1.
- *Coherence.* ∫N_d(Com⁺) is a 1-category. Its fibres are 1-groupoids: corollas with their permutations, and trees. Ω has sets as homs. So a functor needs only identities and composites, and uniqueness gives both.

## Proposition 5, which I was asked to press

- *The map* is b⁺ ∘ κ̂. It is natural by Lemma 4 and lies over ∫N_d(Com⁺).
- *At η and at corollas* both sides are an operation of N, and a tree of operations of N with its composite.
- *The Segal condition of the right side.* Glue S from S₁ and S₂ at the leaf e of S₁.
  - The value at S₁, restricted to e, is the operation at the vertex v = e of t(S₁). The value at S₂, restricted to e, is the composite of t(S₂), because the root edge e → S₂ goes to the map from the corolla to the whole of t(S₂).
  - So the pullback is a decoration of t(S₁) and of t(S₂), with a path from the operation at v to the composite of t(S₂). Given the decoration of t(S₂), the operation and the path form a contractible choice. What is left is a decoration of t(S₁)[t(S₂)/v] = t(S). Correct.
- *Both sides are contravariant families with groupoid fibres over Ω.* The right side is the pullback of a right fibration along t, followed by a right fibration. So "Segal and equal at η and corollas" gives the equivalence.

## §5, which I was asked to press

- *𝕌.* 𝕌_{n+1} = t\*𝕌_n because ℓ_{n+1} = ℓ_n ∘ t_n. So ∫𝕌_{n+1} ≃ ∫N_d(Com⁺) ×_Ω ∫𝕌_n, using the recursion for W (T-2).
  - "𝕌_n is Segal over Ω" is a property. Its step uses Lemma 2 and Proposition 5 for the operad of 𝕌_n at a variable n, and both are theorems about any given operad. So induction over ℕ applies.
  - Lemma 2 with ℕ as parameter then gives 𝔹. At n = 0, 𝕌₀ = N_d(C) and 𝕏₀ = N(C)₀ = X₀.
- *ℤ and J.* With J the collage (T-3), the limit over J(w)ᵒᵖ is as follows. The values on the copies are fixed by those on J(t w), and the value at e⁺ is an element of 𝕌(e) whose image under q_e is the restriction. That gives ℤ(w) ≃ ℤ(t w) ×_{∏_e ℤ(e)} ∏_e 𝕌(e).
  - I checked the examples. ℤ₀ = ⊤. For t(w) = [k], J(w) is k + 1 objects e⁺ over [0], so ℤ₁(w) = X₀^{k+1}, the decorations of a chain of k arrows of Id/X₀.
  - The formula is the nerve of (𝕄_n)_{𝕏_n} at t w, pulled back along t. By Proposition 5 and Lemma 3 it is the nerve of 𝕄_n/𝕏_n.
  - The induction over ℕ works in the same way as for 𝕌.
  - ℤ(w) is defined once, as a limit over a family of finite categories, which is a section object over J(w). So no recursion with values in families is needed: the recursion is only in J, on codes.
- *q and the proof of Theorem 1.*
  - q_{n+1}(u) = (q_n(u), (u|_e)_e). The cocone of J(w) is that of J(t w), and at e⁺ it is ℓ(e) → ℓ(t w). That is the map that 𝔹_n → (𝕄_n)_{𝕏_n} induces on the ⁺ construction, which uses that Proposition 5 is natural in N.
  - By Lemma 3.2, (𝔹_n)⁺ → ((𝕄_n)_{𝕏_n})⁺ is the total category of Φ(𝔸_n). So 𝔸_{n+1} ≃ Φ(𝔸_n) for a variable n, and it is an algebra for n ≥ 1. Correct.

## §§1, 2

- **Lemma 2** is the comparison of dendroidal Segal objects with operads that need not be complete. In the literature it appears as Cisinski–Moerdijk for dendroidal Segal spaces, and as Chu–Haugseng–Heuts (*Two models for the homotopy theory of ∞-operads*) against Segal objects over the category of operators.
  - In step 1, "dropped with what is above them" describes the inner face that composes past a level whose element goes to the base point. The k-simplices are forests of level trees whose roots are at various levels, and they are Segal level by level.
  - Step 3 uses Theorem E for the map from the nerve of F(T)^⊗.
  - Correct at the level of argument.
- **§2 and Lemma 3.** N⁺ is functorial by Theorem R. Lemma 3.2 is right: a tree of the n_j and a tree of the f̂_j whose composite in N is n′_i are the same thing, and "at most once" is the same condition.
- **§4.** W₀ = ∫N_d(Id) = Δ, since F(T) → Id exists only for linear trees. The coded data are decidable by recursion on n and on the size of the code. That is a recursion into fixed sets of functions, which the sheet has.
