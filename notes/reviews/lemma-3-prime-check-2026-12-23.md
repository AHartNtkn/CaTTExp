# Check of Lemma 3′ (`surface-faithfulness.md` §3.1.2)

*2026-12-23, thread "Verify coherence for homwise Steiner diagrams", at the coordinator's request. Argument level. 𝔉(D) is the free Gray-enriched category on D.*

## Verdict

**The lemma holds.** Loops, identity boundaries and compound boundaries do no harm. The two facts about 𝔉(D) are true for every computad, and §1 gives a proof that uses no loop-freeness. Step 5 is right, and §3 gives the argument in full. One case is missing: **arrows of dimension 1** (§2). It is easy, but step 2 is false there as written.

## 1. The two facts about 𝔉(D)

Steiner's theory does not apply to D, and it is not needed. What is needed is a count of generators, and that exists for every computad.

**(F1) The homs of 𝔉(D) are free ω-categories.** The generators of 𝔉(D)(x, y) are the words g₁ … g_n of composable generators of D from x to y, of dimension Σ (dim gᵢ − 1). The empty word is 1ₓ.
*Proof.* Add the generators of D one at a time. To add g with boundary ∂g in the hom from a to b is a pushout of Gray-enriched categories along ∂Dᵏ → Dᵏ, k = dim g − 1. Each hom of the pushout is built in steps (Schwede–Shipley's filtration of a free extension). The step for words with j copies of g attaches

    𝒞(x, a) ⊗ Dᵏ ⊗ 𝒞(b, a) ⊗ Dᵏ ⊗ … ⊗ 𝒞(b, y)

along the part where some Dᵏ is replaced by its boundary. The Gray tensor of free ω-categories is free on products of generators, and a pushout-product of two free extensions is a free extension (Ara–Lucas, *The folk model category structure on strict ω-categories is monoidal*). So each step adds the words with j copies of g. The boundary ∂g may be any pair of parallel cells, and a = b is allowed. ∎

**(F2) The count.** In a free ω-category C let [x] be the number of times each n-generator occurs in the n-cell x. For n ≥ 1 this is well defined for every C: take the ω-category with one cell in each dimension below n and the free commutative monoid on the n-generators in dimension n. (For n ≥ 2 this is an ω-category, and for n = 1 the monoid is one as a category with one object.) Every boundary condition holds in it trivially, so freeness gives the map. For n = 0, [x] is x itself. Then for n ≥ 1:
- [x ∗ₖ y] = [x] + [y];
- x is an identity iff [x] = 0, since an n-cell of C is a composite of n-generators and identities.

**(F3) Tensors.** The composite of a p-cell x of 𝔉(D)(x₀, x₁) with a q-cell y of 𝔉(D)(x₁, x₂) has [x ⊗ y] = [x] · [y], where words are multiplied by writing them one after the other. The coefficients are natural numbers. So [x ⊗ y] = 0 iff [x] = 0 or [y] = 0.

*This is where loops could have done harm.* With loops, two different pairs of words can give the same word: α · αα = αα · α. So the map on generators is not injective. But nothing cancels, since all coefficients are positive.

*The smallest loop example.* Let D have one object x and one cell α : 1ₓ → 1ₓ.
- The hom has one generator αⁿ in each dimension n. The interchanger χ(α, α) has the value α ⊗ α, with count αα. It is not an identity, so the lemma says nothing about it. That is right, since it is the braiding.
- χ(α, 1) has count 0, and it is a cell of type ≡, by contracting its second factor.
- The full braiding, which composes χ(α, α) with unit coherences, has the count αα too. No composite can lose it.

**Passing from V_∞D to 𝔉(D).** (A), (U), (D₀) and (ii) hold in 𝔉(D), where a coherence between ends of equal value is an identity. So there is a map V_∞D → 𝔉(D), and an identity goes to an identity. Only this direction is used. The converse is false and is not claimed: interchange inside a hom is an equation in 𝔉(D) and not in V_∞D. The lemma is in fact true, and more useful, under the weaker hypothesis that **the value in 𝔉(D) is an identity**.

## 2. The missing case: dimension 1

Let z be an arrow between objects. Its value is a word of 1-cells, a 0-cell of a hom, and "identity" means the empty word. Step 2 uses that x ⊗ y is an identity iff one factor is. For words of 1-cells this is false: f ⊗ 1ₓ = f. What holds is stronger. A word is empty iff all its factors are.

*Repair.* Let z = coh_{Δ₀, p → q}[σ] with Δ₀ a chain of n arrows and p, q its ends. If the value of z is 1ₓ, all σ(fⱼ) have the value 1ₓ, so σ(fⱼ) ≡ |dⱼ| by induction. Replace every fⱼ by a cell of type ≡. The context contracts to a point, and p ≡ q becomes x ≡ x. Go on as in step 6. ∎

In step 2 for dim z ≥ 2, say that a factor Θⱼ that is a point never counts as an identity, also when σ(fⱼ) has the value 1ₓ. Its count is one word, possibly the empty one, and not 0. So the i that is found has dim Θᵢ ≥ 1, as step 3 needs.

## 3. The other steps

- *Step 2.* "Top cell" means a cell of dimension dim Θᵢ. Cells of lower dimension that are not faces of others occur only in lower faces. With F2 and F3 the count of the value of z is Π Σ_t [σ(t)], over the top cells t of each Θᵢ. It is 0 iff one factor Σ_t [σ(t)] is 0, that is, iff all σ(t) in one Θᵢ are identities. ✓
- *Step 3.* A target of a top cell of Θᵢ bounds only top cells of Θᵢ. So the contraction touches nothing else, and removes each target with its cell. What is left is a pasting context in the inherited order. The term displays this list. ✓
- *Step 4.* The same count over Δ″. ✓
- *Step 5.* Let d := dim Θᵢ.
  1. *All other factors are points.* Then p has the variables of ∂⁻Θᵢ and of the points. These are all variables except the top cells and the targets that are not sources. They are exactly the variables of Δ″. q has the last target of each chain a₀ → a₁ → … → a_r of top cells, and κ sends a_r to a₀. The other variables of Δ″ lie in both boundaries. ✓
  2. *Some other Θⱼ has dimension ≥ 1.* Then p has faces of the form ∂^±Θᵢ ⊗ (the tops of the others) and Θᵢ ⊗ … ∂^±Θⱼ …. So every top cell of every factor occurs in p, with its faces. A cell m of Θⱼ that is not a face of a top cell has dimension < dim Θⱼ ≤ N − 1, for N the dimension of the total cell. It occurs in the faces of the total cell of dimension dim m ≤ N − 2, which are also faces of p. So p uses *every* variable of Δ₀, and so does q. After the contraction both are full. ✓

  A term mentions every generator that occurs in its value, so these statements about values give the statements about variables.
- *Step 6.* z has p and q in its type, and these may contain the top cells. So the replacement is done in the context Δ₀ with cᵢ : s_t ≡ t_t and e_t : |c_t| ≡ t for the top cells t of Θᵢ. It contracts along e_t, then c_t. Over it, Inv(coh_{Δ₀, p → q}) has an element by two coherences, and σ with (d_t, –) is an instance. No separate moving is needed. ✓

*Run:* the case χ(α, β) with α of type ≡ is accepted in the Rocq kernel, and with both cells directed it is refused (`rocq/Core/ContractExamples.v`, `interchange`, `interchange_directed`).

## 4. The use in Proposition 3

A join of two lifts of v is a lift of 1_v, relative to the boundary, so Lemma 3′ applies, also for joins between objects, where the case of §2 is needed. Fillers are joins one dimension up. The collapse lemma uses the same. D^→ may have loops and identity boundaries, for example t_c for c : 1ₓ ≡ 1ₓ, and §1 covers them. The remaining input is (P) itself, which I did not check here.

## Items

| Item | Owner |
|---|---|
| Put §2, and F1–F3 or a reference to them, into §3.1.2, and update the status there and in §4, row 2 | "Settle what the surface may identify" |
