# Check: `sketched-rows-written-out.md`, §§18 and 19, and the step added to Lemma 13b

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request (PRs 3842 to 3844). By hand, argument level.*

**Read here:** Theorem 47 (E4), Theorem 48 (E9), Theorem 49 (E17), Theorems 50 and 50a (E20), Theorem 51 (A24), and "Unique fillers with a parameter" in Lemma 13b. **Not read here:** §§16 and 17, which "Get the groupoid core by comprehension" read, Proposition 35a and Theorem 38a.

## Verdict

| Place | Result |
|---|---|
| Theorem 47 | **right**. The associator of the second product had to be accounted for (**D-1**) |
| Theorem 48 | the construction is **right**. The universal property was **stated too loosely** (**I-1**): it is about symmetric functors, and about groupoids of functors, not categories |
| Theorem 49 (a), (b) | **right** |
| Theorem 49 (c) | **right**, with the coherence of the section 𝒱 said (**V-1**) |
| Theorems 50, 51 | **right** |
| Theorem 50a, comonads with coherences | the statement is **right**, given one more hypothesis (**K-1**). It used Beck's theorem with split objects, which the notes did not have (**K-2**). That is now Theorem 2a of `monads-and-fractions.md`, by me and unread |
| Lemma 13b, the added step | **right** |

The points are written into the note.

## 1. Theorem 47

- *Step 1.* T has every object merely pt, so it is L_X for X₀ = ⊤. ✓ *Step 2.* Theorem F asks that the transports Mⁿ → Mᵐ preserve cartesian arrows over the second Δ. They are functors that keep the unit, so they give maps of nerves, and these do. ✓ X_{0,n} = ⊤ gives the two products the same unit. ✓
- *Step 3.* The pairs of a product ⊡ with an isomorphism to ⊗ that respects the units form a contractible groupoid, so ⊡ may be replaced by ⊗. What is left is the interchange cell and the associator of ⊡.
- **D-1.** The note said "with associativity" and went on to count only the interchange cell. The associator of ⊡ is determined. It is a transformation that respects ⊗, it is trivial when two entries are 1, and (a, b, c) = (a, 1, 1) ⊗ (1, b, 1) ⊗ (1, 1, c). So it is that of ⊗. This agrees with Joyal and Street, whose "multiplication" has no associativity in its definition (from memory).
- *Literature, checked:* Cheng and Gurski, [arXiv:0706.2307](https://arxiv.org/abs/0706.2307), §2: their comparison functor is not locally faithful, and the surplus comes from distinguished elements at the constraints. The explanation in the note, that maps here keep the point, is right.

## 2. Theorem 48

- With f : a ⊗ v → b ⊗ u and g : b ⊗ w → c ⊗ v the composite is a map a ⊗ w → c ⊗ u, as it should be. ✓ Units by naturality and yanking, associativity by superposing, naturality and vanishing. ✓ The product keeps composites. ✓ The unit 1 → (a ⊗ u, u ⊗ a) is an element of V(u ⊗ a, a ⊗ u), a symmetry. ✓
- **I-1.** Two corrections to "strong monoidal functors Int(V) → W are the traced monoidal functors V → W".
  1. The functors have to be symmetric.
  2. It holds for functors and *invertible* transformations. A monoidal transformation between functors out of Int(V) is always invertible, since all objects have duals. Between traced functors out of V it need not be. *Example:* finite sets with bijections, and a line L in vector spaces: n ↦ L^{⊗n} has the monoidal endomorphism that is 1 at n = 0 and 0 elsewhere.

  The row itself, that V embeds in a compact closed category, is not affected.

## 3. Theorem 49

- (a) and (b) are the universal property of the free family, with a point of ∫F fixed. The associativity of the product of V enters where (x ⊗ y) ⊗ z is compared with x ⊗ (y ⊗ z). ✓
- **V-1.** In (c), 𝒱 is a section of Y over Δᵒᵖ, so its values on arrows need coherence. They have it: the pairs (n, J) form a category E with a functor to Δᵒᵖ, (n, J) ↦ J, since α restricts to J′ → J whenever α(J′) ⊂ J. Then 𝒱 is V^⊗ after this functor.
- *Step 4.* J ↦ ∏_J ∫G_j, over J ↦ V^J, is the limit of its values at the one-step intervals in J. So a natural map into it is given at those. ✓ Intervals of one point give ⊤. ✓ For an empty α(j) the component is a point of G_j(1), a map Hom(1, –) → G_j. ✓
- *Step 5.* The lifts of active maps are the convolutions, which are merely in the given groupoid. Lifts are unique, so "merely" is enough. ✓ The fibre over [n] is the n-th power of the fibre over [1], on homs by step 4 and on objects since both consist of the lists. ✓

## 4. Theorem 50

I wrote out the four laws. ε on the outside gives cod(1_a) = a and comp(1_a, c) = c. ε on the inside gives a₀ = a and comp(b, 1) = b. Coassociativity gives cod(comp(b, c)) = cod(c), and associativity. ✓ This is the theorem of Ahman and Uustalu (from memory).

## 4a. Theorem 50a

- *Step 1.* j_*E at j a is the limit of E over the pairs of an a′ in A and an arrow j a → j a′, which form the groupoid B_a. ✓ So U R = P.
- **K-1.** Step 3 applies Yoneda to cod_a : B_a → A as an object of 𝔹_A. So the B_a have to be in 𝔹. Closure under sections over B_a does not give this. With it A = P(⊤) and B are in 𝔹, and also the homs of L. Added.
- **K-2.** Steps 1 and 2 use that U and U′ are comonadic because they are conservative and keep totalisations of split objects. The monadicity theorem of the notes, Theorem 2 of `monads-and-fractions.md`, has a colimit weighted by an algebra instead, and the form with split objects was recorded there as not done (row B21). It can be done now: the resolution of an algebra is coherent by the free adjunction (`last-literature-rows.md` §1), and it has the algebra as its colimit in families, by Lemma M. This is **Theorem 2a**, for (∞,1)-categories, as *Higher Algebra* 4.7.3.5.
- *Limits in step 1.* 𝔹 has finite limits only. The totalisation of a split object is still there: at a it is the fibre of x → A. Written in.
- **K-3.** *Step 2, pullbacks.* "U creates them" needs an argument with this definition of a comonad. The pullback of the cofree resolutions is cofree at each level and split after U. Written in.
- *Step 2, the rest.* Hom(W, R(ΣE)) is Hom(U W, ΣE), and the pullback takes the part over A. ✓ A = P(⊤) → P(A) → P(⊤) is the identity, as R(⊤) is last, so the point over a is a map cod_a : B_a → A with the same a. ✓ K(E)_a is the fibre of Fun(B_a, ΣE) → Fun(B_a, A) at cod_a, that is, the sections. ✓
- *Step 3.* For U′ ⊣ R′ composition with R′ is left adjoint to composition with U′, so maps ω_a → ω_{a′} are maps K(–)_a → (–)_{a′}. ✓ By Yoneda these are the value of (–)_{a′} at cod_a, the fibre. ✓ L is a category with all coherence, as a full image. ✓ This is the good idea of the proof.
- *Step 4.* The map G R′E → j_*E at a sends a section s to its values at the arrows b out of a, since b acts on R′E as evaluation at b. So it is the identification. ✓ G is fully faithful on cofree objects, by the two adjunctions, and a comonadic functor is given by coalgebras over the cofree objects. ✓
- *Step 5.* Both round trips are over the given A and B. ✓

*Literature:* that comonads on polynomials in groupoids are Segal families is the expected form of Ahman and Uustalu's theorem. I did not find a source to compare it with, and did not search widely.

## 5. Theorem 51

- *Step 1.* With i = n − j, d_l s_{i−1} = s_{i−1} d_{l−1} for l > i, and l − 1 > n − 1 − j, so s_{i−1} takes N^j_{n−1} to N^j_n. For l′ ≥ i, d_{l′} d_i = d_i d_{l′+1}, so d_i goes back. So the sum splits. ✓ The range is 0 ≤ j < n, and the induction uses N^j_{n−1} with j ≤ n − 1. ✓
- *Step 2.* After s_{i−1} the next index is at most i − 1, so the order is decreasing and each surjection occurs once. ✓
- *Step 3.* If neither δ nor δ′ is 1, then δ δ′ misses at least two elements. ✓
- *Step 4.* The other summands are the images of degeneracies, and by step 2 these are a complement of the common kernel. As the summand of 1 lies in the kernel and is also a complement, the two agree. ✓ Every injective δ ≠ 1, d⁰ misses some i ≥ 1. ✓
- *Literature, checked:* *Higher Algebra*, Theorem 1.2.3.7, with the same hypothesis.

## 6. Lemma 13b, unique fillers with a parameter

T × ΣZ and T × Σ∂Z have the same chains over the constant maps [m] → [1]. Over a map that jumps once, the chains are T_m × Z and T_m × ∂Z. ✓ The homs of I → Q have unique fillers for ∂Z → Z, with any parameter by the case k − 1, and products of homs keep this. ✓ Maps of families over Δ are an end of the maps from level n to level m, and for each pair the filler is unique. ✓ The gap was real: my proof used a parameter H with arrows and argued at each pair of objects only.

## 7. Items

| Item | State | Owner |
|---|---|---|
| D-1, I-1, V-1, K-1 to K-3 | written into the note | done |
| A reading of Theorem 2a of `monads-and-fractions.md`, which I wrote | open | "List wanted results from the literature" |
| §§16 and 17 | read, `sketched-rows-16-17-check-2026-12-23.md` | done |
| Proposition 35a and Theorem 38a | unread; the note asks the coordinator for a reader | "List wanted results from the literature" |
