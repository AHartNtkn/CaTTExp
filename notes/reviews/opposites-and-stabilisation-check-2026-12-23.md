# Reading: opposites in every dimension, and stabilisation (`opposites-and-stabilisation.md`, PR 3778) (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. It reads Lemma 1, Theorem 2 (step 4 first, and step 5 with its variance clause, as "Settle the kernel mark judgment" asked), Lemma 3, Proposition 4 (steps 2 to 4 first) and Theorem 5 of [`opposites-and-stabilisation.md`](../opposites-and-stabilisation.md). It also checks the bound against Baez and Dolan. Argument level.*

## 0. Verdict

| Point | Verdict |
|---|---|
| Lemma 1 (A ≃ L_{N(A)}) | **holds** |
| Theorem 2, steps 1 to 3 (the object C^{op k}) | **holds** |
| Theorem 2, step 4 (functors, by the collage) | **gap (O-1).** "A map to I ... is read off from the homs" is not a construction. M^{op k} is L of a Segal family, and the only way to get a map out of it is functoriality of L along maps of Segal families. That is the open end of `segal-families-by-modules.md` §4, which this note cites itself as open in §4 |
| Theorem 2, step 5 and the clause "f^{op k} is a fibration of the same variance" | **too strong as stated (O-2).** It holds over bases whose homs are groupoids, where the side of ⊗ is invisible. That covers both of its uses, T = Δᵒᵖ in step 1 and I in step 4. Over a general base it fails: the check on homs is the arrow-level condition only, and op_k changes the variance of the hom fibrations at depth k − 1 |
| Lemma 3 | **holds** |
| Proposition 4, step 2 | **holds** |
| Proposition 4, step 3 | **the reason given is wrong (O-3).** The claim, that W_u → Z₂ is a family, is plausible but not proved |
| Proposition 4, steps 4 and 5 | **hold, given step 3.** The bound n + 1 ≤ k − 1 is used correctly |
| Theorem 5 | **holds given Proposition 4.** Uniqueness uses invariance of L under equivalence of Segal families, not functoriality, so O-1 does not reach it |
| The bound against Baez and Dolan | **right**: the same definition, and the same k ≥ n + 2 (§3) |

So the statements are right: opposites as objects, and stabilisation. The proofs have one gap, O-1 for functors. O-3 is a missing argument in Proposition 4, which Theorem 5 inherits. O-2 is a restriction to make.

## 1. Theorem 2

**Steps 1 to 3.** The case k = 1 holds fibre by fibre, by Yoneda among the representables in the pseudo function object. Steps 1 to 3 then hold:
- For k = 2, X^{op/T} has fibres the X_nᵒᵖ.
- op(k − 1) keeps pullbacks over the groupoid X₀, so the Segal condition holds.
- Theorem C gives L with Hom = Hom_Cᵒᵖ⁽ᵏ⁻¹⁾ and the composition of C.
- For k ≥ 3, step 1 uses the variance clause at k − 1 for ∫X → Δᵒᵖ, a base with discrete homs, which is where it holds (O-2). T^{op (k−1)} ≃ T, because the two nerves agree, and L of equivalent Segal families are equivalent. ✓

**O-1, step 4.** M^{op k} is built by steps 1 to 3 from N(M). A map M^{op k} → I has to be constructed. It is true that such a map is determined by a splitting of the objects with no arrows back, but the kernel has no principle that builds a map from that datum. Through Lemma 1 the map would be L_{N(M)^op} → L_{N(I)} induced by N(M) → N(I), and L is not known to be functorial on maps of Segal families. Two repairs:
- **(a)** State Theorem C relative to a base: a Segal family over Δ × T, for an (∞,1)-category T, gives L → T, a family over T whose fibres are the L of the fibres. Then f^{op k} is the case T = I applied to the collage. This needs the construction of `segal-families-by-modules.md` §3 to be stable under base change, which it should be, since B, L and the locus S are all defined by universal properties.
- **(b)** Wait for functoriality of L, which is with "Is the nerve fully faithful".

Until then, Theorem 2 gives C^{op k} as an object, with its homs and composition, and not f^{op k}.

**O-2, the variance clause and its side.** The kernel's Fib is a condition on whole objects, stated with the cotensor of – ⊗ I, on side ◁ (`descent-four-variances.md` §1). Its homwise reading has several levels (GHF Prop. 3.2.12):
- the arrow-level condition, which is what step 5 checks;
- the maps on homs being fibrations of the dual variance;
- whiskering preserving cocartesian cells.

op(k − 1) on homs keeps the first. It does not keep the second at depth k − 1, where op₁ exchanges the variance of the hom fibration. And op_k for k ≥ 2 does not act on ⊗ as a reversal of order, so it does not carry the side ◁ to either side. Only co and op do that. So "a fibration of the same variance" is not right for a general base. **Over a base whose homs are groupoids, all of this disappears:**
- maps into groupoids are fibrations of every variance;
- the whiskering conditions concern invertible cells;
- the two sides of ⊗ give the same cotensor on such a base (four-variances §1).

So the clause holds there, at side ◁ and equally at ▷, by the arrow-level check of step 5. Both uses are of this kind: Δᵒᵖ in step 1 and I in step 4. **Write-in:** "f^{op k} is a fibration of the same variance, at either side, when f is one over a base whose homs are groupoids. Over a general base, f^{op k} is a fibration of the variance with level k − 1 exchanged, if it is one at all." The last part is not proved.

## 2. Lemma 3 and Proposition 4

**Lemma 3.** The map factors through the sub-object Q′ of Theorem A_k. The Lemma G used inside Theorem A_k is the local one of `objects-from-homs.md` §1.4, which is (cells) at a monic map, not the Lemma G of the mirror question. In a (k − 1)-category, the depth-(k − 1) homs of Q′ are sets whose elements are merely the identity, so they are ⊤, and Q′ ≃ ⊤ by induction downwards. ✓

**Step 2.** W_u := Fun(D_k, Y) ×_{Fun(∂D_k, Y)} Z₂, along the constant boundary at u. Its sections are the maps D_k × Z₂ → Y with that boundary, which are the k-cells of Fun(Z₂, Y) at u. Its fibre at z is Ωᵏ(Y, u z). ✓

**O-3, step 3.** "All arrows and 2-cells of Z₂ are invertible, so the universal arrow of Z₂ is invertible" does not follow. The universal arrow is invertible iff Z₂ → [I, Z₂] is an equivalence, that is, iff Z₂ is a groupoid. Z₂ has directed cells in every dimension ≥ k. For k = 3, a 2-cell of [I, Z₂] can carry a non-identity 3-cell γ : α ⇛ α that is not in the image of Z₂. What step 4 needs is that W_u → Z₂ is a family, so that `directed-classifier.md` Theorem 2 classifies it.
- Cells of Z₂ below dimension k go to invertible cells under u, so transport along them is conjugation. ✓
- Cells of dimension ≥ k need lifts too, and nothing in the note gives them. The expected classifying map lands in an (n + 1)-category, so these cells should act trivially. But that has to be shown on W_u, which is a pullback of the restriction r : Fun(D_k, Y) → Fun(∂D_k, Y). r is two-sided over a general base: at k = 1 it is [I, Y] → Y × Y.
- *A check:* for n = 0 and k = 2, with Y′ = B²M, the hom-level map Hom_W(a, a) → BM is an isomorphism, by the interchange a · m = m · a. So it is a fibration there.

A route: first replace Y by its k-connected cover Y′ (Theorem A_k). Both Z's are k-connected, so nothing changes. Then show that W → Y′ is a family by induction on the depth of homs. Each hom of W is an object of the same kind for ΩY′, and at depth ≥ k the fibres are (n − j)-categories over (n + k − j)-categories with k ≥ n + 2. Owner: the author.

**Steps 4 and 5, given step 3.** The fibres are merely W₀. The classifier with the one fibre W₀ has the hom Fun(W₀, W₀), an n-category, so it is an (n + 1)-category. n + 1 ≤ k − 1 ⟺ k ≥ n + 2. ✓ In step 5, "maps Z₂ → W₀ are W₀" needs Lemma 3 with a parameter, applied to the targets Fun(V, W₀), which are again n-categories. One sentence. ✓

## 3. The bound

- **Baez and Dolan's definition.** A k-tuply monoidal n-category is an (n + k)-category with one j-morphism for every j < k. That is the note's definition, with "merely the identity" for "one". Their hypothesis: for k ≥ n + 2 the forgetful map from (k + 1)-tuply to k-tuply monoidal n-categories is an equivalence. Theorem 5 is the half of this that concerns objects: Ω is essentially surjective with a unique delooping. The half about maps is left open, as the note says.
- **The small cases agree.** For n = 0 the bound gives k ≥ 2, commutative monoids. For n = 1 it gives k ≥ 3, symmetric monoidal categories. And k = n + 1 is not stable: braided monoidal categories are not symmetric.
- **The truncation matters.** "n-category" has to be `trunc`: cells above n are identities. For (∞, n)-categories the statement is false, as E_k-spaces show. The note uses `trunc (n + k)`. ✓
- **Lurie (from memory, as the note says).** In Higher Algebra the stabilisation is stated for E_k-algebras in an m-category, and the bound depends on m. BD's n-categories form an (n + 1)-category, so the two bounds should agree, but I have not checked the exact form of HA 5.1.1.7 and 5.1.2.3. The comparison of the operadic form with deloopings is row E14.

## 3a. Corollary 2 of `segal-families-by-modules.md` §4a (stabilisation on maps)

*Added at the coordinator's request (PR 3794).* **It holds, given Proposition 4.** So it inherits O-3, and nothing else.
- *Theorem E with vertices ⊤.* It identifies pointed maps Z₁′ → Z₂′ with maps of the nerves on the point, over Δ. Maps of simplicial objects commute with degeneracies, so at each level they preserve the identity chain, and are pointed. ✓
- *The source nerve is the X of Theorem 5 step 2.* That is uniqueness, step 4 there, which uses invariance of L and not functoriality. ✓
- *The freeness.* X¹ ≃ Z₁ ⊗ S¹, the copower by the simplicial circle Δ[1]/∂Δ[1], with sums taken among pointed (n + k)-categories.
  - Proposition 4 makes Z₁ᵃ × Z₁ᵇ the sum against every pointed (n + k)-category, so in particular against the powers of Z₂, which is the target here.
  - So maps X¹ → X² are maps Z₁ ⊗ Δ[1] → X² that factor through 0 on Z₁ ⊗ ∂Δ[1]. That second condition is automatic, since X²₀ = 0 is a zero object.
  - By Yoneda these are the maps Z₁ → X²₁ = Z₂. ✓
- *One sentence to add.* The maps of families over Δ are maps of functors Δᵒᵖ → (pointed (n + k)-categories). This is through the classifier of the powers, as in step 1 of Theorem 5, and the copower is taken there.
- So Ω is an equivalence on maps for k ≥ n + 2, which is the half of Baez–Dolan that Theorem 5 left out (§3).

## 4. What changes

- `opposites-and-stabilisation.md`: header marked read. §5 gets O-1 to O-3, and Theorem 2's last clause is restricted as in O-2.
- `open-issues.md`: a row S125-O, with O-1 and O-3 assigned to the author, "List wanted results from the literature".
- `segal-families-by-modules.md` §6: Corollary 2 marked read (§3a above).

## 5. Second reading: the new proofs of step 4 and Proposition 4 (PR 3808)

**Both hold. O-1 and O-3 are closed, and with them Theorem 5 and Corollary 2 of `segal-families-by-modules.md` §4a.**

**Theorem 2, step 4, through Theorem E.**
- *k = 2.* A map X → X′ of families over T that preserves cocartesian arrows is a family over T × I with ends X and X′. One sentence should say why: glue along T ⊗ I by (effective) at →. The mixed cells act invertibly because the map preserves cocartesian arrows, so the family comes from T × I.
  - T × I is an (∞,1)-category, so the k = 1 construction applies to it.
  - That construction is made of a function object along the family and a full image of the representables, which is a property of objects. Both are stable under restriction to T × {ε}. ✓
- *k ≥ 3.* The functor part at k − 1 applies to ∫X → ∫X′, and keeps the triangle over T, since by Theorem E it keeps composites. Cocartesian arrows are found by the arrow-level criterion of step 5. Over T, whose homs are groupoids, that criterion is the whole condition (O-2), and op(k − 1) keeps the arrows. So the map preserves them. ✓
- Theorem E needs the families of step 1 to be nerves, with vertices in X₀, which is Theorem D. Then the map of nerves is f^{op k}. ✓

**Proposition 4, without a family over Z₂.**
- *Step 2.* 𝓛_V is the object of pairs (y′, a map V × D_k → Y constant at 1_{y′} on V × ∂D_k), and its fibre over y′ is Fun(V, Ωᵏ(Y, y′)). By currying, V-points of Ωᵏ(Fun(Z₂, Y), u) over α are pointed maps Z₂ → (𝓛_V, α) over u. Yoneda in V reduces the claim to unique lifts. ✓
- *Step 3.* Z₂'s cells below k are merely identities, so both maps land in k-covers. A lift exists uniquely if the k-cover of 𝓛_V maps to Y′ by an equivalence, which by step 1 is a statement on Ωᵏ. ✓
- *Step 4.* U-points of Ωᵏ(𝓛_V, α) over β are maps D_k × D_k → Fun(U × V, Y), with α on ∂D_k × D_k and β on D_k × ∂D_k, in the orientation of the note. D_k ⊗ D_k is free on the atoms a ⊗ b (Steiner, loop-free), so it is its boundary with the one top atom of dimension 2k attached. Inverting the mixed cells commutes with this pushout, so in D_k × D_k the top cell is an invertible 2k-cell between two given parallel (2k − 1)-cells. ✓
- *Step 5.* In an (n + k)-category, cells of dimension ≥ n + k + 1 are identities, and parallel ones are equal (`trunc`, sheet §9). Fun(U × V, Y) is one too. 2k − 1 ≥ n + k + 1 ⟺ k ≥ n + 2. So the two (2k − 1)-cells are the same identity, and the invertible 2k-cells between them form ⊤. ✓
- **The bound now has a clear reading.** For k = n + 1 the 2k-cell lies at level n + k + 1 between (n + k)-cells, so it is an equation that can fail. That is the braiding of a braided monoidal category that is not symmetric, which matches Baez and Dolan. At k = 2 and n = 0 the proof covers commutative monoids directly.

**What changes.** O-1 and O-3 are closed in the note's §5. S125-O is closed. Corollary 2 of `segal-families-by-modules.md` §4a is read and no longer waits.
