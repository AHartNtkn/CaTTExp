# Opposites in every dimension, and stabilisation for n-categories

*2026-12-23, ledger S125, rows D29 and E5. "List wanted results from the literature". By hand, argument level. **Read**: `reviews/opposites-and-stabilisation-check-2026-12-23.md`. The objects C^{op k} and stabilisation are right. The variance clause holds over bases with groupoid homs only (O-2). Functors (step 4, O-1) and Proposition 4 (O-3) had gaps. **Both have new proofs since, read in the same review (§5): they hold.** So everything in the note is read. Both use Theorems C and D of `segal-families-by-modules.md` (read once): an object from a Segal family of ω-categories.*

## 0. Outcome

1. **For every external k ≥ 1 and every object C there is C^{op k}, with the cells of dimension k reversed** (Theorem 2). It is an object, and a functor C → D gives one between the opposites.
2. **Stabilisation (row E5):** for k ≥ n + 2 every k-tuply monoidal n-category has exactly one delooping (Theorem 5).
3. A small addition to `segal-families-by-modules.md`: **every object is the one built from its own nerve** (Lemma 1).

No new rule.

## 1. An object from its nerve

For an object A write N(A) for its nerve with vertices in Core(A), and L_X for the object of Theorem C.

> **Lemma 1.** A ≃ L_{N(A)}.

*Proof.* Let D^a be the simplices of N(A) with one more vertex a at the end. They are covariant in a, by composing the last arrow, for a in A and not only in Core(A). So a ↦ (D^a → ∫N(A)) is a family over A, and by Theorem 2 of `directed-classifier.md` a map from A to the object L of §3 there, landing in L_{N(A)}. On homs it is the inverse map of Lemma Y, so it is fully faithful. It hits every object. ∎

## 2. Opposites

Cᵒᵖ = C^{op 1} is `wanted-rows-second-batch.md` §4. Its homs are those of C in the other direction, unchanged.

**Fibre by fibre, k = 1.** Let T be an (∞,1)-category and E → T a family. The family E^{op/T} → T has as fibres the (E_t)ᵒᵖ. *Construction:* let B classify the homs of the fibres of E, and let H → T be the contravariant family with fibres Fun(E_t, B), by composition with transport. It is the function object along E → T. An arrow of H over θ : t → t′ from F to F′ is a map F → F′ ∘ θ_!. Take the full image in H of the objects c ↓ E_t, for c in Core(E_t). Its arrows over θ from c to c′ are the maps Hom(c, –) → Hom(c′, θ_! –), so by Yoneda the points of Hom_{E_{t′}}(c′, θ_! c). For θ = 1 this is Hom in the opposite, and θ_! c with the identity is a cocartesian arrow. So it is a covariant family with the right fibres. ∎

> **Theorem 2.** For every external k ≥ 1 there is a construction C ↦ C^{op k} with Core unchanged and, for k ≥ 2, Hom_{C^{op k}}(x, y) ≃ Hom_C(x, y)^{op (k−1)}, with the composition of C. A functor f : C → D gives f^{op k}, and f^{op k} is a fibration of the same variance, at either side of ⊗, if f is one over a base whose homs are groupoids and k ≥ 2. *[Restricted after the reading, O-2: over a general base the check of step 5 is the arrow-level condition only. The functor part is step 4, read in its new form (O-1 closed).]*

*Proof.* Induction on k, with k = 1 given. Let k ≥ 2 and X := N(C), read as a covariant family over T := Δᵒᵖ. The fibres are products of homs over the groupoid X₀.
1. *Reverse the fibres.* For k = 2 take X^{op/T}. For k ≥ 3 take the total object (∫X)^{op (k−1)}, which lies over T^{op (k−1)}. T has only invertible cells above dimension 1, so this is T: reversing cells of type ≡ changes nothing up to ≡. By the last clause for k − 1 it is a family over T, and its homs say that its fibres are (X_n)^{op (k−1)}.
2. *The Segal condition* holds, since op (k−1) keeps products over a groupoid. X₀ is unchanged.
3. C^{op k} is the object of Theorem C for this family.
4. *Functors (rewritten, O-1 of the reading).* By Theorem E of `segal-families-by-modules.md`, f is a map N(C) → N(D) of families over T, and it is enough to give a map between the families of step 1.
   - *k = 2.* A map X → X′ of families over T is a family over T × I with ends X and X′. T × I is an (∞,1)-category, so step "fibre by fibre" applies to it. It gives a family over T × I with ends X^{op/T} and X′^{op/T}, that is, a map between these. The construction is stable under restriction along T × {0} and T × {1}, since it is made from function objects and a full image.
   - *k ≥ 3.* By induction ∫X → ∫X′ has an opposite (∫X)^{op (k−1)} → (∫X′)^{op (k−1)} over T. It preserves cocartesian arrows, as these are seen on homs over T, whose homs are groupoids.
   
   Theorem E turns this map of nerves into f^{op k} : C^{op k} → D^{op k}. On homs it is the opposite of f, and by Theorem E the construction keeps composites and identities.
5. *Fibrations.* An arrow ℓ : e → e′ is cocartesian iff composition Hom(e′, e″) → Hom(e, e″) ×_{Hom(p e, p e″)} Hom(p e′, p e″) is invertible for all e″. The homs of the opposite are the opposites of these, and op (k−1) keeps pullbacks. ∎

*Laws.* (C^{op k})^{op k} ≃ C, and opposites in different dimensions commute. For k ≥ 2 this follows by induction from the homs, Theorem D and Lemma 1. For k = 1 it is the list's statement for homs, with Lemma 1.

*What it is not:* a duality for proofs. It is a construction on objects, as for k = 1. For an infinite set of dimensions at once the induction does not end, so this is not covered.

## 3. k-tuply monoidal n-categories

> **Definition.** A *k-tuply monoidal n-category*, k ≥ 1, is a pointed object Z that is an (n+k)-category, in the sense of `trunc (n+k)`, such that every cell of dimension j < k is merely the identity on the point. Its underlying n-category is the k-fold hom ΩᵏZ.

This is the definition of `filtered-colimits-finality-lax-adjoints.md` §4 with n-categories as values. A delooping of Z is a (k+1)-tuply monoidal n-category Z′ with ΩZ′ ≃ Z as pointed objects.

*Lemma 3 is not used any more: the new proof of Proposition 4 does without it.*

> **Lemma 3.** Let Z be such an object. Every map from Z to a (k−1)-category Q is constant.

*Proof.* Let q be the image of the point. By Theorem A_k of `objects-from-homs.md` there is the sub-object Q′ of Q with the object q and, for 0 < j < k, only the j-cells that are merely identities. The map factors through Q′. In Q parallel cells of dimension k − 1 that are joined are equal, and there are no other cells above. So all homs of Q′ at depth k − 1 are ⊤, and then Q′ ≃ ⊤. ∎

> **Proposition 4.** Let k ≥ n + 2, and let Z₁, Z₂ be k-tuply monoidal n-categories and Y a pointed (n+k)-category. Then restriction gives an equivalence from pointed maps Z₁ × Z₂ → Y to pairs of pointed maps Z₁ → Y and Z₂ → Y.

*Proof (rewritten, O-3 of the reading).* Fix u : Z₂ → Y. The maps on the left that restrict to u are the pointed maps Z₁ → (Fun(Z₂, Y), u). We compare with pointed maps Z₁ → Y by evaluation at the point.
1. A pointed map out of Z₁ lands in the sub-object whose cells of dimension j, 0 < j < k, are merely identities, with the point as object (Theorem A_k). Call it the *k-cover*. A map between two k-covers is an equivalence iff it is one on Ωᵏ. So it is enough that evaluation Ωᵏ(Fun(Z₂, Y), u) → Ωᵏ(Y, y) is an equivalence.
2. Let V be any object and α : V → Ωᵏ(Y, y). We show that there is exactly one map V → Ωᵏ(Fun(Z₂, Y), u) over α. By Yoneda in V this is enough. Let 𝓛_V → Y be the object of maps V × D_k → Y that are constant on V × ∂D_k, with that constant value as the map to Y. So α is a point of 𝓛_V over y. Maps V → Ωᵏ(Fun(Z₂, Y), u) over α are the pointed maps Z₂ → (𝓛_V, α) over u.
3. By 1 these land in the k-cover C of (𝓛_V, α), and u in the k-cover Y′ of Y. **C → Y′ is an equivalence.** So there is exactly one such map. By 1 the claim is that Ωᵏ(𝓛_V, α) → Ωᵏ(Y, y) is an equivalence.
4. Let U be any object and β : U → Ωᵏ(Y, y). A map U → Ωᵏ(𝓛_V, α) over β is a map D_k × D_k → Fun(U × V, Y) with given restriction to the boundary, D_k × ∂D_k ∪ ∂D_k × D_k: it is α in the first disk on one part, and β in the second disk on the other. D_k ⊗ D_k is its boundary with one cell of dimension 2k attached, and in the product this cell is invertible. So the maps are the invertible 2k-cells between two given parallel (2k − 1)-cells of Fun(U × V, Y).
5. Fun(U × V, Y) is an (n + k)-category. There parallel cells of dimension n + k + 1 or more are joined in exactly one way, with all higher cells. Since k ≥ n + 2, 2k − 1 ≥ n + k + 1. So the maps of 4 form ⊤. ∎

**The bound.** Only step 5 uses k ≥ n + 2. In words: α and β commute by a cell of dimension 2k, and for k ≥ n + 2 there is no choice in this cell and no condition on it. For k = n + 1 the cell is an equation between (n + k)-cells, which can fail: a braiding that is not symmetric. The proof covers k = 2 too.

## 4. Stabilisation

> **Theorem 5.** Let k ≥ n + 2. Every k-tuply monoidal n-category Z has a delooping, and any two deloopings are equivalent, compatibly with their equivalences to Z.

*Proof.*
1. *A category in which sums are products.* Let 𝒵 be the (∞,1)-category of the powers Zᵐ, m in ℕ, with pointed maps: classify the family Zᵐ and ⊤, and take the arrows out of ⊤. The powers are k-tuply monoidal n-categories. So 𝒵 has finite products and a zero object, and by Proposition 4 Zᵃ × Zᵇ is also the sum.
2. *A simplicial object.* Let X_m be the sum of copies of Z over the maps [m] → [1] that are not constant, where a constant map gives 0. This is functorial in Δᵒᵖ: it is the copower by the finite set Δ([m], [1]), divided by the part of the constant maps. There are m such maps, one for each cut. So X_m ≃ Zᵐ, X₀ ≃ ⊤, and the Segal map X_m → X₁ᵐ has the identity matrix: the edge from i − 1 to i is cut only by the cut at i.
3. *The delooping.* X is a Segal family of ω-categories over Δ, by evaluation. Theorem C gives Z′ with one object and Hom(j, j) ≃ X₁ = Z. It is an (n+k+1)-category since Z is an (n+k)-category, and its cells below dimension k + 1 are merely identities. The identity of j is the point of Z.
4. *Uniqueness.* Let Z″ be a delooping. Its nerve on the point has values Zᵐ, so it is a simplicial object X″ of 𝒵 with X″₀ ≃ 0, the Segal condition, and X″₁ ≃ Z. X is generated by Z at level 1 under copowers, so the identity of Z extends in exactly one way to a map X → X″. At level m it is a map from the sum of the Z over the cuts to X″_m. Followed by the Segal map it has the identity matrix, by the computation in 2. So it is an equivalence. By Lemma 1, Z″ ≃ L_{X″} ≃ L_X = Z′. The space of such data is contractible because the extension is unique. ∎

For Z″ the nerve with vertices the point has to be used in Lemma 1 and not the one with vertices in Core(Z″). The proof there is the same, as the point is merely every object.

*Compared with the literature.* This is the stabilisation hypothesis of Baez and Dolan in the form of deloopings. For operads it is Corollary 5.1.1.7 and Example 5.1.2.3 in Lurie, *Higher Algebra*, from connectivity of the E_k operad, cited from memory. The comparison of the two forms is row E14. *Not shown:* the equivalence on maps, that pointed maps Z₁′ → Z₂′ are pointed maps Z₁ → Z₂. By the same argument they agree as maps of nerves. That maps of nerves are functors is Corollary 8 of `objects-from-their-squares.md`, and the statement on maps is Corollary 2 of `segal-families-by-modules.md` §4a (unread).

## 5. Open items

| Item | Owner |
|---|---|
| O-1: functors f^{op k}. Step 4 of Theorem 2 has a new proof, through Theorem E | **closed**: holds (`reviews/opposites-and-stabilisation-check-2026-12-23.md` §5) |
| O-3: Proposition 4 has a new proof, with no family over Z₂ | **closed**: holds (`reviews/opposites-and-stabilisation-check-2026-12-23.md` §5) |
| Maps in Theorem 5 | done, Corollary 2 of `segal-families-by-modules.md` §4a, read, and it holds now that Proposition 4 holds |
