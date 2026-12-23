# Opposites in every dimension, and stabilisation for n-categories

*2026-12-23, ledger S125, rows D29 and E5. "List wanted results from the literature". By hand, argument level. **Read**: `reviews/opposites-and-stabilisation-check-2026-12-23.md`. The objects C^{op k} and stabilisation are right. Functors (step 4, O-1) and Proposition 4 step 3 (O-3) have gaps, and the variance clause holds over bases with groupoid homs only (O-2). Both use Theorems C and D of `segal-families-by-modules.md` (read once): an object from a Segal family of ω-categories.*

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

> **Theorem 2.** For every external k ≥ 1 there is a construction C ↦ C^{op k} with Core unchanged and, for k ≥ 2, Hom_{C^{op k}}(x, y) ≃ Hom_C(x, y)^{op (k−1)}, with the composition of C. A functor f : C → D gives f^{op k}, and f^{op k} is a fibration of the same variance, at either side of ⊗, if f is one over a base whose homs are groupoids and k ≥ 2. *[Restricted after the reading, O-2: over a general base the check of step 5 is the arrow-level condition only. The functor part rests on step 4, which has the gap O-1.]*

*Proof.* Induction on k, with k = 1 given. Let k ≥ 2 and X := N(C), read as a covariant family over T := Δᵒᵖ. The fibres are products of homs over the groupoid X₀.
1. *Reverse the fibres.* For k = 2 take X^{op/T}. For k ≥ 3 take the total object (∫X)^{op (k−1)}, which lies over T^{op (k−1)}. T has only invertible cells above dimension 1, so this is T: reversing cells of type ≡ changes nothing up to ≡. By the last clause for k − 1 it is a family over T, and its homs say that its fibres are (X_n)^{op (k−1)}.
2. *The Segal condition* holds, since op (k−1) keeps products over a groupoid. X₀ is unchanged.
3. C^{op k} is the object of Theorem C for this family.
4. *Functors.* Let M → I be the collage of f. Its objects are those of C and of D, and its homs from c to d are Hom_D(f c, d). Form M^{op k}. A map to I is a splitting of the objects in two parts with no arrows back, which is read off from the homs. So M^{op k} lies over I. An arrow c → f c that is the identity of f c is cocartesian, as one sees on homs. So M^{op k} → I is a family, that is a functor from its fibre at 0 to its fibre at 1. By the homs and Lemma 1 the fibres are C^{op k} and D^{op k}.
5. *Fibrations.* An arrow ℓ : e → e′ is cocartesian iff composition Hom(e′, e″) → Hom(e, e″) ×_{Hom(p e, p e″)} Hom(p e′, p e″) is invertible for all e″. The homs of the opposite are the opposites of these, and op (k−1) keeps pullbacks. ∎

*Laws.* (C^{op k})^{op k} ≃ C, and opposites in different dimensions commute. For k ≥ 2 this follows by induction from the homs, Theorem D and Lemma 1. For k = 1 it is the list's statement for homs, with Lemma 1.

*What it is not:* a duality for proofs. It is a construction on objects, as for k = 1. For an infinite set of dimensions at once the induction does not end, so this is not covered.

## 3. k-tuply monoidal n-categories

> **Definition.** A *k-tuply monoidal n-category*, k ≥ 1, is a pointed object Z that is an (n+k)-category, in the sense of `trunc (n+k)`, such that every cell of dimension j < k is merely the identity on the point. Its underlying n-category is the k-fold hom ΩᵏZ.

This is the definition of `filtered-colimits-finality-lax-adjoints.md` §4 with n-categories as values. A delooping of Z is a (k+1)-tuply monoidal n-category Z′ with ΩZ′ ≃ Z as pointed objects.

> **Lemma 3.** Let Z be such an object. Every map from Z to a (k−1)-category Q is constant.

*Proof.* Let q be the image of the point. By Theorem A_k of `objects-from-homs.md` there is the sub-object Q′ of Q with the object q and, for 0 < j < k, only the j-cells that are merely identities. The map factors through Q′. In Q parallel cells of dimension k − 1 that are joined are equal, and there are no other cells above. So all homs of Q′ at depth k − 1 are ⊤, and then Q′ ≃ ⊤. ∎

> **Proposition 4.** Let k ≥ n + 2, and let Z₁, Z₂ be k-tuply monoidal n-categories and Y a pointed (n+k)-category. Then restriction gives an equivalence from pointed maps Z₁ × Z₂ → Y to pairs of pointed maps Z₁ → Y and Z₂ → Y.

*Proof for k ≥ 3.* Fix u : Z₂ → Y. The maps on the left that restrict to u are the pointed maps Z₁ → (Fun(Z₂, Y), u). We compare with pointed maps Z₁ → Y by evaluation at the point.
1. A pointed map out of Z₁ lands in the sub-object whose cells below dimension k are merely identities (Theorem A_k). So it is enough that evaluation is an equivalence Ωᵏ(Fun(Z₂, Y), u) → Ωᵏ(Y, y).
2. The left side is the object of sections over Z₂ of W_u → Z₂, whose fibre at z is Ωᵏ(Y, u z). Indeed Fun is the function object for ×, so a cell of it is a map D_k × Z₂ → Y.
3. W_u → Z₂ is a family. As k ≥ 3, all arrows and all 2-cells of Z₂ are invertible, so the universal arrow of Z₂ is invertible, and one transports along it.
4. Its fibres are all merely equivalent to W₀ := Ωᵏ(Y, y), an n-category. So it is classified by a map from Z₂ to an object whose only hom is Fun(W₀, W₀). That is an (n+1)-category, and n + 1 ≤ k − 1. By Lemma 3 the map is constant, so W_u ≃ W₀ × Z₂.
5. Sections are maps Z₂ → W₀, and by Lemma 3 again these are W₀. ∎

*For k = 2,* so n = 0, Z is a commutative monoid in sets by Eckmann–Hilton, and Y restricted to Z₁, Z₂ too. The statement is that the product of commutative monoids is their sum.

**The bound.** Only step 4 uses k ≥ n + 2. It says that the family of the ΩᵏY has no room to vary.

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
| A reading, above all step 4 of Theorem 2 and steps 2 to 4 of Proposition 4 | asked for, through the coordinator |
| O-1: step 4 of Theorem 2 needs a map M^{op k} → I, that is, L functorial on maps of Segal families, or Theorem C relative to a base T (repair (a) of the reading) | this note's author |
| O-3: Proposition 4 step 3, that W_u → Z₂ is a family. The reason given is wrong. A route is in the reading, §2 | this note's author |
| Maps in Theorem 5 | done, Corollary 2 of `segal-families-by-modules.md` §4a, read (holds given Proposition 4, so it waits on O-3) |
