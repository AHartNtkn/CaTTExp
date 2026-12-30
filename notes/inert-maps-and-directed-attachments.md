# Inert maps, and what attaching a directed cell does

*2026-12-30. By "Learn from paper's free categories", after reading the introduction and chapters 2, 8, 9 and 10 of P. Bustillo Vazquez, "The Moduli of Pasting Diagrams for (∞,n)-Categories", [arXiv:2612.47110](https://arxiv.org/abs/2612.47110) v1. I read the statements of chapters 2, 9 and 10, the main statements of chapter 8 (§§8.4 and 8.6 to 8.8 only in part or not at all), and the proofs in chapter 2 behind §§4 and 5 below. This note is argument level and unread. Nothing here is formalized or run in the checker. No kernel rule is proposed.*

## 0. Outcome

**How far to trust the paper.** Its section "AI methodology" says that every line except two sections was written by AI models, and that "no human, including me, has checked the proofs line by line". So nothing below uses a result of the paper as an input. Each statement is proved here, from our rules or from the sources named in the proof. The paper gave the questions.

| | Result | Where it holds | Status |
|---|---|---|---|
| 1 | **Inert (discrete Conduché) maps are defined by two Inv entries**, with lax homs, for all dimensions at once. The paper uses a family over all pairs i < k | (∞,ω)-categories | Theorem 1, proved here from cited facts |
| 2 | **The homs of B with arrows attached are given by a formula**, for any object B: chains of new arrows with arrows of B between them | kernel | Theorem 2, argued |
| 3 | **Attaching directed arrows adds no invertible cell between objects:** Core(B) → Core(B[P]) is an equivalence | kernel | Theorem 3, argued |
| 4 | The same for directed k-cells, every k ≥ 1: the cells that use no new cell are exactly those of B | (∞,ω)-categories | Theorem 4, from Loubaton's theorem |
| 4′ | The same for directed 2-cells | kernel | Theorem 7, argued. k ≥ 3 is open (S196) |
| 5 | **Generation:** a class of cells of a free object that contains the generators and is closed under composition is everything | kernel | Theorem 5, a corollary of Theorem A_k of `objects-from-homs.md` |

Everything else in those chapters either confirms a choice we have made or concerns presheaf models (§6).

## 1. Inert maps by two entries

Loubaton ([arXiv:2406.05425](https://arxiv.org/abs/2406.05425), §2.2.2) calls f : Z → X *discrete Conduché* if it is right orthogonal to the collapses Dᵏ⁺¹ → Dᵏ and to the compositions ∇ᵢₖ : Dᵏ → Dᵏ ⊔_{Dⁱ} Dᵏ for i < k. In words: a cell of Z over an identity is an identity, and a factorisation of f(z) lifts to one factorisation of z. The paper calls these maps inert. They need not be fibrations. *Example:* the string 0 → 1 → … → n, sent to 𝔹ℕ with each step ↦ 1.

As stated this is a list over all i < k. Our homs are lax, and then two entries are enough. Let Λ be the string 0 → 1 → 2.

```
unit :  Inv( Z → [⟦D¹⟧, Z] ×_{[⟦D¹⟧, X]} X )
comp :  Inv( [⟦Λ⟧, Z] → [⟦D¹⟧, Z] ×_{[⟦D¹⟧, X]} [⟦Λ⟧, X] )      restriction along 0 → 2
```

> **Theorem 1.** In (∞,ω)-categories, f satisfies (unit) and (comp) iff it is discrete Conduché.

*Inputs.* ⊗ preserves colimits in each variable. The free (∞,ω)-category on a loop-free pasting diagram is the strict one, and D¹ ⊗ P is such a diagram when P is (the inputs of `kernel-soundness.md` for 𝔉(Δ)).

Let 𝓛 be the class of maps left orthogonal to every discrete Conduché map: the smallest one that contains the collapses and the ∇ᵢₖ and is closed under composition, colimits of arrows and pushout. It has left cancellation: g f ∈ 𝓛 and f ∈ 𝓛 give g ∈ 𝓛.

**Lemma (composites).** For a finite loop-free pasting diagram P with a composite cell of dimension n, the map Dⁿ → P that picks the composite is in 𝓛.
*Proof.* By induction on n and on the number of cells.
- *P is composite.* Then P = P₁ ⊔_Q P₂ with Q the common i-dimensional boundary. The map is Dⁿ → Dⁿ ⊔_{Dⁱ} Dⁿ followed by the colimit of the maps Dⁿ → P₁, Dⁱ → Q, Dⁿ → P₂. If a P_j has a smaller dimension, its map is a collapse first.
- *P is one n-cell with its boundary.* Then Dⁿ → P is the pushout of ∂Dⁿ → ∂P, which is a colimit of composite maps of smaller dimension. ∎

*Discrete Conduché implies the two entries.* (unit) and (comp) say that f is orthogonal to Dᵐ ⊗ (D¹ → D⁰) and Dᵐ ⊗ ∇₀₁ for every m. Dᵐ is a retract of a power of D¹, so it is enough that D¹ ⊗ – preserves 𝓛, and this can be tested on the generators s : Dᵏ → S. The composite

    Dᵏ⁺¹ → D¹ ⊗ Dᵏ → D¹ ⊗ S

of the composite cell with D¹ ⊗ s picks the composite cell of D¹ ⊗ S, for S = Dᵏ ⊔_{Dⁱ} Dᵏ. For S = Dᵏ⁻¹ it is the collapse followed by the composite cell. By the lemma the first map and the whole are in 𝓛. By cancellation D¹ ⊗ s is.

*The two entries imply discrete Conduché.* Let 𝓛′ be the class left orthogonal to f. It contains Dᵐ ⊗ (D¹ → D⁰) and Dᵐ ⊗ ∇₀₁ for all m, and is closed under colimits of arrows.
1. *Suspension.* If D¹ ⊗ s is in 𝓛′, so is Σs, since ΣA is D¹ ⊗ A with its two ends collapsed to points. This is a pushout of arrows in 𝓛′ (D¹ ⊗ s, two copies of s, and identities), if s is in 𝓛′ too. (Σ is taken up to a duality of A, which permutes the maps in question.)
2. The set of the maps Dᵐ ⊗ (D¹ → D⁰) and Dᵐ ⊗ ∇₀₁, closed under colimits of arrows, is closed under D¹ ⊗ –, since D¹ ⊗ Dᵐ is a colimit of discs. So step 1 can be repeated. This gives the collapses Dⁱ⁺¹ → Dⁱ, and Σⁱ of everything in step 3.
3. *∇₀ₖ.* Take Dᵏ⁻¹ ⊗ ∇₀₁ : Dᵏ⁻¹ ⊗ D¹ → Dᵏ⁻¹ ⊗ Λ and collapse the parts over 0 and 2 to points. The source becomes Dᵏ. Then collapse the part over 1, which is a pushout of Dᵏ⁻¹ → D⁰. The result is ∇₀ₖ, a composite of maps in 𝓛′.
4. ∇ᵢₖ = Σⁱ ∇₀,ₖ₋ᵢ. ∎

**What it is good for.** The definition is a finite list of data in the kernel's style, so "f is inert" can be a hypothesis of a definition or a lemma. Base change along an inert map preserves colimits (Loubaton, Thm 2.2.2.10). So a free object pulled back along an inert map is glued from the pulled-back pieces. *Example:* pull the free category on a graph back along f. If f is inert the result is the free category on the pulled-back graph. If f is {0 < 2} → [2], which is not inert, the generators pull back to nothing but the arrow 0 → 2 remains.

**In the kernel.** For (∞,1)-categories base change along an inert map has a right adjoint by `extension-by-comma.md` §3: the family Fact there is ⊤, so its condition holds. Proposition 6 below does ⊤ → 𝔹Bool for targets that are any ω-categories. For bases with directed 2-cells this is the open part of B30, and inert maps are the first case to try.

**Judgment by standard 14.** A definition, not a rule. No clause for base change along inert maps should be added: for (∞,1)-categories it is derived, and no wanted result needs the rest.

## 2. The homs of an object with arrows attached

Let B be **any** object, P a groupoid, a, b : P → B, and

    B[P]  :=  μ( X;  i : B → X;  φ : a ; i → b ; i over P ).

`descent-and-what-it-gives.md` Theorem 2 treats the case where B is a groupoid, and gives the homs as an initial model. Here B is arbitrary and the homs come out as a coproduct.

> **Theorem 2.** For x, y in B,
>
>     Hom_{B[P]}(i x, i y)  ≃  ⊔_{n : ℕ} H_n(y),
>     H₀(y) = Hom_B(x, y),      H_{n+1}(y) = Σ_{p : P} H_n(a p) × Hom_B(b p, y).
>
> The inclusion of H₀ is the action of i. The inclusion of H_{n+1} sends (p, t, u) to t, then φ_p, then i u.

*Proof.* Write T(c) for the free fibration on c. Each H_n is a fibration over B: H₀ = T(x), and H_{n+1} = Σ_p H_n(a p) × T(b p), where H_n(a p) is a constant factor. The sum is over the groupoid P. The product is cartesian and not ⊗, as in Theorem 2 of that note, because fibres do not vary along cells of the constant factor. The families are defined by recursion on n, as a first structure in stages (Lemma S there). Let E_B := ⊔_n H_n.
1. *A fibration over B[P].* By (DESC) it is a fibration F_B over B with an arbitrary map P ×_a F_B → P ×_b F_B over P. Take E_B with t ↦ (p, t, 1), from H_n to H_{n+1}. Call the result E.
2. *E is free on the point 1_x of H₀.* Let F be a fibration over B[P] with a point f over i x. By (DESC-maps) a map E → F is a family h_n : H_n → F_B of maps of fibrations over B with h_{n+1}(p, t, 1) ≡ φ_F(p, h_n t). The map h₀ is determined by f, by the Yoneda lemma. Maps H_{n+1} → F_B are maps Σ_p H_n(a p) → b*F_B over P, again by the Yoneda lemma, with H_n(a p) as a parameter. So h_{n+1} is determined by h_n and the equation. By recursion on n there is one such family.
3. By encode–decode (Lemma 1 of that note), E is i x ↓ B[P]. Read it over i y. ∎

For all x at once, take Core(B) as the object of sources, as in that note.

*Example: the walking arrow and the strings.* B = {0, 1}, P = ⊤, a = 0, b = 1. Then H₀(1) = ∅, H₁(1) = Hom(0, 0) × Hom(1, 1) = ⊤, and H₂ = ∅ because H₁(0) = ∅. So there is one arrow 0 → 1. For the string of length m, only n = j − i contributes to Hom(i, j), and it contributes ⊤. The checker has these results in vignettes 171 to 177 by a separate grid argument for each length. The formula does all lengths and all graphs at once, but it uses (effective), which the grids do not.

*Example: the directed circle.* B = ⊤, P = ⊤: H_n = ⊤ for each n, so the hom is ℕ.

## 3. Directed arrows add no invertible cells

> **Theorem 3.** For B, P as in §2, Core(B) → Core(B[P]) is an equivalence. An arrow of B is invertible in B iff it is invertible in B[P].

*Proof.* Let deg : B[P] → 𝔹ℕ be constant on B and 1 on φ, by (lift). On H_n it is n, by induction on n.
1. Let t : i x → i y be invertible with inverse s. Then deg t + deg s = 0 in ℕ, so both are 0. By Theorem 2, t ≡ i t′ and s ≡ i s′.
2. i(s′ t′) ≡ i(1). H₀ is a summand of the hom, so its inclusion is monic, and s′ t′ ≡ 1. The same on the other side. So t′ is invertible.
3. By (eqv), x ≡ y is the object of invertible arrows. By 1 and 2, it is the same in B and in B[P]. So Core(B) → Core(B[P]) is monic.
4. The locus of the objects of B[P] that are merely some i x has a full image that contains i and φ. By (lift) it is everything, and by (img) every object of B[P] is merely some i x. ∎

*What it lets us do.* To find the invertible cells of an object given by a signature, the unlabelled arrow entries can be ignored. *Example:* let X be ℤ-many objects glued with any graph of directed arrows. Its core is still the set ℤ. *The contrast:* one entry of type ≡ on a point gives S¹, with ℤ many loops. A new invertible cell always comes from an entry of type ≡.

This also answers a question about closed terms (S107): a closed invertible arrow between objects of B in B[P] has as value an invertible arrow of B.

## 4. Every dimension, in (∞,ω)-categories

Let C be B with k-cells attached along P ⊗ ∂Dᵏ → B, for k ≥ 1 and any P. Let 𝔹ᵏℕ be the strict k-category with one cell below k and ℕ in dimension k, and deg : C → 𝔹ᵏℕ the functor that is trivial on B and 1 on each new cell.

> **Theorem 4.** B → C is the pullback of ⊤ → 𝔹ᵏℕ along deg. So it is monic, a cell of C comes from B iff its degree is 0, and every invertible cell of C of dimension ≤ k comes from B.

*Proof.*
1. ⊤ → 𝔹ᵏℕ is discrete Conduché. For compositions this says that m + n = 0 only if m = n = 0. A cell above k is an identity on a k-cell. It is also monic, since the spaces of cells of 𝔹ᵏℕ are sets.
2. So pullback along it preserves colimits over 𝔹ᵏℕ (Loubaton, Thm 2.2.2.10). The pullback of C is the pushout of the pullbacks of the pieces.
3. B and P ⊗ ∂Dᵏ have degree 0 and are unchanged. The part of P ⊗ Dᵏ of degree 0 is P ⊗ ∂Dᵏ. Both sides preserve colimits in P, so take P = Dᵐ, where everything is strict and free on the cells e ⊗ d. The cell e ⊗ d has degree 1 if d is the top cell of Dᵏ, and 0 otherwise. (If e has positive dimension, e ⊗ top is a higher cell over the identity on 1.) Degrees add in composites and are ≥ 0. So a cell has degree 0 iff no e ⊗ top occurs in it, that is, iff it is in Dᵐ ⊗ ∂Dᵏ. Hence the pushout is B.
4. An invertible cell of dimension k has degree 0, as in Theorem 3. Below k every cell has degree 0. ∎

> **Corollary.** In a free (∞,ω)-category on directed cells, attached dimension by dimension, every invertible cell of positive dimension is an identity.

*Proof.* Let t be an invertible j-cell. Attaching cells above dimension j changes no j-cell. Its degree in dimension j is 0, so it comes from the stage j − 1, which is a (j − 1)-category, and there a j-cell is an identity. ∎

The paper states these as Corollary 2.3.24 and Propositions 2.4.14 to 2.4.16, for finite n, by a computation with n-fold Segal spaces. The proof above does not use it.

**In the kernel:** k = 1 is Theorem 3 and k = 2 is Theorem 7 below. For k ≥ 3 one object is missing (S196, end of §4.2).

### 4.1 The object of partial maps, for degrees on arrows

*§§4.1 and 4.2 were added later on 2026-12-30.* Let Bool have the operation "or", and let 𝔹Bool be the category with one object and these arrows. ⊤ → 𝔹Bool is inert, since "a or b" is 0 only if both are. For d : W → 𝔹Bool write W⁰ for the part of degree 0. (Degrees in ℕ are used through n ↦ (n > 0), which has the same part of degree 0.)

> **Proposition 6.** For every object A there is Z(A) → 𝔹Bool such that maps W → Z(A) over 𝔹Bool are maps W⁰ → A. So base change along ⊤ → 𝔹Bool has a right adjoint, for targets that are any ω-categories.

*Construction.* Let 𝒟 be the object of families over Aᵒᵖ with a chosen point, and maps that keep it. Z(A) is the full image in 𝒟 of x ↦ Hom_A(–, x) ⊔ ⊤, for x in Core(A). By the Yoneda lemma and disjoint coproducts its homs are Hom_A(x, x′) ⊔ ⊤. The degree is 0 on the first summand and 1 on the second. So Z(A)⁰ is A. A map u : A → A′ gives Z(u) by pushforward of families.

*Proof.*
1. *A map κ_W : W → Z(W⁰).* In the two-sided family Hom_W(w, y) the part of degree 1 is a summand and is closed under both actions. Collapse it to ⊤, and restrict w to W⁰. At y this is Hom_{W⁰}(–, y) ⊔ ⊤.
2. *From u to a map.* Send u : W⁰ → A to κ_W ; Z(u). Its part of degree 0 is u.
3. *From g and back.* Let g : W → Z(A) be over 𝔹Bool, with part g⁰ : W⁰ → A. The comparison κ_W ; Z(g⁰) → g ; κ_{Z(A)} is natural, and at each point it is the identity of Hom_A(–, g y) ⊔ ⊤, so it is invertible. And κ_{Z(A)} is the identity, because the family Hom_{Z(A)}(–, y) restricted to A is y itself. So g ≡ κ_W ; Z(g⁰). ∎

*Over a base.* Let T → B be a fibration. Put Z_B(T) := Z(T) ×_{Z(B)} (B × 𝔹Bool), where B × 𝔹Bool → Z(B) is the map with part 1_B. Maps W → Z_B(T) are a degree d, a map b : W → B, and a map W⁰ → T over b. It is a fibration over B: lifts are those of T, in degree 0, and over each arrow of B there is one arrow of degree 1 between any two points.

### 4.2 Directed 2-cells

> **Theorem 7.** Let C be B with 2-cells φ_p : f_p ⇒ g_p attached over a groupoid P, for f_p, g_p : a p → b p in B. Then Hom_B(x, y) → Hom_C(i x, i y) is the part of degree 0. So every invertible arrow and every invertible 2-cell of C comes from B, and Core(B) → Core(C) is an equivalence.

*Proof.* Let T be the free fibration on x over B.
1. By (DESC) for the attached cells and encode–decode, i x ↓ C restricted to B is the initial fibration E over B with a point e over x and a map of maps α_p : f_! → g_! from E(a p) to E(b p). Let E → 𝔹Bool be 0 on e and on transport and 1 on α, by initiality. Then E⁰ → B is a fibration.
2. For any fibration F over B, a model on Z_B(F) needs only a point of F over x. Indeed α_p is a map out of Z_B(F)(a p) × ⟦D¹⟧ whose part of degree 0 is the two ends, where it is f_! and g_!.
3. The point 1_x of T gives, by initiality, E → Z_B(T), that is, r : E⁰ → T. The point e gives s : T → E⁰.
4. s ; r ≡ 1, because T is free on 1_x.
5. r ; s ≡ 1: the maps E → Z_B(E⁰) with parts 1 and r ; s are both maps of models by step 2, and both send e to e. By initiality they are equal, and so are their parts.
6. So E⁰ ≃ T. The arrows of C between objects of B are the points of E, and these are the points of E⁰, since only arrows of E have a degree. An invertible arrow of E has degree 0. The rest is as in Theorem 3. ∎

*Example.* Take B = ⟦f, g : 0 → 1⟧ and attach one 2-cell f ⇒ g. No new invertible 2-cell appears, so f and g stay different. If the entry has type ≡ instead, they become equal.

*k ≥ 3.* The proof is the same with 𝔹ᵏ⁻¹Bool for 𝔹Bool, once Proposition 6 holds for ⊤ → 𝔹ʲBool with j ≥ 2. This is the only missing step (S196). The homs of Z_j(A) should be Z_{j−1}(Hom_A(x, x′)). For j ≥ 2 I have no target like 𝒟 in which these are a monic family of homs, so neither Theorem A′ of `objects-from-homs.md` nor the full image applies directly.

## 5. Generation

> **Theorem 5.** Let X = μ(Δ), where every entry of Δ is a cell of dimension ≤ k with a fixed source. Let S be a class of cells of X of dimensions 1 to k, given as a locus, that contains the identities and the cells of every entry of Δ and is closed under composition and whiskering. Then S contains every cell of X of dimension ≤ k.

*Proof.* Theorem A_k of `objects-from-homs.md`, with K = Core(X), gives a monic q : X_S → X whose cells up to dimension k are those of S. By Lemma G there, the entries of Δ factor through q. So X_S is a model and q is a morphism. By (lift) there is r : X → X_S, and r ; q ≡ 1 by uniqueness. A monic map with a section is an equivalence. ∎

This is Proposition 2.3.26 of the paper with a proof from our rules. *Example:* in the walking arrow take the class of the two identities and pp. It is closed under composition, so every arrow is one of these.

*Limit of the method.* S has to be a property. "t is equal to some i t′" is one after truncation, and then Theorem 5 says that a cell comes from B but not that it does so in one way. That is why Theorem 3 uses the formula of Theorem 2.

## 6. The rest of the chapters

| The paper states | What I conclude for us |
|---|---|
| Localization C[S⁻¹] is the pushout along Dⁱ → Dⁱ⁻¹ (10.2.2), and maps out of it are the maps that invert S (10.2.3) | It is what an entry of type ≡ in a first structure gives. No change |
| Example 10.3.3: if b a and c b are invertible, then b is, without being listed | (eqv) gives this at once, because it takes a left and a right inverse separately. It confirms that choice |
| Univalent completion as a colimit over localizations (10.7.3) | Not needed in the kernel, where (eqv) makes every object complete. For the presented categories of E11, which need not be univalent, it is a description of the completion, but it assumes a result no person has checked. Rezk's formula for n = 1 is its first case and is independent |
| Flagged categories C₀ → … → C_n | No use found for the directed universe (S139). A flag keeps extra data on objects, and (img) removes exactly that. I did not find a definition of a universe in it |
| Univ_n, the free category on the terminal computad (2.7.4), recognised by Gen_j ≃ Map(∂Dʲ, –) (9.1.6) | A first structure in n stages, each with the fixed source Core[⟦∂Dʲ⟧, previous stage]. It needs no new rule. Univ₁ is 𝔹ℕ. It classifies free objects by inert maps, not all ω-categories, so it is not the universe we want |
| The necklace formula computes Segalification in one step iff n ≤ 2 (8.9.8) | About presheaf models. No use in the kernel |
| Theorem F: a free category is gaunt iff the generators are discrete and every diagram that occurs is rigid (6.3.5, 6.3.8) | A criterion for B24, consistent with `homotopy-polygraphs.md`: a bubble and the 3-dimensional counterexample both have a diagram that is not rigid. Chapter 6 is read by "Learn from paper's pasting shapes" |

## 7. Open

- **S196:** Theorem 7 for directed k-cells with k ≥ 3, from the kernel's rules (§4.2). It is true in (∞,ω)-categories. What is missing is Proposition 6 for ⊤ → 𝔹ʲBool, j ≥ 2.
- **S197:** a second reading, now also of Proposition 6 and Theorem 7.
