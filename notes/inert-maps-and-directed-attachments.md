# Inert maps, and what attaching a directed cell does

*2026-12-30. By "Learn from paper's free categories", after reading the introduction and chapters 2, 8, 9 and 10 of P. Bustillo Vazquez, "The Moduli of Pasting Diagrams for (∞,n)-Categories", [arXiv:2612.47110](https://arxiv.org/abs/2612.47110) v1. I read the statements of chapters 2, 9 and 10, the main statements of chapter 8 (§§8.4 and 8.6 to 8.8 only in part or not at all), and the proofs in chapter 2 behind §§4 and 5 below. This note is argument level. **Read** (`reviews/inert-maps-and-directed-attachments-check-2026-12-30.md`): Theorems 1 to 5 and 7, Lemma 8 and Propositions 6 and 9 hold. Its repairs are written in; the new proofs of Lemma S′, Lemma 11 and Theorem 10 are read too and hold. So does Lemma 12, which completes Proposition 9. Nothing here is formalized or run in the checker. No kernel rule is proposed.*

## 0. Outcome

**How far to trust the paper.** Its section "AI methodology" says that every line except two sections was written by AI models, and that "no human, including me, has checked the proofs line by line". So nothing below uses a result of the paper as an input. Each statement is proved here, from our rules or from the sources named in the proof. The paper gave the questions.

| | Result | Where it holds | Status |
|---|---|---|---|
| 1 | **Inert (discrete Conduché) maps are defined by two Inv entries**, with lax homs, for all dimensions at once. The paper uses a family over all pairs i < k | (∞,ω)-categories | Theorem 1, proved here from cited facts |
| 2 | **The homs of B with arrows attached are given by a formula**, for any object B: chains of new arrows with arrows of B between them | kernel | Theorem 2, argued |
| 3 | **Attaching directed arrows adds no invertible cell between objects:** Core(B) → Core(B[P]) is an equivalence | kernel | Theorem 3, argued |
| 4 | The same for directed k-cells, every k ≥ 1: the cells that use no new cell are exactly those of B | (∞,ω)-categories | Theorem 4, from Loubaton's theorem |
| 4′ | The same for directed 2-cells | kernel | Theorem 7, read |
| 4″ | The same for directed k-cells, each numeral k | kernel | Theorem 10, read |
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

*Inputs.* ⊗ preserves colimits in each variable. Discs are retracts of cubes (Campion, arXiv:2209.09376, (4.4)); this is used only to pass between discs and cubes. Loubaton's formula (arXiv:2406.05425, Prop. 2.3.1.10): with [1] = D¹,

    ΣC ⊗ [1]  =  colim( [1] ∨ ΣC  ←  ΣC  →  Σ(C ⊗ [1])  ←  ΣC  →  ΣC ∨ [1] ),      (*)

where the two maps ΣC → Σ(C ⊗ [1]) are the ends, and the two others compose with the edge.

Let 𝓛 be the class of maps left orthogonal to every discrete Conduché map: the smallest one that contains the collapses and the ∇ᵢₖ and is closed under composition, colimits of arrows and pushout. It has left cancellation: g f ∈ 𝓛 and f ∈ 𝓛 give g ∈ 𝓛.

𝓛 is closed under Σ, since Σ permutes the generators and preserves pushouts and connected colimits.

> **Lemma S′.** Dᵐ ⊗ (D¹ → D⁰) and Dᵐ ⊗ ∇₀₁ are in 𝓛 for every m.

*Proof.* By induction on m. For m = 0 they are generators. Let m ≥ 1, so Dᵐ = ΣC with C = Dᵐ⁻¹.
1. *The collapse.* By (*), ΣC ⊗ [1] → ΣC is the colimit of the maps [1] ∨ ΣC → ΣC and ΣC ∨ [1] → ΣC, which are pushouts of D¹ → D⁰, and of Σ(C ⊗ [1] → C), which is in 𝓛 by induction.
2. *Whiskering.* For A = C or C ⊗ [1], the map ΣA → ΣA ∨ [1] onto the composite with the new edge is in 𝓛, and so is ΣA → [1] ∨ ΣA. For a disc A it is ∇₀ₖ followed by collapses of the second copy. In general A is a colimit of discs over a contractible index, and this colimit is taken over the fixed edge. For an end i : C → A, the map ΣA ⊔_{ΣC} (ΣC ∨ [1]) → ΣA ∨ [1] is in 𝓛 by cancellation, and the same on the other side.
3. *The composition.* Write Λ as two edges 0 → 1 → 2, and A₁, A₂ for the two copies of C ⊗ [1] in C ⊗ Λ. By (*), ΣC ⊗ Λ is glued from two copies of ΣC ⊗ [1] along ΣC. Factor ΣC ⊗ ∇₀₁ in four steps.
   - *a.* In (*) for the source, compose the edges with ∇₀₁, and Σ(C ⊗ [1]) with Σ(C ⊗ ∇₀₁). This is a colimit of arrows of 𝓛, by induction. The result is Z₀ = ([1] ∨ [1] ∨ ΣC) ⊔ Σ(C ⊗ Λ) ⊔ (ΣC ∨ [1] ∨ [1]), glued along two copies of ΣC. In it the middle copy M of ΣC, between ΣA₁ and ΣA₂, is not yet composite.
   - *b.* One of the two halves, say ΣA₁, has the outer end that is already whiskered by the last edge e. Whisker it by e relative to that end (step 2). Now M = g · e.
   - *c.* Whisker the other half ΣA₂ by the first edge f, relative to its outer end. Now also M = f · h.
   - *d.* Push out along (ΣC ∨ [1]) ⊔_{ΣC} ([1] ∨ ΣC) → [1] ∨ ΣC ∨ [1], which gives w with g = f · w and h = w · e. This map is in 𝓛: ΣC ∨ [1] → [1] ∨ ΣC ∨ [1] is, the pushout ΣC ∨ [1] → (…) is, so cancellation applies.

   After d. there are the two halves with their three ends f f′ · ΣC, f · w · e and ΣC · e′ e, whiskered by one common edge each. This is the gluing of two copies of (*) along w, that is, ΣC ⊗ Λ. The composite of a. to d. is ΣC ⊗ ∇₀₁, as it is so on each piece of (*). ∎

*Discrete Conduché implies the two entries.* (unit) and (comp) say that f is orthogonal to Dᵐ ⊗ (D¹ → D⁰) and Dᵐ ⊗ ∇₀₁ for every m. This is Lemma S′. *(The first version used a lemma on composites of loop-free pasting diagrams. Its splitting of a diagram was neither proved nor cited, I-1 of the review. The proof above uses no pasting diagrams.)*

*The two entries imply discrete Conduché.* Let 𝓛′ be the class left orthogonal to f. It contains Dᵐ ⊗ (D¹ → D⁰) and Dᵐ ⊗ ∇₀₁ for all m, and is closed under colimits of arrows.
1. *Suspension.* If D¹ ⊗ s is in 𝓛′, so is Σs, since ΣA is D¹ ⊗ A with its two ends collapsed to points. This is a pushout of arrows in 𝓛′ (D¹ ⊗ s, two copies of s, and identities), if s is in 𝓛′ too. (Σ is taken up to a duality of A, which permutes the maps in question.)
2. The set of the maps Dᵐ ⊗ (D¹ → D⁰) and Dᵐ ⊗ ∇₀₁, closed under colimits of arrows, is closed under D¹ ⊗ –, since D¹ ⊗ Dᵐ is a colimit of discs. So step 1 can be repeated. This gives the collapses Dⁱ⁺¹ → Dⁱ, and Σⁱ of everything in step 3.
3. *∇₀ₖ.* Take Dᵏ⁻¹ ⊗ ∇₀₁ : Dᵏ⁻¹ ⊗ D¹ → Dᵏ⁻¹ ⊗ Λ and collapse the parts over 0 and 2 to points. The source becomes Dᵏ. Then collapse the part over 1, which is a pushout of Dᵏ⁻¹ → D⁰. The result is ∇₀ₖ, a composite of maps in 𝓛′.
4. ∇ᵢₖ = Σⁱ ∇₀,ₖ₋ᵢ. ∎

**What it is good for.** The definition is a finite list of data in the kernel's style, so "f is inert" can be a hypothesis of a definition or a lemma. Base change along an inert map preserves colimits (Loubaton, Thm 2.2.2.10). So a free object pulled back along an inert map is glued from the pulled-back pieces. *Example:* pull the free category on a graph back along f. If f is inert the result is the free category on the pulled-back graph. If f is {0 < 2} → [2], which is not inert, the generators pull back to nothing but the arrow 0 → 2 remains.

**In the kernel.** For (∞,1)-categories base change along an inert map has a right adjoint by `extension-by-comma.md` §3: the family Fact there is ⊤, so its condition holds. Proposition 9 below does ⊤ → 𝔹ʲBool for targets that are any ω-categories. For bases with directed 2-cells this is the open part of B30, and inert maps are the first case to try.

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

*What it lets us do.* To find the invertible cells of an object given by a signature, the arrow entries that no other entry mentions can be ignored. An arrow entry that an entry of type ≡ mentions cannot: one point x with f, g, h : x → x, f ; g ≡ 1 and h ; f ≡ 1 gives S¹ (I-4 of the review). *Example:* let X be ℤ-many objects glued with any graph of directed arrows. Its core is still the set ℤ. *The contrast:* one entry of type ≡ on a point gives S¹, with ℤ many loops. A new invertible cell always comes from an entry of type ≡.

This also answers a question about closed terms (S107): a closed invertible arrow between objects of B in B[P] has as value an invertible arrow of B.

## 4. Every dimension, in (∞,ω)-categories

Let C be B with k-cells attached along P ⊗ ∂Dᵏ → B, for k ≥ 1 and any P. Let 𝔹ᵏℕ be the strict k-category with one cell below k and ℕ in dimension k, and deg : C → 𝔹ᵏℕ the functor that is trivial on B and 1 on each new cell.

> **Theorem 4.** B → C is the pullback of ⊤ → 𝔹ᵏℕ along deg. So it is monic, a cell of C comes from B iff its degree is 0, and every invertible cell of C of dimension ≤ k comes from B.

*Proof.*
1. ⊤ → 𝔹ᵏℕ is discrete Conduché. For compositions this says that m + n = 0 only if m = n = 0. A cell above k is an identity on a k-cell. It is also monic, since the spaces of cells of 𝔹ᵏℕ are sets.
2. So pullback along it preserves colimits over 𝔹ᵏℕ (Loubaton, Thm 2.2.2.10). The pullback of C is the pushout of the pullbacks of the pieces.
3. B and P ⊗ ∂Dᵏ have degree 0 and are unchanged. The part of P ⊗ Dᵏ of degree 0 is P ⊗ ∂Dᵏ. Both sides preserve colimits in P, so take P = Dᵐ, where everything is strict and free on the cells e ⊗ d. The cell e ⊗ d has degree 1 if d is the top cell of Dᵏ, and 0 otherwise. (If e has positive dimension, e ⊗ top is a higher cell over the identity on 1.) Degrees are ≥ 0. They add in composites along dimensions below k, and along dimension k or more the two cells have the same degree. So a cell has degree 0 iff no e ⊗ top occurs in it, that is, iff it is in Dᵐ ⊗ ∂Dᵏ. Hence the pushout is B.
4. An invertible cell of dimension k has degree 0, as in Theorem 3. Below k every cell has degree 0. ∎

> **Corollary.** In a free (∞,ω)-category on directed cells, attached dimension by dimension, every invertible cell of positive dimension is an identity.

*Proof.* Let t be an invertible j-cell. Attaching cells above dimension j changes no j-cell, by Theorem 4 at the higher dimension, since every cell below it has degree 0. Its degree in dimension j is 0, so it comes from the stage j − 1, which is a (j − 1)-category, and there a j-cell is an identity. ∎

The paper states these as Corollary 2.3.24 and Propositions 2.4.14 to 2.4.16, for finite n, by a computation with n-fold Segal spaces. The proof above does not use it.

**In the kernel:** k = 1 is Theorem 3, k = 2 is Theorem 7, and every numeral k is Theorem 10 in §4.3.

### 4.1 The object of partial maps, for degrees on arrows

*§§4.1 and 4.2 were added later on 2026-12-30.* Let Bool have the operation "or", and let 𝔹Bool be the category with one object and these arrows. ⊤ → 𝔹Bool is inert, since "a or b" is 0 only if both are. For d : W → 𝔹Bool write W⁰ for the part of degree 0. (Degrees in ℕ are used through n ↦ (n > 0), which has the same part of degree 0.)

> **Proposition 6.** For every object A there is Z(A) → 𝔹Bool such that maps W → Z(A) over 𝔹Bool are maps W⁰ → A. So base change along ⊤ → 𝔹Bool has a right adjoint, for targets that are any ω-categories.

*Construction.* 𝒟 is a small object, and no universe is used. Take the category of fibres of the family x ↦ ∫(Hom_A(–, x) ⊔ ⊤) over Core(A), together with A itself (`directed-classifier.md` Theorem 1), and its slice over A, as in Theorem C of `segal-families-by-modules.md`. Choose the arrows that preserve cartesian lifts and the summand ⊤ (`objects-from-homs.md` Theorem A). The second is a property, because the maps from ⊤ to the summand ⊤ are one point. So 𝒟 has the families Hom_A(–, x) ⊔ ⊤ over Aᵒᵖ with a chosen point, and the maps that keep it. By the Yoneda lemma and disjoint coproducts its homs are Hom_A(x, x′) ⊔ ⊤. Z(A) is 𝒟, with degree 0 on the first summand and 1 on the second. So Z(A)⁰ is A. A map u : A → A′ gives Z(u) by the pushforward of *pointed* families: u_! followed by the pushout along u_!⊤ → ⊤. It sends Hom_A(–, x) ⊔ ⊤ to Hom_{A′}(–, u x) ⊔ ⊤. (u_!⊤ itself is not ⊤ in general.)

*Proof.*
1. *A map κ_W : W → Z(W⁰).* In the two-sided family Hom_W(w, y) the part of degree 1 is a summand and is closed under both actions. Collapse it to ⊤, and restrict w to W⁰. At y this is Hom_{W⁰}(–, y) ⊔ ⊤. This family gives κ_W by Theorem 2 of `directed-classifier.md`, which holds over any base W, because every object of W is in W⁰.
2. *From u to a map.* Send u : W⁰ → A to κ_W ; Z(u). Its part of degree 0 is u.
3. *From g and back.* Let g : W → Z(A) be over 𝔹Bool, with part g⁰ : W⁰ → A. The comparison κ_W ; Z(g⁰) → g ; κ_{Z(A)} is a map of families over W, and at each point it is the identity of Hom_A(–, g y) ⊔ ⊤, so it is invertible. And κ_{Z(A)} is the identity, because the family Hom_{Z(A)}(–, y) restricted to A is y itself. So g ≡ κ_W ; Z(g⁰). ∎

*Over a base.* Let T → B be a fibration. Put Z_B(T) := Z(T) ×_{Z(B)} (B × 𝔹Bool), where B × 𝔹Bool → Z(B) is the map with part 1_B. Maps W → Z_B(T) are a degree d, a map b : W → B, and a map W⁰ → T over b. It is a fibration over B: lifts are those of T, in degree 0, and over each arrow of B there is one arrow of degree 1 between any two points.

### 4.2 Directed 2-cells

> **Theorem 7.** Let C be B with 2-cells φ_p : f_p ⇒ g_p attached over a groupoid P, for f_p, g_p : a p → b p in B. Then Hom_B(x, y) → Hom_C(i x, i y) is the part of degree 0. So every invertible arrow and every invertible 2-cell of C comes from B, and Core(B) → Core(C) is an equivalence.

*Proof.* Let T be the free fibration on x over B.
0. *(DESC) for a k-cell.* Dᵏ is the lax pushout of ⊤ ← Dᵏ⁻¹ → ⊤. So by (DESC) at → a fibration over Dᵏ is two objects X₀, X₁ and a map X₀ × Dᵏ⁻¹ → X₁. Here k = 2.
1. By this and encode–decode, i x ↓ C restricted to B is the initial fibration E over B with a point e over x and a map of maps α_p : f_! → g_! from E(a p) to E(b p). Let E → 𝔹Bool be 0 on e and on transport and 1 on α, by initiality. Then E⁰ → B is a fibration.
2. For any fibration F over B, a model on Z_B(F) needs only a point of F over x. Indeed α_p is a map out of Z_B(F)(a p) × ⟦D¹⟧ whose part of degree 0 is the two ends, where it is f_! and g_!.
3. The point 1_x of T gives, by initiality, E → Z_B(T), that is, r : E⁰ → T. The point e gives s : T → E⁰.
4. s ; r ≡ 1, because T is free on 1_x.
5. r ; s ≡ 1: the maps E → Z_B(E⁰) with parts 1 and r ; s are both maps of models by step 2, and both send e to e. By initiality they are equal, and so are their parts.
6. So E⁰ ≃ T. The arrows of C between objects of B are the points of E, and these are the points of E⁰, since only arrows of E have a degree. An invertible arrow of E has degree 0. The rest is as in Theorem 3. ∎

*Example.* Take B = ⟦f, g : 0 → 1⟧ and attach one 2-cell f ⇒ g. No new invertible 2-cell appears, so f and g stay different. If the entry has type ≡ instead, they become equal.

### 4.3 Partial maps in every dimension, and directed k-cells

*Added on 2026-12-30, after the two sections above.*

Call p : U → B **exponentiable** if base change along p has a right adjoint, for every ω-category as target.

> **Lemma 8.** (a) Fibrations of either variance are exponentiable. (b) A composite of exponentiable maps is exponentiable. (c) A pullback of an exponentiable map is exponentiable.

*Proof.* (a) is a last structure with source N ×_P X. (b) Compose the adjoints. The first adjoint gives an object over the middle object T, so the second is needed for targets that are objects over T. This follows from fixed targets by a pullback, as for Z_B(T) in §4.1. (c) Let p′ be the pullback of p along B′ → B. For W → B′, W ×_{B′} U′ is W ×_B U. So the object for p′ is the pullback along B′ → B of the object for p. ∎

Write D⁺ = {0 → 1} and D⁻ = {1 → 0}. Both are monoidal for "or", with unit 0. Let M_j := 𝔹ʲBool, and I_j^± := 𝔹ʲ(D^±): one cell below j, the two j-cells 0 and 1, and one (j + 1)-cell between them in the direction of the sign. So I₀^± = D^±.

> **Proposition 9.** ⊤ → M_j (j ≥ 1) and ⊤ → I_j^± (j ≥ 0), at the unit, are exponentiable, for each numeral j.

*Proof.* By induction on j.
1. *j = 0.* {0} → D⁺ and {0} → D⁻ are a sieve and a cosieve, so each is a fibration of one variance. Use (a).
2. *The step.* Let B be M_j or I_j^±, j ≥ 1. Factor ⊤ → B as ⊤ → T → B, by the identity arrow, with T one of ⊤ ↓ B and B ↓ ⊤. T → B is a fibration. By (a), (b) and (c) it is enough to show that ⊤ → T is a pullback of ⊤ → I_{j−1}^± for one of the signs.
3. *The degree.* Lemma 12 below gives, for one of the two choices of T, a map δ : T → I_{j−1}⁺ or δ : T → I_{j−1}⁻ whose part of degree 0 is ⊤. This is the pullback wanted. ∎

*In words.* The (j − 1)-cells of T are m in {0, 1}, and δ is m. A j-cell m → m′ is a γ in {0, 1} with a (j + 1)-cell of B between m and m′, one of them composed with γ. In one of ⊤ ↓ B and B ↓ ⊤ the cell γ stands beside m, and in the other beside m′. For I_j^± the (j + 1)-cell is a relation ≤, and for exactly one choice γ stands on the smaller side: "m or γ ≤ m′" or "m′ or γ ≤ m". So δ is monotone or antitone, and m = m′ = 0 forces γ = 0. For M_j the relation is an equality and either choice works.

*Proposition 6 is the case M₁,* with a second construction of Z(A): the target is first A with an initial or terminal object added (j = 0).

> **Lemma 11.** The kernel can form M_j and I_j^±, for each numeral j.

*Proof.* Let Mat be the 1-category with objects n in ℕ and arrows the n × n′ matrices over Bool, composed with "or" and "and". It has decidable set homs. By induction on j there is a family 𝒜_j over Matᵒᵖ, contravariant, with fibres A_j(n) = A_j(1)ⁿ by the projections.
- *j = 0.* A₀(1) is D⁺, D⁻ or the set Bool. A matrix acts by joins of coordinates, which is monotone. These are finitely described maps of posets.
- *The step.* The bar construction of the monoid object 1 of Mat is a functor Mat × Δᵒᵖ → Mat, (n, [m]) ↦ n·m. All its equations are between matrices. Pull 𝒜_j back along it. For fixed n this is a Segal family over Δ with X₀ = ⊤, and the transports in n and in m commute. So Theorem F of `segal-families-by-modules.md`, with T = Matᵒᵖ, gives a family 𝒜_{j+1} over Matᵒᵖ. Its fibre A_{j+1}(n) has one point and hom A_j(n), with the composition "or". The projections make A_{j+1}(n) → A_{j+1}(1)ⁿ an equivalence, on the point and on homs.

A_j(1) is M_j for the set Bool and I_j^± for D^±. ("Or" is commutative; this is why matrices act and the induction can go on.) ∎

*The side of the nerve.* The nerve of an object A can be formed with maps W ⊗ [m] → A or with maps [m] ⊗ W → A, with the vertices in X₀. Take the second one here, N(A)_m. The two differ by a duality, which exchanges I_j⁺ and I_j⁻ in some dimensions, and all statements here are about both signs together. Theorems C to F hold for it by the exchange of the two sides of ⊗: the mirror sends each rule of the sheet to a rule or a derived one, because (effective) is stated for both sides (`spec/kernel-summary.md` §7, Side; `kernel-soundness.md` S.6). The mirrored theorems are about families at ▷. Over Δ and Matᵒᵖ × Δ these are the same as families at ◁, because the bases have no directed 2-cells.

> **Lemma 12.** Write 𝟎 for the points 0 of the fibres A_j(n), which matrices preserve. For each sign, and for Bool, there are a choice of side, T_j(n) := 𝟎 ↓ A_j(n) for all j or T_j(n) := A_j(n) ↓ 𝟎 for all j, and a sign ε for the target, with maps
>
>     δ_j(n) : T_j(n) → A_{j−1}^ε(n)        for every numeral j ≥ 1
>
> of families over Matᵒᵖ. The part of T_j(n) of degree 0 is ⊤.

*Proof.* By induction on j. The comma is taken in families over Matᵒᵖ. It preserves products, so T_j(n) = T_j(1)ⁿ.
1. *j = 1.* A₁(n) has one point, and hom the poset or set A₀(n). So T₁(n) has the points m in {0, 1}ⁿ, and an arrow m → m′ is a γ in {0, 1}ⁿ with a relation in A₀(n) between m and m′, one of them joined with γ. Choose the side for which γ stands on the smaller side. Then m ≤ m′ for every arrow, or m′ ≤ m for every arrow. So m ↦ m is a functor to the poset A₀^ε(n), for the sign ε that says which. A functor to a poset is given by a map on points with a property, and naturality in Mat is a property too. It holds because a matrix acts on T₁(n) through its action on m and γ. If m = m′ = 0 then γ = 0, and the relation holds in one way. So the part of degree 0 is ⊤.
2. *The nerve of T_{j+1}, for j ≥ 1.* Say T = 𝟎 ↓ –; the other side is the same. T_{j+1}(n) has one point, since its points are the arrows of A_{j+1}(n), that is, the points of A_j(n), and A_j(n) has one point for j ≥ 1. Take it as the vertex. Then

       maps W → N(T_{j+1}(n))_m  =  maps [m] ⊗ W → 𝟎 ↓ A_{j+1}(n)
                                 =  maps [m] ⊗ W ⊗ D¹ → A_{j+1}(n), constant at the end 0 of D¹ and over the vertices of [m]
                                 =  maps W ⊗ D¹ → N(A_{j+1}(n))_m that are 𝟎 at the end 0
                                 =  maps W → 𝟎 ↓ N(A_{j+1}(n))_m.

   The middle lines are the same maps, bracketed in two ways. So this is natural in [m] and in n. By Theorem D, N(A_{j+1}(n))_m is A_j(n·m). So N(T_{j+1}(n))_m ≃ T_j(n·m), as families over Matᵒᵖ × Δ, pulled back along the bar construction. *In words:* the hom of T_{j+1} is T_j, and its composition is "or" on T_j, naturally in Mat.
3. *The map.* δ_j is a map of families over Matᵒᵖ. Pull it back along the bar construction. It becomes a map N(T_{j+1}(n))_m → A_{j−1}^ε(n·m) = N(A_j^ε(n))_m over Matᵒᵖ × Δ that preserves both kinds of transport. By the last sentence of Theorem F it is the nerve of one map of families δ_{j+1} : T_{j+1} → 𝒜_j^ε over Matᵒᵖ.
4. *Degree 0.* The part of T_{j+1}(n) of degree 0 has one point, and its hom is the part of T_j(n) of degree 0, which is ⊤. So it is ⊤. ∎

At n = 1 this is what Proposition 9 uses. The side is chosen once, at j = 1, and there is no parity of j to follow.

> **Theorem 10.** For every numeral k ≥ 1, let C be B with directed k-cells attached along P × ∂Dᵏ → B, for a groupoid P. Then B → C is the part of degree 0. So it is monic, every invertible cell of C of dimension ≤ k comes from B, and Core(B) → Core(C) is an equivalence.

*Proof.* By Proposition 9 at j = k, base change along ⊤ → M_k has a right adjoint R ↦ Z_k(R), with Z_k(R) → M_k. So the proof of Theorem 4 can be done in the kernel.
1. *Discs.* Let Dᵏ → M_k send the top cell to 1. Then (Dᵏ)⁰ = ∂Dᵏ. For k = 1, the hom from 0 to 1 is ⊤ in degree 1, so the part of degree 0 is two points. For k > 1, Dᵏ is ΣDᵏ⁻¹ with hom Dᵏ⁻¹ → M_{k−1}. So (Dᵏ)⁰ has two points and hom (Dᵏ⁻¹)⁰ = ∂Dᵏ⁻¹, by induction, and Σ∂Dᵏ⁻¹ = ∂Dᵏ (`descent-and-what-it-gives.md` §4.4). Hence (P × Dᵏ)⁰ = P × ∂Dᵏ.
2. *The degree.* deg : C → M_k is constant on B and the map P × Dᵏ → Dᵏ → M_k on the new cells, by (lift).
3. *Maps out of C⁰.* For any R,

       maps C⁰ → R   ≃   maps C → Z_k(R) over M_k
                     ≃   maps B → Z_k(R) and P × Dᵏ → Z_k(R) over M_k that agree on P × ∂Dᵏ
                     ≃   maps B → R and P × ∂Dᵏ → R that agree on P × ∂Dᵏ
                     ≃   maps B → R.

   The third step uses 1. The composite is restriction along B → C⁰. It is an equivalence for every R, so B → C⁰ is an equivalence.
4. *Monic.* ⊤ → M_k is monic, since 0 is the only invertible degree. So C⁰ → C is monic.
5. *Invertible cells.* Below k every cell has degree 0. If a k-cell t has an inverse s, then "deg t or deg s" is 0, so both have degree 0. So t and its inverse are cells of B. The points of C are merely points of B by (img), as in Theorem 3. ∎

*Why this replaces the first proof.* That proof repeated Theorem 7 and needed Z_B(T) → B to be a fibration, which was not shown for k ≥ 3 (J-1 of the review). Here no fibration is needed. The proof also covers k = 1 and k = 2, so it is a second proof of Theorems 3 and 7. Theorem 2 still says more: it computes the homs.

*Read* (§7 of the review): Lemma S′, Lemma 11 and this theorem hold, given Proposition 9. Lemma 12 is read too (§8).

### 4.4 The general question (B30)

Let p : U → B be any functor of ω-categories.
- *Literature searched, 2026-12-30.* For (∞,1)-categories the answer is Conduché's condition (Ayala and Francis, [arXiv:1702.02681](https://arxiv.org/abs/1702.02681); synthetically [arXiv:2407.18072](https://arxiv.org/abs/2407.18072)). For (∞,ω)-categories discrete Conduché functors and classified left cartesian fibrations are known to be enough (Loubaton, Thms 2.2.2.10 and 3.2.3.15). For algebraic patterns there is a criterion for algebrads ([arXiv:2603.29815](https://arxiv.org/abs/2603.29815), Theorems A and B, read in part and through a summary); I did not find that it covers (∞,n)-categories. The criterion for a general functor over any base is the next point; my first search missed it, and the reviewer found it.
- *A criterion on globular sums is known.* p is exponentiable iff for every θ in Θ and every θ → B, pullback along p preserves the decomposition of θ into discs (Gepner and Heine, [arXiv:2608.02592](https://arxiv.org/abs/2608.02592), Proposition 4.7.6). The completeness conditions cause no trouble, by Loubaton's Proposition 2.2.2.9. *Open:* whether sums of two discs are enough, and a form by contractible spaces of factorisations.
- *In the kernel.* Lemma 8 gives every map built from fibrations by composition and pullback. That covers ⊤ → 𝔹ʲℕ. For a general inert map I have no such factorisation. The first step of Proposition 9, U → U ↓ B, does not work for all: for the identity of D¹ it is {0 < 2} → [2], which is not exponentiable.
- The question is written up in `conjectures/outbox/exponentiable-functors-higher-cells.md`.

## 5. Generation

> **Theorem 5.** Let X = μ(Δ), where every entry of Δ is a cell of dimension ≤ k with a fixed source. Let S be a class of cells of X of dimensions 1 to k, given as a locus, that contains the identities and the cells of every entry of Δ is closed under composition and whiskering, and contains the boundaries of its cells. (If the source of an entry is not a groupoid, its cells include those over the higher cells of the source.) Then S contains every cell of X of dimension ≤ k.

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

## 7. What the checker has

*Added 2026-12-30.* `kcheck` accepts [vignette 245](../checker/vignettes/245-an-attached-arrow-is-not-invertible.ktt), with no new rule and no hypotheses. The second check by the Rocq table gives the same verdict on every item.

> **Checked (`notinv`).** Let r : a ; i → b ; i be the arrow attached to B along a, b : P → B, for any B and P. Let p : V → P and let c : p ; a ; i ≡ p ; b ; i be a cell whose arrow is r at p. Then there is a map V → ∅.

So the attached arrow is invertible at no point of P. This is Theorem 3 at the generator. *Example:* the arrow of 𝔹ℕ, the walking arrow, and each arrow of a graph are not invertible.

*The proof there* does not use the formula of Theorem 2. The degree map sends B to one point and r to a loop. Over that loop there is a family with the fibre {0, 1} in which the loop acts as the constant map with value 1. An invertible cell acts as the identity, so 0 ≡ 1 over V.

**Not checked, and why.**

| Statement | What is missing |
|---|---|
| Theorem 3 in full: every invertible arrow between objects of B comes from B | A map *out of* a family that is glued over the attached arrow, over the base. This is checked now (see below), but not yet used for Theorem 3. Theorem 2 reads an arrow of C from its chain in this way, and so does Proposition 9 |
| Theorem 7 (k = 2), also at the generator | The same, by the route above. The degree map now goes to an object with one point and a 2-cell on its identity. The family over it needs a map out of I × Z, for I the walking arrow, that is given by its ends and an arrow between them |
| Theorem 10 and Proposition 9 | The same, over M_k. Then Lemmas 11 and 12, which use Theorem F of `segal-families-by-modules.md` over Boolean matrices. That theorem is not in the checker |

The missing statement is one theorem: **(universal) at →**, Proposition 2 of [`descent-is-effectivity.md`](descent-is-effectivity.md) §2. It says that the total object of a family over A ⊗ I is glued from the cylinder on its first end and its second end. It is read and holds on paper, from last structures and (lift) at arrows. So no rule is missing, only the terms.

**Its existence half is checked** (2026-12-30, vignettes [246](../checker/vignettes/246-transport-along-an-identity.ktt), [247](../checker/vignettes/247-arrows-of-the-object-of-maps-out-of-a-comma.ktt), [248](../checker/vignettes/248-transport-respects-composites-and-restriction.ktt) and [249](../checker/vignettes/249-maps-out-of-a-family-over-an-attached-arrow.ktt)). No rule is added.

> **Checked (`ext`, `extb`).** Let C be B with an arrow r : a ; i → b ; i attached along a, b : P → B, for any B and P. Let F be any family over C, with total object E and parts E_B, E_a and E_b over B, a and b. Let f : E_B → Z be any map, and let ν : (P ⊗ I) ×_P E_a → Z be f at the start and transport along r, then f, at the end. Then there is a map E → Z whose restriction to E_B is f.

*Example:* let F be any family over the walking arrow, with fibres E₀ and E₁ and transport t. A map E → Z can be given by g₀ on E₀, g₁ on E₁ and a map I × E₀ → Z from g₀ to t ; g₁.

*The proof* is the one of Proposition 2. The map is a section of Π(E, Z) over C. On B it sends a point e, with an arrow from its image to y, to f of its transport. On r it is an arrow over an identity, given by ν, followed by the arrow that goes with restriction along r. On the way, transport along an identity is shown to be the identity in every family, with no hypothesis.

**Such maps can also be taken over the base, for any two maps to it** (2026-12-31, vignettes [262](../checker/vignettes/262-maps-from-a-comma-with-their-images.ktt) to [266](../checker/vignettes/266-maps-over-the-base-out-of-an-object-over-an-attached-arrow.ktt)). Again no rule is added.

> **Checked (`rel`, `relq`, `relb`, `relc`).** Let C be B with an arrow r : a ; i → b ; i attached along a, b : P → B. Let p : E → C and q : Z → C be any maps. Neither has to be a family. Write E ↓ x for the comma of p and x. Its points are a point e of E, a point w, and an arrow p(e) → x(w). Take these data.
>
> - A map E ↓ i → Z over B.
> - A map E ↓ (a ; i) × (free arrow) → Z whose image in C runs along r. At the start it agrees with the first map at a. At the end it agrees with the first map at b, after r.
>
> Then there is a map E → Z over C. At a point e over a point of B it is the first map at e and the identity arrow, and the two images in C agree there.

*Example:* let p and q be two functors to the walking arrow. A functor E → Z over it is given by three things. One is a functor E₀ → Z₀. One is a functor E ↓ 1 → Z₁, defined on every object of E together with its arrow to 1. The last is a natural arrow on E₀ over 0 → 1, from the first functor to the second.

*The proof* replaces Π(p, Z) by a new object. A point of it is a point x of C and a map from E ↓ x to Z that lands over one point y of C, and y is recorded. So a point has two images x and y in C. On r the section is a composite of two arrows, over (identity, r) and over (r, identity). So it lies over r on both sides, and x and y are both the identity of C.

*A plan for Theorem 3 from this. Steps 1 and 3 are checked. Step 2 is not.* Let c : i x ≡ i y in C. The goal is u : x ≡ y with i(u) ≡ c.
1. Give each arrow f : i x → i z of C a degree in the object Two of two points: 0 for an identity and 1 for f ; r, whatever f is. It is the transport of the point 0 along f in a family with the fibre Two, in which r is constant with value 1. **This step is checked**, together with the way to use it. For any M, maps out of M × Two are given by cases, and so are the cells between them, over any base (vignettes [274](../checker/vignettes/274-maps-out-of-two-copies.ktt) and [275](../checker/vignettes/275-maps-out-of-a-product-with-two-points.ktt)). The degree respects restriction and has these two values (vignettes [276](../checker/vignettes/276-the-degree-of-an-arrow.ktt) and [277](../checker/vignettes/277-the-degree-on-a-comma.ktt)).
2. Let K be B and C joined by an arrow λ(b) : b → i(b) for each b. It is the total object of the family over D = (0 → 1) with the fibres B and C and with i as its transport. Let Z be the comma of K and C. A point of Z is a point k of K, a point c of C and an arrow k → c of K. Its map to C is c, so an arrow of Z from s(p) to t(p) that lies over r can be written down. Take E → C to be i x. Send (f : i x → i z) to (z, i z, λ(z)) if f has degree 0 and to (i z, i z, 1) if it has degree 1. By `rel` this gives a map E → Z over C. At (x, identity) it is the old point x. At (y, c) it lies over the point 0 of D, so c has degree 0, because a point of Two whose image in D is 0 is 0. So it is the old point y there, and the old points x and y are equal in Z, over c. This is a cell w : x ≡ y of K with w ; λ(y) ≡ λ(x) ; c. By step 3 it comes from a cell u of B, and then i(u) ≡ c, because λ(x) can be cancelled.
3. Equal old points of K come from equal points of B. For any map q : K → D with fibre P₀ over 0, the map P₀ → K reflects cells ≡, because loops at 0 in D are trivial. **This step is checked** for any K, and with the image in C (`lo`, `oP`, `oV`, `oVx`, vignettes [267](../checker/vignettes/267-loops-at-the-start-of-the-free-arrow.ktt) and [268](../checker/vignettes/268-equal-points-over-the-start-come-from-equal-points.ktt)). **It is also checked for this K**, for every map i : B → C and with no hypotheses (`oldp`, `oldpx`, vignettes [269](../checker/vignettes/269-old-points-moved-to-the-new-end.ktt), [272](../checker/vignettes/272-the-map-from-the-joined-object.ktt) and [273](../checker/vignettes/273-equal-old-points-of-the-joined-object.ktt)). They also have the map K → C, and that it takes an old point b to i(b).

This plan replaces one that used the arrows out of a point as a family over C. Neither that family nor a second copy of `rel` is needed now. An earlier form of it took the degree in D and the map to C from K. The first needs a maximum of two points of D, and the second needs the value of a transport on the arrows λ(b). The form above needs neither. K could also be written as an object of partial maps (§4.1), but the checker refuses that signature: an entry on the fibre over 0 is contravariant in the base. K as a total object avoids this, so no rule is asked for.

*What is left of S200:* step 2 of this plan, and putting the three together. Then Theorems 7 and 10. The last part of (universal) at →, that the map is determined by its data, is also open. Theorem 3 does not need it.

## 8. Open

- **S196(a):** done. Theorem 10 is read and holds, for every numeral k.
- **B30, S196(b):** a criterion by factorisations for exponentiable functors over a base with directed 2-cells, and the right adjoint from the kernel's rules (§4.4).
- **S197:** done, all of §§1 to 5 is read.
- **S200:** the rest of (universal) at → as terms of the checker, and then Theorems 3, 7 and 10 (§7).
