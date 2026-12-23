# Opetopic types without truncation, and Whitehead's theorem

*2026-12-23, ledger S125-H3, at the coordinator's request. Thread "Check the strict inner interchange proof". Argument level, by hand, **read** (`reviews/opetopic-types-without-truncation-check-2026-12-23.md`): it holds, Theorem 7 included, with W-1, W-2, L-1 and N-1 there written in. It uses [`free-operads-and-slices.md`](free-operads-and-slices.md) and [`opetopic-tower-of-a-category.md`](opetopic-tower-of-a-category.md), which are unread too, and the models of [`whitehead-and-cells.md`](whitehead-and-cells.md), which is read. No rule is proposed.*

## 0. Outcome

Three statements, over the present rules:

- **(H)** Every category-like opetopic type is that of a category: H3 with no truncation.
- **(W)** Whitehead: a map of groupoids f with ‖f‖ₙ invertible for every n is invertible.
- **(PC)** Postnikov towers converge: every groupoid X is the limit of its ‖X‖ₙ.

| | Result |
|---|---|
| (PC) ⇒ (W) | yes (§4) |
| (H) ⇒ (W) | **no.** (H) is true in the models 𝒱_𝔛 for *every* ∞-topos 𝔛, and (W) fails in one of them (§2) |
| (W) ⇒ (PC) | **no** (§4) |
| Is (H) derivable? | **yes** (§3a, Theorem 9), from the truncated case and a form of Whitehead's theorem that is derivable: the one for groupoids given by a list of cells (Theorem 7) |

So untruncated H3 needs neither Whitehead's theorem nor the convergence of Postnikov towers. It needs no new principle at all. Nothing found here is a reason for a new rule.

## 1. The form of (H)

Let 𝕆 be the category of opetopes, with sets as homs, and ℓ : 𝕆 → Δ the functor that counts the leaves of the 2-dimensional iterated target: a point goes to [0], an arrow to [1], and an opetope with m leaves to [m]. The faces of an opetope go to the maps of Δ that say where they sit. *(It is the ℓ of the tower note, read on opetopes.)*

An opetopic type over Id is a family X over 𝕆, contravariant: the family X_n over the colours of M_n is the values of X at the opetopes of dimension n, over their boundaries. For o of dimension n ≥ 2 let S(o) be the part of o that its source faces generate, and τo its target face. X is *category-like* if X(o) → X(S(o)) is invertible for all these o, where X(S(o)) is the limit of X over the faces in S(o).

For a Segal family Z over Δ, ℓ\*Z is category-like. (H) says that Z ↦ ℓ\*Z is an equivalence from Segal families of groupoids over Δ to category-like X. By the two notes this is derived when the arrows are k-truncated, with k a variable.

> **Lemma 1.** Let X be category-like and o of dimension n ≥ 3. Then X(o) → X(τo) is invertible.

*Proof.* S(o) is a tree of opetopes of dimension n − 1. Each of them is determined by its sources. Going down the tree, X(S(o)) is X at the leaves of the tree, which are opetopes of dimension n − 2 glued as in S(τo). So X(o) ≃ X(S(o)) ≃ X(S(τo)). Also X(τo) ≃ X(S(τo)). ∎

So X(o) is a product of X at arrows over X at points: one arrow for each leaf of ℓ(o), at every dimension. No truncation is used. What is missing for (H) is only the *coherence*: that these identifications fit together over all of 𝕆.

## 2. (H) is true in every 𝒱_𝔛

> **Theorem 2.** For every ∞-topos 𝔛, (H) holds in 𝒱_𝔛, the ω-categories in 𝔛.

*Proof.* Let 𝒮 be the ∞-category of spaces. Let 𝒟 be the full part of Fun(𝕆ᵒᵖ, 𝒮) on the category-like X, and 𝒞 the full part of Fun(Δᵒᵖ, 𝒮) on the Segal spaces. Both are the objects that are local for a small set of maps between representable or finite presheaves, so both are presentable. ℓ\* : 𝒞 → 𝒟 preserves limits and filtered colimits.
1. *ℓ\* is an equivalence.*
   - *In a topos in which Postnikov towers converge and are effective, (H) holds on objects.* The theorems for truncated arrows are derived in the kernel, so they hold in 𝒱_𝔜 for every topos 𝔜 (Proposition 1 of `whitehead-and-cells.md`). Lemmas 5 and 6 of [`opetopic-structures-are-algebras.md`](opetopic-structures-are-algebras.md) pass from truncated families to all, by the limit of the truncations. They are stated for the tower form, and apply here since 𝕆 is direct: a presheaf on 𝕆 is a tower of families over the values at boundaries.
   - Take 𝔜 := Fun([1], 𝒮) and its slices over constant objects. There truncations and limits are pointwise, so Postnikov towers are as in spaces. (H) for objects of 𝔜, with any space of parameters, says that Fun([1], 𝒞) → Fun([1], 𝒟) is an equivalence on the spaces of objects. The same holds for 𝒞 → 𝒟, with 𝔜 := 𝒮. Taking the fibres over the two ends, 𝒞(A, B) → 𝒟(ℓ\*A, ℓ\*B) is an equivalence. So ℓ\* is fully faithful and hits every object.
2. *Passing to 𝔛.* The objects of Fun(𝕆ᵒᵖ, 𝔛) that are category-like are the functors 𝔛ᵒᵖ → 𝒟 that preserve limits, since the condition is that maps between limits are invertible. The same holds for 𝒞. So ℓ\* in 𝔛 is composition with the equivalence of step 1. ∎

> **Corollary 3.** (H) does not imply (W) over the rules, and it does not imply (PC).

*Proof.* In 𝒱_𝔛 for 𝔛 the parametrised spectra all rules hold and (W) fails (`whitehead-and-cells.md`, Proposition 2). (H) holds there. (PC) implies (W). ∎

*Why Postnikov towers do not matter in the end.* They are used in step 1 for spaces only. (H) compares two localisations of presheaves on fixed small categories. Such a comparison is about spaces, once, and then holds with values anywhere.

## 3. One statement about fixed data

For m in ℕ let Sp[m] ⊂ ℓ\*Δ[m] be the presheaf on 𝕆 with the points 0, …, m and the arrows i − 1 → i. Let R_m be the free category-like family with a map from Sp[m]. It is a first structure: the inverse of X(o) → X(S(o)) is an entry with a finite limit of values of X as its source and a value of X as its target. ℓ\*Δ[m] is category-like, so there is a map

    r_m : R_m → ℓ*Δ[m].

> **Proposition 4.** (H) holds iff r_m is invertible for all m. This is one statement over ℕ, about a first structure made from countable sets. No variable for a groupoid occurs in it.

*Proof.*
- *If.* Let X be category-like, and Z([m]) := the groupoid of maps ℓ\*Δ[m] → X, a family over Δ. By the hypothesis it is that of the maps R_m → X, so of the maps Sp[m] → X. So Z is a Segal family. The identity of ℓ(o) is an element of ℓ\*Δ[ℓ(o)] at o. Evaluation at it gives (ℓ\*Z)(o) → X(o), natural in o. It is an equivalence at the point and at the arrow, and both sides are category-like, so at every o. For X = ℓ\*Z′ the same formula gives back Z′, since maps Sp[m] → ℓ\*Z′ are Z′([m]).
- *Only if.* By (H), R_m is ℓ\*Z for a Segal family Z. Maps ℓ\*Z → ℓ\*Z′ are maps Z → Z′. So Z is the free Segal family on Sp[m], which is Δ[m]. ∎

> **Proposition 5.** (W) implies (H).

*Proof.* By Proposition 4 it is enough to have r_m, and by the condition it is enough to look at points and arrows. Let G be the groupoid of the arrows of R_m from i to j. The target of r_m there is ⊤ if i ≤ j, and empty otherwise. The k-truncation of the arrows of R_m is again category-like, by the argument of Lemma 5 of `opetopic-structures-are-algebras.md`: a composition into a k-truncated family extends in one way along a k-connected map. So it is the free one among those with k-truncated arrows. For those (H) is derived, so it is ℓ\*Δ[m]. So ‖G‖ₖ is ⊤ or empty, for every k. By (W), G is so too. ∎

*What this leaves.* The kernel proves that G is k-connected for every number k. What is asked is that G is contractible. For a general groupoid that step is (W), and it fails. But G is not general: it is glued from countably many cells, given by a list. §3a uses this.

## 3a. The proof: Whitehead's theorem for groupoids given by lists

*Added the same day. It replaces a first version, which reduced (H) to a sentence of arithmetic. That sentence is now proved.*

The step from "k-connected for every k" to "contractible" is a homotopical principle for a general groupoid. For one that is given by a list of cells it is a theorem.

**Coded simplicial sets.** Call a simplicial set Y *coded* if its simplices are numbers, with decidable membership and computed faces and degeneracies. |Y| is its realisation, a first structure and a groupoid. A map from a finite simplicial set to Y is a finite list, so it is a number. So path objects and loop objects of coded Kan complexes are coded.

*Search.* If for every x in ℕ there merely is a y in ℕ with a decidable property P(x, y), the least one gives a function. No choice is used. So a coded Kan complex has a function that fills its horns.

> **Lemma 6.** Let p : E → Y be a Kan fibration of coded simplicial sets.
> 1. |E| → |Y| has the fibre |E_y| at a vertex y, and |–| keeps pullbacks along p.
> 2. If all spheres in the fibres have fillings, relative to p, then |E| ≃ |Y|.
> 3. If Y is Kan and y₀ a vertex, then the groupoid of paths from y₀ to y₀ in |Y| is |ΩY|.
> 4. If Y is Kan, ‖|Y|‖₀ is the quotient of the set Y₀ by the relation "there is an edge".

*Proof.*
1. *Used:* Δᵒᵖ is sifted, so |X × Δ¹| ≃ |X| × |Δ¹|, and simplicial homotopies realise to homotopies. |E| is the colimit of the |E_s| over the simplices s of Y, with E_s the pullback of E along s. The inclusion of the fibre at a vertex of s into E_s is a homotopy equivalence, with the homotopies made from the function that fills horns. So all transitions |E_s| → |E_s′| are invertible, and descent at ≡ gives a family over |Y| with these fibres. The colimit is over a set of codes, so it is a first structure of the usual kind.
2. The filling function gives a section and a homotopy, simplex by simplex.
3. Apply 1 to the path fibration, whose total object is contractible by 2.
4. A map from |Y| to a set is a map from Y₀ that agrees at the ends of the edges. For a Kan complex the relation is an equivalence relation. ∎

> **Theorem 7.** Let Y be a coded simplicial set. If |Y| is k-connected for every k in ℕ, then |Y| ≃ ⊤.

*Proof.* Attach fillings for all horns, countably often. This gives a coded Kan complex Z, and |Y| → |Z| is invertible, since attaching along a horn changes nothing.
- *Claim, for every k:* if Z is a coded Kan complex and |Z| is k-connected, then each map ∂Δʲ → Z with j ≤ k + 1 extends to Δʲ. *Induction on k ≥ −1.* For k = −1, |Z| is merely inhabited, so Z₀ is. For k = 0, by Lemma 6.4 and the effectiveness of quotients of sets (`descent-and-what-it-gives.md` §4.10), any two vertices merely have an edge. For k + 1, |ΩZ| is k-connected at each vertex by Lemma 6.3, so the claim holds for ΩZ. By the usual argument in a Kan complex (May, *Simplicial objects in algebraic topology*, §§3–4; Goerss–Jardine I.7), which is combinatorial and so works with the filling function, a sphere in Z can be moved to one with all faces but one at the base point, and that is a sphere in ΩZ of one dimension less.
- So all spheres in Z have fillings, merely, and by search there is a function that gives them. By Lemma 6.2, |Z| ≃ ⊤. ∎

*So a groupoid given by a list satisfies (W).* The groupoid (⊤, 𝕊) on which (W) fails is given by no such list. The countable case needs no choice, because fillings are numbers.

**The free category-like family is given by a list.** Fix m. Start with Sp[m] and solve, countably often, all lifting problems in coded simplicial presheaves on 𝕆 of these two kinds, by attaching cells:
- (a) o × Λ ∪ ∂o × Δᵏ → o × Δᵏ, for a horn Λ ⊂ Δᵏ;
- (b) o × ∂Δᵏ ∪ S(o) × Δᵏ → o × Δᵏ, for o of dimension ≥ 2.

Each problem has a finite source, so it is a number, and it occurs at a finite stage. Call the result B. It has a map to ℓ\*Δ[m], as that is a category-like family of sets.

> **Lemma 8.** |B| is R_m. Its points are 0, …, m, and its arrows from i to j are the realisation of a coded simplicial set.

*Proof.*
- *Maps out.* Every cell attached in (a) or (b) is one along which maps to a category-like X extend in exactly one way. So Map(|B|, X) ≃ Map(Sp[m], X).
- *|B| is category-like.* By (a), B is Reedy fibrant (𝕆 is direct), so for every mono A ⊂ A′ of finite presheaves Map(A′, B) → Map(A, B) is a Kan fibration, by pushout-products. In particular restriction from o to ∂o, and to every part of ∂o, is one. So by Lemma 6.1 the value |B(S(o))| is the limit of the |B(o′)| over the faces in S(o), as S(o) is glued from its faces one at a time. By (b) and Lemma 6.2, |B(o)| → |B(S(o))| is invertible.
- *Points.* No cell of (b) adds a point, and those of (a) at a point add contractible pieces. ∎

> **Theorem 9.** r_m : R_m → ℓ\*Δ[m] is invertible for every m. So **(H) is derived**: Segal families of groupoids and category-like opetopic types are the same, with no truncation.

*Proof.* Let k be in ℕ, and let P be the family o ↦ ‖R_m(o)‖ₖ, over the set of the points. P is again a presheaf on 𝕆. R_m(o) is a sum, over the possible points, of finite products of arrows of R_m (§1). Truncation keeps finite products and sums over a set, for k ≥ 0. So P is category-like, with k-truncated arrows. By §1 it is ℓ\* of a Segal family Z. Maps from P to a category-like X with k-truncated arrows are maps R_m → X, so maps Sp[m] → X. So Z is the free Segal family on Sp[m] among those with k-truncated arrows. That is Δ[m], whose arrows are sets. Hence the k-truncation of the arrows of R_m from i to j is ⊤ for i ≤ j, and is empty for i > j.

This holds for every k. By Lemma 8 and Theorem 7 the arrows of R_m from i to j are ⊤ for i ≤ j. For i > j they are empty. So r_m is invertible at points and at arrows. Both sides are category-like, so it is invertible. Now use Proposition 4. ∎

*What was used about truncated types:* (H) with k-truncated arrows for k a variable, that is Theorem 1 of [`opetopic-tower-of-a-category.md`](opetopic-tower-of-a-category.md) with Theorem 9 of [`free-operads-and-slices.md`](free-operads-and-slices.md). Both are read and hold. Theorem 2 above, about 𝒱_𝔛, now also follows from this one, as the kernel is sound there.

## 4. (W) and (PC)

**(PC) ⇒ (W).** If X ≃ lim ‖X‖ₙ, naturally in X, then a map that is invertible on all truncations is invertible. In families over Y this is (W).

**(W) does not give (PC).** In 𝒱_𝔛, (W) says that 𝔛 is hypercomplete and (PC) that each object is the limit of its Postnikov tower. There is a hypercomplete ∞-topos with an object that is not: Example 3.17 of Mondal and Reinecke, *On Postnikov completeness for replete topoi* ([arXiv:2210.14146](https://arxiv.org/abs/2210.14146)), after Morel and Voevodsky. It is the hypercomplete topos of the finite sets with an action of G, the product of infinitely many copies of ℤ/2, and the object is the hypersheaf of ∏ K(ℤ/2, i). All rules hold in 𝒱_𝔛 for this 𝔛 too.

**What is between them is choice.** By Theorem 1.1 of Anel and Barton, *Choice axioms and Postnikov completeness* ([arXiv:2403.19772](https://arxiv.org/abs/2403.19772)), if a form of countable choice holds in 𝔛, for d-connected maps with some fixed d, then the hypercompletion and the Postnikov completion agree. So with countable choice (W) and (PC) are the same.

## 5. What this says about a rule

- (W) and (PC) are both true in Cat_ω, and neither is derivable.
- H3 was the one row of the lists for which I had used a Postnikov tower. It turns out not to need one: (H) is true even where both fail.
- So the lists still give no use for (W) but F11 itself.

## 6. What is left

| Item | State | Owner |
|---|---|---|
| A reading of this note and of the two it uses | done: `reviews/opetopic-types-without-truncation-check-2026-12-23.md`, `reviews/free-operads-and-slices-check-2026-12-23.md`, `reviews/opetopic-tower-of-a-category-check-2026-12-23.md` | — |

## 7. Read

Read on 2026-12-23 (`reviews/opetopic-types-without-truncation-check-2026-12-23.md`). Theorem 2 step 1, Lemma 1, Proposition 4, Lemma 6.1, the induction in Theorem 7, Lemma 8 and Theorem 9 hold. Proposition 5 is superseded by Theorem 9.
