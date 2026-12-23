# Opetopic types without truncation, and Whitehead's theorem

*2026-12-23, ledger S125-H3, at the coordinator's request. Thread "Check the strict inner interchange proof". Argument level, by hand, **unread**. It uses [`free-operads-and-slices.md`](free-operads-and-slices.md) and [`opetopic-tower-of-a-category.md`](opetopic-tower-of-a-category.md), which are unread too, and the models of [`whitehead-and-cells.md`](whitehead-and-cells.md), which is read. No rule is proposed.*

## 0. Outcome

Three statements, over the present rules:

- **(H)** Every category-like opetopic type is that of a category: H3 with no truncation.
- **(W)** Whitehead: a map of groupoids f with ‖f‖ₙ invertible for every n is invertible.
- **(PC)** Postnikov towers converge: every groupoid X is the limit of its ‖X‖ₙ.

| | Result |
|---|---|
| (PC) ⇒ (W) ⇒ (H) | yes (§§3, 4) |
| (H) ⇒ (W) | **no.** (H) is true in the models 𝒱_𝔛 for *every* ∞-topos 𝔛, and (W) fails in one of them (§2) |
| (W) ⇒ (PC) | **no** (§4) |
| Is (H) derivable? | It is derived from one true sentence of arithmetic, (σ), of the form "for all numbers there is a number" (§3a). Whether the kernel proves (σ) is the only thing left |

So untruncated H3 needs neither Whitehead's theorem nor the convergence of Postnikov towers. It needs no principle about groupoids at all. Nothing found here is a reason for a new rule.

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
   - *In a topos in which Postnikov towers converge and are effective, (H) holds on objects.* The theorems for truncated arrows are derived in the kernel, so they hold in 𝒱_𝔜 for every topos 𝔜 (Proposition 1 of `whitehead-and-cells.md`). Lemmas 5 and 6 of [`opetopic-structures-are-algebras.md`](opetopic-structures-are-algebras.md) pass from truncated families to all, by the limit of the truncations.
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

*What this leaves.* The kernel proves that G is k-connected for every number k. What is asked is that G is contractible. For a general groupoid that step is (W), and it fails. But G is not general: it is glued from countably many cells, given by a list.
- *With dependent choice for sequences it follows* (a sketch). G is the colimit of finite stages G_s. A map from a finite complex to a groupoid that is k-connected for all k is merely constant, and by finiteness it is so at some later stage. Choose such stages one after another, with the homotopies. A sequential colimit of constant maps is contractible.
- *Without choice* one wants the homotopies by a formula, or by a search through codes for them. In spaces they exist. A formula would be a proof of (H) in the kernel. One way to look for it: pair the cells of ℓ\*Δ[m] outside Sp[m] so that each pair is added by a map S(o) → o, or by a map that Lemma 1 allows. An arrow i → j goes with the opetope that composes i → i + 1 → … → j. A 2-dimensional opetope that is not one of these is a source of a 3-dimensional one, whose other sources are the chosen ones for its own sources, and whose target is the chosen one for its target. In dimension 3 the two ways around a cell are two pastings with a common composite, and I have not found the rule for all dimensions.

## 3a. It is a sentence of arithmetic

*Added the same day.* The step from "k-connected for every k" to "contractible" is a homotopical principle for a general groupoid. For one that is given by a list of cells it is a search.

**Coded simplicial sets.** Let Y be a simplicial set whose simplices are numbers, with decidable membership and computed faces and degeneracies. |Y| is its realisation, a groupoid made as a first structure. A *coded map* from a finite simplicial set A to Y is a simplicial map from an iterated subdivision of A to Y. It is a finite list, so it is a number. It gives a map |A| → |Y|. A *coded sphere* is one from ∂Δᵏ, and a *coded filling* of it is one from Δᵏ that restricts to it, after further subdivision of ∂Δᵏ.

> **Proposition 6.** Suppose that for every coded sphere of Y, in every dimension k ≥ 0, there merely is a coded filling. Then |Y| ≃ ⊤.

*Proof.* Whether a number is a filling of a given sphere is decidable. So the least one exists, and there is a *function* from spheres to fillings: no choice is used. For k = 0 it gives a point y₀. List the non-degenerate simplices of Y so that faces come first. Define a contraction to y₀ by recursion on this list: at a simplex of dimension k, the simplex itself, the contraction on its boundary and y₀ make a coded sphere of dimension k in Y, and the chosen filling is the contraction there. The recursion is one on numbers, with codes as values. All together it is a coded map from the cone on Y to Y, stage by stage, with each stage extending the one before. So its realisation is a homotopy from the identity of |Y| to a constant map. ∎

**The complex B.** Fix m. Start with Sp[m] and attach, for each coded map into what is there already, the cells for S(o) → o, and those for the codiagonal o ⊔_{S(o)} o → o and its iterates, as mapping cylinders. Do this for all of them in turn, countably often. This gives a presheaf B on 𝕆 with values in coded simplicial sets, with maps Sp[m] ⊂ B → ℓ\*Δ[m]. For an opetope o and a point p of (ℓ\*Δ[m])ₒ, let B(o)_p be the part of B(o) over p. Let

> **(σ)** For all m, o and p, every coded sphere of B(o)_p has a coded filling.

(σ) has the form "for all numbers there is a number such that", with a decidable condition.

> **Theorem 7.** The kernel derives (H) from (σ), and (σ) is true.

*Proof.*
- *(H) from (σ).* For every category-like X, restriction Map(|B|, X) → Map(Sp[m], X) is invertible: each cell that is attached is one for which X has unique extensions, and |B| is the sequential colimit of the attachments. By (σ) and Proposition 6, |B|(o)_p ≃ ⊤ for all o and p, so |B| → ℓ\*Δ[m] is invertible. So Map(ℓ\*Δ[m], X) ≃ Map(Sp[m], X) for all category-like X. That is what the proof of Proposition 4 uses.
- *(σ) is true.* In spaces, B is category-like, since by simplicial approximation every map from the finite S(o) into B is coded, at some stage. So Sp[m] → B is the map to the free category-like presheaf. By Theorem 2 for spaces, ℓ\*Δ[m] is that one too. So B(o)_p is contractible, and its coded spheres have fillings, again by simplicial approximation. ∎

**What this means.** (H) asks for no principle about groupoids at all. The only question left is whether the arithmetic of the kernel proves the true sentence (σ).
- *An explicit rule for the fillings* (the pairing at the end of §3) would prove it with nothing further.
- *Otherwise,* the proof that (σ) is true is ordinary mathematics about countable simplicial sets. It can be done with codes, on the level of sets. For a sentence of this form a classical proof in Peano arithmetic gives a constructive one (Friedman's translation), so excluded middle is not an obstacle if the proof is arithmetical. That it is arithmetical is to be checked: the use of Theorem 2 for the finite pieces of B, for each fixed dimension k of the sphere, uses only a k-truncated case.
- *In contrast,* the groupoid (⊤, 𝕊) on which (W) fails is not given by any list of cells, so Proposition 6 does not speak of it.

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
| (σ) in the arithmetic of the kernel: by an explicit pairing of cells, or by checking that its ordinary proof is arithmetical (§3a) | open | "Check the strict inner interchange proof" |

## 7. To be read

1. Theorem 2, step 1: that the derived theorems, used in Fun([1], 𝒮), give that ℓ\* is fully faithful.
2. Lemma 1 and Proposition 4.
3. Proposition 5: that the truncation of R_m is category-like.
4. §3a: Proposition 6, and that B has unique extensions into every category-like X.
