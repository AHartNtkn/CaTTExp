# Does finite descent imply descent along truncation units? (round 2)

## Setting and definitions

All categories are (∞,1)-categories. Fix an (∞,1)-category 𝒞 with finite limits and finite colimits.

- **Finite descent.** A colimit X = colim_{k∈K} D_k is *van Kampen* if the functor 𝒞/X → lim_{k∈K^op} 𝒞/D_k, given by pulling back along the legs, is an equivalence. 𝒞 has *finite descent* if every colimit over a finite (∞,1)-category K (finitely many nondegenerate simplices) is van Kampen.
- **Truncations.** For n ≥ −2, an object T is *n-truncated* if Map(W, T) is an n-truncated space for every W. A map is n-truncated if it is n-truncated as an object of the slice. 𝒞 has *n-truncations* if the full subcategory 𝒞_{≤n} is reflective, with unit u_n : Y → τ_{≤n}Y.
- **Truncation descent, TD(n).** For every object Y, base change along u_{n+1} : Y → τ_{≤n+1}Y restricts to an equivalence of ∞-categories

  (n-truncated maps over τ_{≤n+1}Y)  ≃  (n-truncated maps over Y).

  This means full faithfulness on mapping spaces together with essential surjectivity.
- **Natural numbers object.** An object ℕ with 0 : 1 → ℕ and s : ℕ → ℕ, initial among such data. An *internal sequence* is a map p : E → ℕ together with a map σ : E → E over s (so σ sends the fibre E_k to E_{k+1}). Its colimit is the coequalizer of id_E and σ (the telescope), which is a finite colimit. So internal sequential colimits are van Kampen whenever finite descent holds.

In an ∞-topos TD(n) holds for every n, because n-truncated maps are classified by an (n+1)-truncated object (Lurie, *Higher Topos Theory*, §6.1.6, §6.5.1; Rasekh, arXiv:1805.03805, Thm 3.60). Here 𝒞 is **not** assumed to have object classifiers, local cartesian closure, a subobject classifier, or infinite colimits of any kind.

## What is known

The following were proved in the previous round. The full proofs are in <https://github.com/AHartNtkn/CaTTExp/blob/a70e85dcf27744552733681d1efbe1758cad37a0/notes/conjectures/answered/truncation-descent-2026-12-14.md> (the problem statement, then Researcher Response 1; part and section numbers below refer to that response).

1. **TD(−2)** holds. Global m-truncation units are left orthogonal to m-truncated maps (Part I).
2. **Stable images from finite descent alone** (Part II). In every slice of a 𝒞 with finite limits and finite van Kampen colimits, there are pullback-stable image factorizations, given by a fixed finite construction: a subterminal reflection obtained as the support of a fixed finite acyclic complex. No truncation is needed for this. Consequently, under the hypotheses of Question 1, **pullback along u_0 is fully faithful on subobjects**. So the (−1)-case of TD reduces to essential surjectivity. Global 0-truncation also commutes with closed reflection along a global subterminal.
3. **The candidate descent and the gap.** For u : Y → T = τ_{≤0}Y and a mono U ↪ Y, the only possible descended subobject is V = im(U → T). The open assertion is that U → Y ×_T V is an equivalence. A sufficient condition is that the diagonal Y → Y ×_T Y has full image. Equivalently, it suffices that im(Δ_Y) → Y ×_T Y is an equivalence.
4. **Monic-point criterion** (Part V §1). Under the hypotheses of Question 1, TD(−1) is equivalent to: for every monomorphism p : 1 ↪ P, the square with p on top, η_P and τ_{≤0}p on the sides, and id_1 at the bottom left is cartesian. In particular, a 0-connected P (τ_{≤0}P ≃ 1) with a proper monic point would be a counterexample to TD(−1).
5. **Sufficient descent-type hypotheses** (Part I, Theorems 6.1 and 7.1). TD(n) holds for all n if 𝒞 also has effective universal geometric realizations of groupoid objects (the ∞-pretopos condition; the proof embeds 𝒞 into sheaves for the effective-epimorphism topology). It also holds if every external sequence X₀ → X₁ → ⋯ has a van Kampen colimit, because finite simplicial exhaustion then makes simplicial realizations van Kampen and groupoid objects effective. Neither condition is known to be necessary.
6. **Strategies that do not work** (Part IV). Each of these is a counterexample to the strategy only, not to TD:
   - Truncated presheaves carrying finite colimits to limits need not be truncation-local, even with a representable diagonal and a univalent relatively representable family.
   - Ordinary Ind-completion does not preserve finite descent.
   - Some 𝒞 satisfying the hypotheses has no finite-exact functor to a nondegenerate ∞-topos (a cofinite-filter product); that example satisfies TD.
   - The full finite arrow closure of identities and a zero arrow over an effective epimorphism is the whole arrow category.
7. TD(n) holds in the (∞,1)-category of eventually-connected sequences of maps of spaces. That category has finite limits, finite colimits, finite descent and truncations, but lacks some initial algebras.

## Questions

**Question 1 (main).** Let 𝒞 have finite limits, finite colimits, finite descent, and n-truncations for every n. Prove TD(n) for every n ≥ −2. Or give such a 𝒞 in which TD(n) fails for some n, together with the weakest descent-type hypothesis that restores it. Here "descent type" means a class of diagram shapes, and if needed a class of maps, whose colimits are required to be van Kampen. Prove that the hypothesis suffices, and that finite descent alone does not.

**Question 2 (main, the setting with a natural numbers object).** Same as Question 1, with the additional assumption that 𝒞 has a natural numbers object. Internal sequential colimits, as defined above, are then van Kampen automatically. Does TD(n) hold for every n? If the answer to Question 1 is negative, does a natural numbers object (or, more generally, initial algebras of polynomial endofunctors on slices) rule out the counterexample?

**Question 3 (fallback, only if Questions 1 and 2 resist).** Settle TD(−1) under the hypotheses of Question 1 or of Question 2. By item 4, this is the question whether every monic point of a 0-connected object is an equivalence, or more generally whether the monic-point square is cartesian.
