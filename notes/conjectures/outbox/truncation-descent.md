# Does finite descent imply descent along truncation units?

## Setting and definitions

All categories are (∞,1)-categories. Fix an (∞,1)-category 𝒞 with finite limits and finite colimits.

- **Finite descent.** A colimit X = colim_{k∈K} D_k is *van Kampen* if the functor 𝒞/X → lim_{k∈K^op} 𝒞/D_k (pull back along the legs) is an equivalence. 𝒞 has *finite descent* if every colimit over a finite (∞,1)-category K, i.e. one with finitely many nondegenerate simplices, is van Kampen. Equivalently: finite colimits are universal (stable under pullback), and families over the pieces glue uniquely along finite colimits.
- **Truncations.** For n ≥ −2, an object T is *n-truncated* if Map(W, T) is an n-truncated space for every W. A map is n-truncated if it is n-truncated as an object of the slice. Assume 𝒞 has *n-truncations*: the full subcategory 𝒞_{≤n} is reflective for every n, with unit u_n : Y → τ_{≤n}Y.
- **Truncation descent, TD(n).** For every object Y, base change along u_{n+1} : Y → τ_{≤n+1}Y restricts to an equivalence

  (n-truncated maps over τ_{≤n+1}Y)  ≃  (n-truncated maps over Y).

In an ∞-topos TD(n) holds for every n: n-truncated maps are classified by an (n+1)-truncated object (Lurie, *Higher Topos Theory*, §6.1.6 and §6.5.1; Rasekh, *A theory of elementary higher toposes*, arXiv:1805.03805, Thm 3.60, the sub-universe of n-truncated objects is (n+1)-truncated). Every proof I know goes through an object classifier (a universe) for n-truncated maps, or through descent along all small colimits (geometric realisations of Čech nerves). Rasekh's construction of (−1)-truncations by iterated joins (arXiv:1812.10527, Thm 2.29) uses only finite colimits and a sequential colimit, but his descent results also assume universes.

In what follows, 𝒞 is **not** assumed to have object classifiers, local cartesian closure, a subobject classifier, or infinite colimits of any kind.

## Questions

**Question 1 (main).** Let 𝒞 have finite limits, finite colimits, finite descent and n-truncations for every n. Does TD(n) hold for every n ≥ −2? Either
(a) prove TD(n) for all n from these hypotheses alone; or
(b) give a 𝒞 satisfying the hypotheses in which TD(n) fails for some n. Then state the weakest additional hypothesis *of descent type* that restores TD(n) for all n, where "descent type" means: a class 𝒦 of diagram shapes (and, if needed, a class of maps to be descended) together with the requirement that colimits of shape in 𝒦 are van Kampen for that class. Candidates are sequential colimits, geometric realisations of Čech nerves of effective epimorphisms, or the (n+2)-skeleta of such Čech nerves restricted to n-truncated maps. Prove that the hypothesis you give suffices, and show by an example that finite descent alone does not.

**Question 2 (fallback, only if Question 1 resists).** Settle TD(−1) under the hypotheses of Question 1: descent of (−1)-truncated maps (monomorphisms) along u_0 : Y → τ_{≤0}Y. If a counterexample to Question 1 exists, say whether it already fails TD(−1).

## What is known to me

- In any 𝒞 as above, u_{n+1} is (n+1)-connected in the sense that its diagonal tower is, and n-connected maps are stable under base change wherever pullbacks preserve the relevant colimits (Rasekh, arXiv:1812.10527, Lemma 3.30 and Cor. 3.36, both stated with universes available).
- Finite descent gives, for each finite cell-attachment presentation, unique extension of n-truncated families across attached cells of dimension ≥ n+3. So TD(n) would follow if τ_{≤n+1}Y were the colimit of a finite (or sequential) cell-attachment tower on Y with the cell-attachment colimits van Kampen. The obstruction is identifying that colimit with τ_{≤n+1}Y without an object classifier.
- A model with finite limits, finite colimits, finite descent and truncations, but without initial algebras for some polynomial-type signatures, is the (∞,1)-category of eventually-connected sequences of maps of spaces. TD(n) holds there, so it is not a counterexample to Question 1.
