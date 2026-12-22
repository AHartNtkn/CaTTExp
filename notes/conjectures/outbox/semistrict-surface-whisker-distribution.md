# Which strict laws a Gray-enriched CaTT can absorb when whiskering across an object distributes over composition

## 1. Setting

**CaTT** is Finster–Mimram's type theory for weak ω-categories (*A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv:1706.02866). Contexts are finite computads; types are ⋆ or `t →_A u`; terms are variables or `coh_{Δ, A}[σ]` with Δ a pasting context, A a type over Δ and σ a substitution; the `coh` rule has a side condition on (Δ, A) alone; there is no definitional equality.

**The Gray variant CaTT_G.** Every pasting context is a wedge Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ. Let 𝔉(Δ) be the free category on Δ enriched in strict ω-categories with the lax Gray tensor: its homs are ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), with ν, λ Steiner's functors (*Omega-categories and chain complexes*, HHA 6, 2004) and ⊗ the Ara–Maltsiniotis tensor. A term t over Δ has an image ⟦t⟧ ∈ 𝔉(Δ). The head (Δ, t → u) is accepted iff
- (operation) ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, with τ_Δ the total cell; or
- (coherence, variable form) ⟦t⟧ = ⟦u⟧ and t, u each use every variable of Δ.

Inside a hom, composition is strictly associative and unital and interchange is strict; the interchanger of cells in adjacent homs is a non-invertible generator.

**Words and laws.** Words over a pasting context are terms built from variables, identities and binary composites a ∗ₖ b along a common k-cell. For k ≥ 1 the cells a and b may have any dimensions > k; for k = 0 one of them is a 1-cell. (So CaTT_G has no composite across an object of two cells of dimension ≥ 2.) Laws:
- A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z);
- U: 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b;
- I_j (j ≥ 1): interchange of two cells glued along a j-cell, in whiskering form. Let a, b have dimensions p, q > j and be composable at j, and let k = min(p, q) − 1:
  (a ∗ⱼ s_k b) ∗ₖ (t_k a ∗ⱼ b) = (s_k a ∗ⱼ b) ∗ₖ (a ∗ⱼ t_k b),
  where s_k, t_k are the iterated k-dimensional source and target;
- **D₀** (distribution of whiskering across an object): for a 1-cell f and cells x, y of dimension > k ≥ 1 composable at k, with f ∗₀ x defined,
  f ∗₀ (x ∗ₖ y) = (f ∗₀ x) ∗ₖ (f ∗₀ y),
  and the mirror law (x ∗ₖ y) ∗₀ f = (x ∗₀ f) ∗ₖ (y ∗₀ f). All of these laws hold in 𝔉, because whiskering by a fixed 1-cell is a strict ω-functor between homs. D₀ is the instance of interchange across an object in which one of the two cells is an identity; full interchange across an object (I₀) is not a law of 𝔉.

For a set S of laws, **≈_S** is the smallest equivalence on terms and types that is a congruence for every constructor (arrow types, the type and the tuple of a coh) and contains
- (i) w ≈ w′ for words over a pasting context, each well typed in CaTT_G, that are equal in the free algebra satisfying exactly the laws in S;
- (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted and every well-typed σ;

and closed under substitutions that are typed in CaTT_G + ≈_S (*surface* substitutions, so the closure includes tuples typed only by conversion; ≈_S and the typing judgment are generated together). The typing condition in (i) concerns the generic words only, before substitution. CaTT_G + ≈_S adds the conversion rule "from Γ ⊢ t : A and A ≈_S B infer Γ ⊢ t : B". It is *conservative* if every CaTT_G-type over a finite context that is inhabited in CaTT_G + ≈_S is inhabited in CaTT_G.

The words in (i) must be well typed in CaTT_G, but their sources and targets need not be syntactically equal, only equal in the free algebra. This is the **wide** relation. If (i) and (ii) are restricted to pairs with syntactically equal types, the relation is the **raw-parallel** one.

## 2. What is known

All of the following is about the wide relation, in every finite context and dimension, for the variable form of the coherence case.

1. **I₀** is never conservative: the directed Gray square converts to its reverse, which is empty (dimension 3).
2. **Units with exchange.** For every j ≥ 1, ≈ with U and I_j fails. The failure is at the j-fold suspension of a globe with one scalar a : 1ₓ → 1ₓ, in dimension j + 4 (an Eckmann–Hilton braid, separated by a model with lists of colours and colour-preserving bijections).
3. **{A, U}** is conservative. The proof is by induction on cuts: each subdivision is kept functorially, and no exchange is imposed.
4. **No units.** With A and without U, at most one exchange cut is conservative, and two cuts fail. Without A and U, a set J of positive cuts is conservative iff J contains no triple a < b < c = b + 1.
5. So the maximal conservative sets among A, U and the I_j (j ≥ 1) are {A, U}, {A, I_j} for each j, and the triple-avoiding sets of cuts.
6. **Raw-parallel relation (unpublished; checked independently).** Identify all pairs of words over a pasting context that are well typed in CaTT_G, have syntactically equal types, and have equal image in 𝔉. This relation, with (ii), is conservative. It contains D₀ and every I_j with j ≥ 1. The proof is a rank induction in an auxiliary theory in which each whiskering by a fixed 1-cell is a functor, together with a return algorithm. So D₀ causes no failure in its raw-parallel form.
7. Nothing is known about the wide relation with D₀.

Proof references for items 1–5: <https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md>. For item 6: <https://github.com/AHartNtkn/CaTTExp/blob/0123b8a107c89d4d92f4092e7a87c831e0511b6d/notes/conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md>, part 1.

## 3. Question

**Q (main).** For every set S ⊆ {A, U, D₀} ∪ {I_j : j ≥ 1}, decide whether the wide relation ≈_S is conservative over CaTT_G in every finite context and dimension. In particular, does adding D₀ to each maximal set of item 5 keep it conservative? If some S ∪ {D₀} fails, give the counterexample with its least failing dimension, and the maximal conservative sets that contain D₀.

## 4. What counts as an answer

A proof or counterexample in every finite context and every dimension, for the variable form of the coherence case. Small cases only as supporting evidence.
