# Interchange laws a Gray-enriched CaTT can absorb when unequal-height exchange is imposed at every cut

## 1. Setting

**CaTT** is Finster–Mimram's type theory for weak ω-categories (*A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv:1706.02866). Contexts are finite computads; types are ⋆ or `t →_A u`; terms are variables or `coh_{Δ, A}[σ]` with Δ a pasting context, A a type over Δ and σ a substitution; the `coh` rule has a side condition on (Δ, A) alone; there is no definitional equality.

**The Gray variant CaTT_G.** Every pasting context is a wedge Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ. Let 𝔉(Δ) be the free category on Δ enriched in strict ω-categories with the lax Gray tensor: its homs are ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), with ν, λ Steiner's functors (*Omega-categories and chain complexes*, HHA 6, 2004) and ⊗ the Ara–Maltsiniotis tensor. A term t over Δ has an image ⟦t⟧ ∈ 𝔉(Δ). The head (Δ, t → u) is accepted iff
- (operation) ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, with τ_Δ the total cell; or
- (coherence, variable form) ⟦t⟧ = ⟦u⟧ and t, u each use every variable of Δ.

Inside a hom, composition is strictly associative and unital and interchange is strict; the interchanger of cells in adjacent homs is a non-invertible generator.

**Words and laws.** Words over a pasting context are terms built from variables, identities, vertical composition and whiskering. Laws:
- A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z);
- U: 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b;
- I_j (j ≥ 1): interchange along j-cells, in whiskering form: for j-composable a, b of dimension > j, (a ∗ⱼ s b) ∘ (t a ∗ⱼ b) = (s a ∗ⱼ b) ∘ (a ∗ⱼ t b). For cells of **unequal** dimension, the **all-cuts reading** imposes the analogous law at the cut j for **every** common cut j below the lower of the two dimensions, using the iterated j-faces of the higher cell. (The *immediate reading* imposes it only at k = min(dim a, dim b) − 1.)

For a set J of positive cuts, **≈_J** is the smallest congruence on terms and types containing
- (i) w ≈ w′ for words over a pasting context, each well typed in CaTT_G, that are equal in the free algebra satisfying exactly the laws I_j, j ∈ J (all-cuts reading);
- (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted;

and closed under substitutions that are well typed in the theory with conversion (so the closure includes tuples typed only by conversion). CaTT_G + ≈_J adds the conversion rule "from Γ ⊢ t : A and A ≈_J B infer Γ ⊢ t : B". It is *conservative* if every CaTT_G-type over a finite context that is inhabited in CaTT_G + ≈_J is inhabited in CaTT_G.

## 2. What is known

1. **I₀** (interchange across objects) is never conservative: the directed Gray square converts to its reverse, which is empty (dimension 3).
2. **With units.** For every j ≥ 1, ≈ with U and I_j fails, at the j-fold suspension of a globe with one scalar a : 1ₓ → 1ₓ, in dimension j + 4 (Eckmann–Hilton braid; separation by a model with lists of colours and colour-preserving bijections). With A and U and no exchange the relation is conservative in every finite context and dimension. With A and no U, at most one exchange cut is conservative, and two cuts fail.
3. **Immediate reading, no A, U (complete).** J is conservative iff J contains no triple a < b < c = b + 1. Proof references: <https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md>.
4. **All-cuts reading, no A, U.**
   - Every J with |J| ≤ 2 is conservative.
   - Every J containing a < b < c = b + 1 fails, by inclusion from the immediate case.
   - Dimension bound: CaTT_G + ≈_J is conservative through dimension (third smallest cut of J) + 3.
5. **Obstructions to two arguments for a spaced triple a < b < c with c > b + 1** (all-cuts reading). The construction of item 3's failure extends through its matching calculation. But the factors X ∗_b R₊(s_l v) and Y ∗_b L₊(t_l u) become composable at every l with b < l < c, already visible at l = b + 1 by immediate exchange. An integer-valued separation model, discrete above the integers, cannot interpret a raw head one rank up that compares two evaluations with corrections 1 and 0. Text: <https://github.com/AHartNtkn/CaTTExp/blob/434392b185ab2df7962371744a39c519601f1349/notes/conjectures/outbox/semistrict-surface-gray-kernel-r2-wide.md>.
6. **Raw-parallel relation.** If (i) and (ii) are restricted to words with syntactically equal types, every set of laws without I₀ is conservative, under either reading (unpublished; rank induction with functorial single whiskers in an auxiliary theory).

## 3. Question

**Q (main).** Under the all-cuts reading, without A or U, classify the conservative sets J of positive cuts over CaTT_G, in every finite context and dimension. In particular, is every J that contains no consecutive triple a < b < c = b + 1 conservative, or does some spaced triple a < b < c (c > b + 1) fail? Give a proof, or a counterexample with its least failing dimension. A classification that depends on gaps between cuts should state the dependence for all J.

## 4. What counts as an answer

A proof or counterexample in every finite context and every dimension, for the variable form of the coherence case. Small cases only as supporting evidence.
