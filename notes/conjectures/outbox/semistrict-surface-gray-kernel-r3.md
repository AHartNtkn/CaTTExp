# Interchange laws a Gray-enriched CaTT can absorb when unequal-height exchange is imposed at every cut

## 1. Setting

**CaTT** is Finster–Mimram's type theory for weak ω-categories (*A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv:1706.02866). Contexts are finite computads; types are ⋆ or `t →_A u`; terms are variables or `coh_{Δ, A}[σ]` with Δ a pasting context, A a type over Δ and σ a substitution; the `coh` rule has a side condition on (Δ, A) alone; there is no definitional equality.

**The Gray variant CaTT_G.** Every pasting context is a wedge Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ. Let 𝔉(Δ) be the free category on Δ enriched in strict ω-categories with the lax Gray tensor: its homs are ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), with ν, λ Steiner's functors (*Omega-categories and chain complexes*, HHA 6, 2004) and ⊗ the Ara–Maltsiniotis tensor. A term t over Δ has an image ⟦t⟧ ∈ 𝔉(Δ). The head (Δ, t → u) is accepted iff
- (operation) ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, with τ_Δ the total cell; or
- (coherence, variable form) ⟦t⟧ = ⟦u⟧ and t, u each use every variable of Δ.

Inside a hom, composition is strictly associative and unital and interchange is strict; the interchanger of cells in adjacent homs is a non-invertible generator.

**Words and laws.** Words over a pasting context are terms built from variables, identities and binary composites a ∗ₖ b along a common k-cell. For k ≥ 1 the cells a and b may have any dimensions > k; for k = 0 one of them is a 1-cell. (So CaTT_G has no composite across an object of two cells of dimension ≥ 2.) Laws:
- A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z);
- U: 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b;
- I_j (j ≥ 1): interchange of two cells glued along a j-cell, in whiskering form. Let a, b have dimensions p, q > j and be composable at j. For an *execution cut* k with j < k < min(p, q),
  (a ∗ⱼ s_k b) ∗ₖ (t_k a ∗ⱼ b) = (s_k a ∗ⱼ b) ∗ₖ (a ∗ⱼ t_k b),
  where s_k, t_k are the iterated k-dimensional source and target.

Two cuts occur in this law: the gluing cut j, which names it, and the execution cut k. The *immediate reading* imposes I_j only for k = min(p, q) − 1. The **all-cuts reading** imposes it for every k with j < k < min(p, q).

For a set J of positive cuts, **≈_J** is the smallest equivalence on terms and types that is a congruence for every constructor (arrow types, the type and the tuple of a coh) and contains
- (i) w ≈ w′ for words over a pasting context, each well typed in CaTT_G, that are equal in the free algebra satisfying exactly the laws I_j, j ∈ J (all-cuts reading);
- (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted and every well-typed σ;

and closed under substitutions that are typed in CaTT_G + ≈_J (*surface* substitutions, so the closure includes tuples typed only by conversion; ≈_J and the typing judgment are generated together). The typing condition in (i) concerns the generic words only, before substitution. With this closure it makes no difference whether (ii) is stated for all such σ or only for σ typed in CaTT_G: take (ii) at the identity tuple and substitute. CaTT_G + ≈_J adds the conversion rule "from Γ ⊢ t : A and A ≈_J B infer Γ ⊢ t : B". It is *conservative* if every CaTT_G-type over a finite context that is inhabited in CaTT_G + ≈_J is inhabited in CaTT_G.

## 2. What is known

1. **I₀** (interchange across objects) is never conservative: the directed Gray square converts to its reverse, which is empty (dimension 3).
2. **With units.** For every j ≥ 1, ≈ with U and I_j fails, at the j-fold suspension of a globe with one scalar a : 1ₓ → 1ₓ, in dimension j + 4 (Eckmann–Hilton braid; separation by a model with lists of colours and colour-preserving bijections). With A and U and no exchange the relation is conservative in every finite context and dimension. With A and no U, at most one exchange cut is conservative, and two cuts fail. All of this holds under both readings.
3. **Immediate reading, no A, U (complete).** J is conservative iff J contains no triple a < b < c = b + 1. Proof references: <https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md>.
4. **All-cuts reading, no A, U.**
   - Every J with |J| ≤ 2 is conservative.
   - Every J containing a < b < c = b + 1 fails, by inclusion from the immediate case.
   - Dimension bound (unpublished; argued, not independently checked): CaTT_G + ≈_J is conservative through dimension c₃ + 3, where c₃ is the third smallest cut of J. So a failure has dimension at least c₃ + 4. The failures of item 3 occur in dimension c + 4.
5. **Two arguments that do not decide a spaced triple** a < b < c with c > b + 1 (all-cuts reading; unpublished).
   - *The construction behind item 3.* Glue two (c+1)-globes u, v at cut a, each with two parallel top cells u₀, u₁ and v₀, v₁. Write u_b^±, v_b^± for their b-dimensional source (−) and target (+), u^±, v^± for their c-dimensional ones, L_±(z) = z ∗ₐ v_b^± and R_±(w) = u_b^± ∗ₐ w. Adjoin two (c+2)-cells X : L₋(u₀) → L₋(u₁) and Y : R₋(v₀) → R₋(v₁). The laws I_a give L₋(z) ∗_b R₊(w) = R₋(w) ∗_b L₊(z) for the faces z of u and w of v that are needed, so the rows
     (X ∗_b R₊(v⁻)) ∗_c (Y ∗_b L₊(u⁺)) and (Y ∗_b L₊(u⁻)) ∗_c (X ∗_b R₊(v⁺))
     are typed by conversion and lead to two parallel cells that the surface compares. For c = b + 1 an integer invariant separates them in CaTT_G.
   - *Why the separation does not extend.* For c > b + 1 the invariant needs X and Y never to lie in two factors composed below c. But for every l with b < l < c, the cells X ∗_b R₊(s_l v) and Y ∗_b L₊(t_l u) are composable at l.
   - *Why the same model cannot be used unchanged.* It assigns to a (c+3)-cell an integer, with correction 1 when X and Y are separated first at cut c and 0 otherwise, and has only identities above that dimension. On two (c+2)-discs glued at l, one interchange comparison can be written as an application of the I_c comparison (correction 1) or as a single coherence on the l-pair (correction 0). CaTT_G has a coherence between these two, which the model cannot interpret.
   Neither point shows that spaced triples are conservative. Details: <https://github.com/AHartNtkn/CaTTExp/blob/434392b185ab2df7962371744a39c519601f1349/notes/conjectures/outbox/semistrict-surface-gray-kernel-r2-wide.md>, §4.
6. **Raw-parallel relation.** If (i) and (ii) are restricted to words with syntactically equal types, every set of laws from A, U and the I_j with j ≥ 1 is conservative, under either reading (unpublished; rank induction with functorial single whiskers in an auxiliary theory).

## 3. Question

**Q (main).** Classify, without A or U, the conservative sets J of positive cuts over CaTT_G in every finite context and dimension, as a function of which execution cuts k are allowed in the laws I_j. The immediate reading (item 3) is one end. The all-cuts reading is the other end and the main open case: is J conservative there exactly when it contains no triple a < b < c = b + 1, or does some spaced triple a < b < c with c > b + 1 fail? Give one theorem that covers both ends, with a proof, or a counterexample with its least failing dimension. If the answer depends on the gaps between cuts, state the dependence for all J, finite or infinite.

## 4. What counts as an answer

A proof or counterexample in every finite context and every dimension, for the variable form of the coherence case. A single triple is not an answer unless it is a counterexample. Small cases only as supporting evidence.
