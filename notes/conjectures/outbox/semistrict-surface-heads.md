# Is semistrict associativity conservative under congruence for operation heads with an invertible cylinder action?

## 1. Setting

**CaTT** is Finster–Mimram's type theory for weak ω-categories (*A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv:1706.02866).
- Contexts are finite computads, written as lists of typed variables.
- Types are ⋆ or `t →_A u`.
- Terms are variables, `coh_{Δ, A}[σ]` (Δ a pasting context, A = `t →_B u` a type over Δ, σ : Γ → Δ a substitution) and, below, operation heads.
- The `coh` rule has a side condition on (Δ, A) alone.
- There is no definitional equality: types are compared syntactically, and substitution is the only operation on terms.

**The Gray variant CaTT_G.**
- Every pasting context decomposes uniquely as Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ. Let 𝔉(Δ) be the free category on Δ enriched in strict ω-categories with the lax Gray tensor, with homs ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ). Here ν, λ are as in Steiner (*Omega-categories and chain complexes*, HHA 6, 2004) and ⊗ is the Ara–Maltsiniotis tensor.
- A term t over Δ built from variables and coherences has an image ⟦t⟧ ∈ 𝔉(Δ).
- The head (Δ, t → u) is accepted iff one of:
  - (operation) ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, where τ_Δ is the total cell;
  - (coherence, variable form) ⟦t⟧ = ⟦u⟧, and t and u each use every variable of Δ.
- t and u must be head-free (they have images).
- In 𝔉, composition is strictly associative and unital, and interchange inside a hom is strict. The interchanger of cells in adjacent homs is a non-invertible generator.

**Invertibility marks.** Terms carry a judgment `t inv`:
- a declared variable may be marked `inv`;
- a coherence is `inv` when its value in 𝔉(Δ), with an inverse adjoined for each `inv` argument, has a two-sided inverse.

For `t : u → v` with `t inv` there are destructor terms t⁻ˡ, t⁻ʳ : v → u, λ_t : t⁻ˡ ; t → 1_v and ρ_t : t ; t⁻ʳ → 1_u. All four are `inv`. There are no equations.

**Operation heads.** A signature is a set of heads h, each with an arity context Γ_h and a type A_h over it. The rule is: from Δ ⊢ σ : Γ_h, conclude Δ ⊢ h[σ] : A_h[σ]. Substitution acts on arguments: h[σ][τ] = h[σ ∘ τ]. A head may declare marks on its value. Write T for CaTT_G with marks, destructors and a signature.

**Words and the relation ≈.**
- *Words* over a pasting context are terms built from variables, identities, vertical composition and whiskering.
- Two words are *raw-parallel* if their types are syntactically equal.
- Let **≈** be the smallest equivalence on raw terms and types that is stable under substitution, is a congruence for **every** term former (arrow types, coh, destructors, and every head: h[σ] ≈ h[σ′] whenever σ ≈ σ′ componentwise), and contains:
  - (i) w ≈ w′ for raw-parallel words equal in the free algebra satisfying associativity and unit laws (A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z); U: 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b);
  - (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted.
- For raw-parallel words, equality under A and U forces equal bracketing below the top cut, so (i) only reassociates top composites.

**Conversion and conservativity.** T_≈ is T plus the rule: from Γ ⊢ t : A and A ≈ B with Γ ⊢ B, conclude Γ ⊢ t : B. T_≈ is *conservative over T* if every T-type over a T-context that is inhabited in T_≈ is inhabited in T.

**Invertible cylinders.** For a context Δ, Cyl(Δ) is the context with two copies Δ⁰, Δ¹ of Δ and, for each variable x of Δ, a cell x̃ marked `inv`:
- for an object x, x̃ : x⁰ → x¹;
- for f : x → y, f̃ : f⁰ ; ỹ → x̃ ; f¹;
- for a higher cell, x̃ fills the square formed by x⁰, x¹ and the cylinder cells of its boundary, whiskered and composed by the standard coherences. This is the construction of path or cylinder types in Markakis, *Naturality for higher-dimensional path types* (arXiv:2501.11620), with all cylinder cells marked invertible.

Write ι⁰, ι¹ : Cyl(Δ) → Δ for the two end substitutions. They send a variable of Δ to its copy in Δ⁰, resp. Δ¹. A head h has an **invertible cylinder action** if there is a T-term h̃ over Cyl(Γ_h) such that:
- (C1) h̃ has the cylinder type from h[ι⁰] to h[ι¹] (for an object former, h̃ : h[ι⁰] → h[ι¹]) and is `inv`;
- (C2) on the degenerate cylinder (both ends equal, every x̃ an identity), h̃ is connected to the identity cylinder by an invertible cell.

## 2. What is known

1. **Head-free case.** For T = CaTT_G with the empty signature and full-support coherence side condition, T_≈ is conservative over T in every finite context and degree (unpublished; the proof builds a model with free top composition and strict temporal rows and returns along a span of raw globular trivial fibrations). The variable form needs the same raw model-structure input for the variable-form rule, which is believed but not written out. *Take conservativity in the head-free case, in the variable form, as a hypothesis (H0).*
2. **Opaque heads.** If no step of a T_≈ derivation is a congruence step inside a head's arguments, then (H0) gives conservativity. Abstract every maximal head subterm as a fresh variable, solve the head-free problem, and substitute back.
3. **Some hypothesis on heads is necessary.** Let h be a head with arity (x, y : ⋆, f : x → y), type ⋆, and no other rules. Over Γ₀ = (a →ᶠ b →ᵍ c →ᵏ d), take w₀ = (f;g);k and w₁ = f;(g;k), which are raw-parallel. The type h[a, d, w₀] → h[a, d, w₁] is inhabited in T_≈ by an identity and not in T. To see this, colour object terms by whether they are literally h[a, d, w₀]. Every derivable 1-cell preserves the colour, because coherence endpoints at dimension 0 are variables and pasting contexts are connected. (This is machine-checked.)
4. **A level-wise invertible cylinder action is necessary.** If T_≈ is conservative, then for all T-substitutions σ ≈ σ′ into Γ_h, every cylinder type from h[σ] to h[σ′] (with ≈-induced lower cells) is inhabited in T. Each such type is ≈ to one inhabited by an identity.
5. **The standard reduction does not apply.** "Every T-term of type A has a T-term of each ≈-equal T-type that is ≈ to it" fails once a type mentions h[σ] with σ ≈ σ′ ≠ σ. The translated terms must differ from the originals by the cylinder action. Compare Hofmann's conservativity of extensional over intensional type theory and Winterhalter–Sozeau–Tabareau, *Eliminating reflection from type theory* (CPP 2019). Those rely on uniqueness of identity proofs, which is unavailable here.
6. **Naturality of coherences.** Markakis (arXiv:2501.11620) constructs a naturality (cylinder) action for every operation of CaTT. For the Gray variant, and for invertibility of the action on invertible cylinders, the analogous statement is expected but is not published.

## 3. Questions

**Q1 (main).** Assume (H0). Let T be CaTT_G with marks, destructors and any signature in which every head has an invertible cylinder action ((C1), (C2)). Prove that T_≈ is conservative over T in every finite context and degree, or give a counterexample.

A proof that also works when heads may bind variables is preferred. Such heads bind variables in a premise, as in a representability former ∀Δ.Φ whose value is characterized by a factorization term Λ and invertible comparison cells β, η. In that case the cylinder action is required for the binder's free parameters, uniformly in the bound part.

**Q2.** If (C1)–(C2) are not enough, what is the weakest additional structure on the cylinder action that makes Q1 true? For example: composition of cylinders preserved up to invertible cells, or a full functor from the ω-category of cylinders. Give the counterexample that shows the extra structure is needed.

**Q3 (fallback, only if Q1 and Q2 are out of reach).** Settle Q1 for signatures whose heads all have object type (A_h = ⋆), with the cylinder action required to be a coherent functor on cylinders.
