# Conservativity of semistrict associativity under congruence for heads and binders with weak cylinder actions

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
- Let **≈** be the smallest equivalence on raw terms and types that is stable under well-typed substitution (Γ ⊢ σ : Δ), is a congruence for **every** term former (arrow types, coh, destructors, and every head: h[σ] ≈ h[σ′] whenever σ ≈ σ′ componentwise), and contains:
  - (i) w ≈ w′ for raw-parallel words equal in the free algebra satisfying associativity and unit laws (A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z); U: 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b);
  - (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted and every well-typed σ.
- Examples. Raw-parallel instances of (i) include rebracketing a top composite, removing a unit factor from a top composite, 1_{f ∗ₖ g} ≈ 1_f ∗ₖ 1_g, and 1ₓ ▷ (a ; b) ≈ (1ₓ ▷ a) ; (1ₓ ▷ b), where 1ₓ ▷ – is whiskering by an identity arrow and both sides equal a ; b by U. The laws (f ; g) ▷ c = f ▷ (g ▷ c) and 1ₓ ▷ c = c for a single whiskering are not raw-parallel, because the two sides have different types.

**Conversion and conservativity.** T_≈ is T plus the rule: from Γ ⊢ t : A and A ≈ B with Γ ⊢ B, conclude Γ ⊢ t : B. T_≈ is *conservative over T* if every T-type over a T-context that is inhabited in T_≈ is inhabited in T.

**Invertible cylinders.** For a context Δ, Cyl(Δ) is the context with two copies Δ⁰, Δ¹ of Δ and, for each variable x of Δ, a cell x̃ marked `inv`:
- for an object x, x̃ : x⁰ → x¹;
- for f : x → y, f̃ : f⁰ ; ỹ → x̃ ; f¹;
- for a higher cell, x̃ fills the square formed by x⁰, x¹ and the cylinder cells of its boundary, whiskered and composed by the standard coherences. This is the construction of path or cylinder types in Markakis, *Naturality for higher-dimensional path types* (arXiv:2501.11620), with all cylinder cells marked invertible.

Write ι⁰, ι¹ : Cyl(Δ) → Δ for the two end substitutions (each variable of Δ goes to its copy in Δ⁰, resp. Δ¹).

**Weak reflexivity.** For every context Δ there is a substitution ρ_Δ : Δ → Cyl(Δ), the reflexivity cylinder. It sends x⁰ and x¹ to x, and x̃ to the canonical invertible comparison of its type. For f : x → y this is the unitor comparison f ; 1_y → 1_x ; f, and at higher variables it is the coherence fitting the square (Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types*, arXiv:2501.11620). It is not an all-identity tuple: 1_f does not have the type f ; 1_y → 1_x ; f, and T has no conversion. For head-free Δ, ρ_Δ is built from coherences. When a type in Δ mentions a head g, the component of ρ_Δ there uses g's (C2′) cell below. So ρ is defined by recursion along the signature (heads in formation order), using the (C2′) cells of earlier heads.

**Actions.** A head h has a **weak invertible cylinder action** if there is a T-term h̃ over Cyl(Γ_h) such that
- (C1) h̃ has the cylinder type from h[ι⁰] to h[ι¹] (for an object former, h̃ : h[ι⁰] → h[ι¹]) and is `inv`;
- (C2′) h̃[ρ_{Γ_h}] is joined to the reflexivity cylinder of h at the identity (the component of ρ at the type A_h, applied to h) by an invertible cell of the next dimension.

The term h̃ may use other heads. A signature is **closed under actions** if every head, including those used in the actions, has a weak invertible cylinder action.

**Binders.** A binding head takes, besides its free parameters, a body: a term or type over an extended context Γ, Ξ (for example a representability former ∀Ξ.Φ with factorization Λ and invertible comparisons β, η). Congruence includes bodies: if Φ ≈ Φ′ over Γ, Ξ then B(Φ) ≈ B(Φ′). A binder has a **body action** if for each invertible cylinder between bodies over Γ, Ξ (an invertible cell, or a cylinder over Cyl(Ξ)) there is an invertible cylinder between the binder applications, satisfying (C1)–(C2′) in the body variable.

## 2. What is known

1. **Head-free case (H0).** For CaTT_G **without marks, destructors or heads**, T_≈ is conservative over T in every finite context and degree, in the variable form (unpublished; rank induction with strict temporal rows, returned along a span of raw globular trivial fibrations). The same holds for the wide relation, in which clause (i) applies to all words equal in the free A,U-algebra, not only raw-parallel ones. Nothing is known for marks and destructors: congruence under t⁻ˡ, t⁻ʳ, λ_t, ρ_t is itself an instance of Q1, with the destructors as heads. *Q1 below takes (H0) only for that bare kernel and treats the destructors as part of the signature.*
2. **Opaque heads.** If no step of a T_≈ derivation is a congruence step inside a head's arguments or a binder's body, (H0) gives conservativity by abstracting head subterms as variables.
3. **Generic heads fail.** A head h with arity (x, y : ⋆, f : x → y), type ⋆ and no other rules: over a → b → c → d, the type h[a, d, (f;g);k] → h[a, d, f;(g;k)] is inhabited in T_≈ and not in T. Object terms are coloured by whether they are literally the first application, and every derivable 1-cell preserves the colour (machine-checked).
4. **A level-wise invertible cylinder action at ≈-related arguments is necessary** for conservativity.
5. **Literal reflexivity is degenerate.** If (C2′) is replaced by "on the all-identity degenerate cylinder, h̃ is joined to the identity", that tuple types only when Γ_h has object parameters only, and if every head other than the destructors is of this kind, conservativity follows, by rigidity of object trees, from conservativity for the kernel with marks and destructors only (which is not known, see item 1).
6. **Dimension-raising lemma (signatures without binders).** In this item "head" means a head other than a destructor; the weight argument covers the destructors directly, so they do not supply the head of higher dimension. In a signature without binders: if the actions used on the output boundary of h do not use h, a C1 action of a head of nonempty arity and output dimension m needs a head of nonempty arity and output dimension > m (an invariant weight counting occurrences of h[ι⁰]). So a signature closed under actions, in which the actions are fixed in an earlier part of the signature, has heads of unbounded dimension or only nullary heads. If every head has object type, every head is nullary. The weight argument excludes every non-nullary former of output dimension m + 1, and a binder can be such a former. So with binders the lemma holds only if binders are counted as formers of nonempty arity.
7. **Free-parameter actions do not suffice for binders.** An object-valued binder whose body is a closed term over the line a → b → c → d (no free parameters, so its free-parameter action is trivially the identity, with all higher coherence) is a counterexample. The bodies (f;g);k and f;(g;k) give a surface arrow and no kernel arrow, by the colouring of item 3.

## 3. Questions

**Q1 (main).** Assume (H0) for the bare kernel. Let T be CaTT_G with marks and a signature, containing the destructors as heads, of heads and binders that is closed under weak invertible cylinder actions ((C1), (C2′)), with every binder also having a body action. Prove that T_≈, with ≈ a congruence for every former including binder bodies, is conservative over T in every finite context and degree. Or give a counterexample satisfying these hypotheses.

**Q2.** If the hypotheses of Q1 are not enough, give the weakest additional coherence on the actions (for example, preservation of composition of cylinders up to invertible cells, or a full coherent functor on the ω-category of cylinders) that makes Q1 true, with a counterexample showing that it is needed.

**Q3.** Does the answer change for the wide relation of item 1, in place of the raw-parallel one?

## 4. What counts as an answer

A proof or counterexample covering every finite context, degree and signature satisfying the hypotheses. A result only for bounded signatures or object-valued heads is not an answer by item 6.
