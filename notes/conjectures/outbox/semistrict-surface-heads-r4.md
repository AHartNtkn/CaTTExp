# Conservativity of semistrict associativity for representability, descent and sub-object formers over a Gray kernel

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
- Let **≈** be the smallest equivalence on raw terms and types that is stable under well-typed substitution (Γ ⊢ σ : Δ), is a congruence for **every** term former (arrow types, coh, destructors, and every head: h[σ] ≈ h[σ′] whenever σ ≈ σ′ componentwise), and contains:
  - (i) w ≈ w′ for words, each well typed in T itself (not only by conversion), equal in the free algebra satisfying associativity, unit and whisker-distribution laws (A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z); U: 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b; D₀: f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b) for k ≥ 1, and its mirror image);
  - (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted and every well-typed σ.

**Conversion and conservativity.** T_≈ is T plus the rule: from Γ ⊢ t : A and A ≈ B with Γ ⊢ B, conclude Γ ⊢ t : B. T_≈ is *conservative over T* if every T-type over a T-context that is inhabited in T_≈ is inhabited in T.

**Invertible cylinders.** For a context Δ, Cyl(Δ) is the context with two copies Δ⁰, Δ¹ of Δ and, for each variable x of Δ, a cell x̃ marked `inv`:
- for an object x, x̃ : x⁰ → x¹;
- for f : x → y, f̃ : f⁰ ; ỹ → x̃ ; f¹;
- for a higher cell, x̃ fills the square formed by x⁰, x¹ and the cylinder cells of its boundary, whiskered and composed by the standard coherences. This is the construction of path or cylinder types in Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types* (arXiv:2501.11620), with all cylinder cells marked invertible.

Write ι⁰, ι¹ : Cyl(Δ) → Δ for the two end substitutions (each variable of Δ goes to its copy in Δ⁰, resp. Δ¹).

**Weak reflexivity.** For every context Δ there is a substitution ρ_Δ : Δ → Cyl(Δ), the reflexivity cylinder. It sends x⁰ and x¹ to x, and x̃ to the canonical invertible comparison of its type. For f : x → y this is the unitor comparison f ; 1_y → 1_x ; f, and at higher variables it is the coherence fitting the square (Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types*, arXiv:2501.11620). It is not an all-identity tuple: 1_f does not have the type f ; 1_y → 1_x ; f, and T has no conversion. For head-free Δ, ρ_Δ is built from coherences. When a type in Δ mentions a head g, the component of ρ_Δ there uses g's (C2′) cell below. So ρ is defined by recursion along the signature (heads in formation order), using the (C2′) cells of earlier heads.

**Actions.** A head h has a **weak invertible cylinder action** if there is a T-term h̃ over Cyl(Γ_h) such that
- (C1) h̃ has the cylinder type from h[ι⁰] to h[ι¹] (for an object former, h̃ : h[ι⁰] → h[ι¹]) and is `inv`;
- (C2′) h̃[ρ_{Γ_h}] is joined to the reflexivity cylinder of h at the identity (the component of ρ at the type A_h, applied to h) by an invertible cell of the next dimension.

The term h̃ may use other heads. A signature is **closed under actions** if every head, including those used in the actions, has a weak invertible cylinder action.

**Composition of cylinders.** Cylinders compose: for invertible cylinders C : Γ → Cyl(Δ) from σ⁰ to σ¹ and C′ from σ¹ to σ², the composite C ∗ C′ from σ⁰ to σ² is built componentwise from the cylinder cells by the standard coherences (for an object, x̃ ; x̃′; for f, the pasting of the two squares; and so on upwards). Body changes compose in the same way: a cylinder between bodies Φ ⇒ Φ′ and one between Φ′ ⇒ Φ″ give one Φ ⇒ Φ″.

**Coherent actions.** A head h, or a binder with its body action, has a **coherent invertible cylinder action** if it assigns to every cylinder C on its arguments (and on its body) an action h̃[C] satisfying (C1), (C2′) and, in addition:
- (C3) for composable C, C′ there is an `inv` cell h̃[C] ∗ h̃[C′] ⇒ h̃[C ∗ C′] (the composition comparison);
- (C4) the action extends to cells between cylinders: if C and C′ have the same ends and Θ : C ⇒ C′ is an `inv` cell between them (componentwise, in the evident sense), there is an `inv` cell h̃[Θ] : h̃[C] ⇒ h̃[C′], and likewise for `inv` cells between such cells, in every dimension;
- (C5) the cells of (C2′), (C3) and (C4) satisfy the associativity, unit and naturality coherences of a weak functor, and every coherence between them in every higher dimension is witnessed by an `inv` cell.

In short: the action is a coherent functor from the weak ω-groupoid of invertible cylinders on the arity, bodies included, to the cylinders on the output. Two conventions apply.
- *Boundaries.* If the output type A_h mentions other heads, the two sides of (C2′), (C3) and (C4) have boundaries that agree only up to the corresponding cells of those heads. The displayed cell is then taken after pasting with those cells, by recursion along the signature. Only for an object former are the two sides parallel as they stand.
- *Substitution.* All the data commute with substitution in the ambient context: h̃[C][τ] = h̃[C[τ]], and the same for the cells of (C2′)–(C5). For a head without a body this is automatic when the data are given by terms over the generic contexts.

The requirement is uniform: it is one law stated for every head of every signature, not a choice of diagrams for one presentation.

**Binders.** A binding head takes, besides its free parameters, a body: a term or type over an extended context Γ, Ξ. Congruence includes bodies: if Φ ≈ Φ′ over Γ, Ξ then B(Φ) ≈ B(Φ′). A binder has a **body action** if for each invertible cylinder between bodies there is an invertible cylinder between the binder applications, satisfying (C1)–(C2′) in the body variable. A binder's **result types** are the types of its conclusions, and its **bound telescope** is Ξ.
- It has **template** result types if each one is a fixed expression in its parameters and a generic body, so the body enters only by substitution.
- It has **computed** result types if a result type or the bound telescope is produced from a parameter, such as a diagram context, by a recursion on that parameter's syntax.

## 2. The signature

The signature 𝒦 below is the one whose conservativity is asked about. The kernel's object-level judgments are read in CaTT_G as follows:
- objects are 0-cells of an ambient context;
- maps are 1-cells;
- the cells of an object's hom are higher cells;
- ⊤ is a fixed object.

Every former below comes with all of its rules on cells of every dimension. In each case the universal property is stated by cells and holds up to a contractible space of choices. Every comparison cell is `inv`.

**(DES) Destructors** of §1: t⁻ˡ, t⁻ʳ, λ_t, ρ_t for `inv` cells t. Their types are templates.

**(Cone) Specified cones.** For a finite context Θ and a fresh object c, Cone(Θ; c) consists of Θ, then c, then for each variable t of Θ, in order, a variable p_t:
- p_x : c → x for an object x;
- p_t : p_{τt} → p_{σt} ∗_{m−1} (p_{σ²t} ∗_{m−2} ( … (p_{σᵐt} ∗₀ t))) for t of dimension m ≥ 1.

Boundary terms of Θ may be coherences. p extends to terms by the recursion
- P(x) := p_x;
- P(coh_{Q,B}[γ]) := Π(Q, B)[Cone(γ)].

Here Cone(γ) sends q ↦ γ(q), c ↦ c and p_q ↦ P(γ(q)). The term Π(Q, B) is a **chosen** cell of Cone(Q; c) from P(τc₀) to the corresponding whiskered composite, for c₀ = coh_{Q,B}[id]. It is built from coherences by relative coherence on the join context Cone(Q; c): any two parallel terms with equal image in the free strict ω-category on a finite strong-Steiner context are joined by an invertible term built from coherences.
- For Steiner Θ the free strict ω-category on Cone(Θ; c) is the Ara–Maltsiniotis join c ⋆ Θ (*Joins of ω-categories*, Ara–Maltsiniotis, arXiv:1607.00668).
- The **transfor shapes** Tr_n(Θ; c) iterate the cylinder of the cone in the projection direction, with fillers chosen in the same way.

This is a **computed** shape: the cones over (f ; g) ; k and over f ; (g ; k) use different chosen fillers Π.

**(BREP) Representability with a bound context.** The parameters are:
- a context Γ;
- a **positive** context Δ over Γ, with a distinguished object variable X, in which X occurs in the target of each operation only under X, ⊤, homs Hom_X(x, y), cotensors by objects not mentioning X, and finite limits of these; in sources it occurs under finite limits, colimits and tensors by fixed objects, and nowhere contravariantly;
- a **cone target** Φ = (Θ, θ), a finite diagram context Θ with a substitution θ into Θ over Γ, Δ satisfying the same target condition.

Write Φ(W) := Cone(Θ; W)[θ]. The rules are:
```
(form)   ∀Δ.Φ : ⋆                                      (Δ bound)
(leg)    σ : Δ[A/X]               ⟹  π_σ : Φ(∀Δ.Φ)[A/X, σ]
(cone)   h : σ → τ strong model morphism  ⟹  inv  Φ(h)·π_σ ≅ π_τ
(intro)  Γ, Δ ⊢ c : Φ(W),  W not mentioning Δ   ⟹  Λ_Δ c : W → ∀Δ.Φ   (Δ bound)
(β)      inv  π_σ ∘ Λ_Δ c ≅ c[A/X, σ]
(η)      inv  Λ_Δ(π_{X,Δ} ∘ f) ≅ f
(higher) Λ on cells, with W ⊗ Dᵏ for W, and coherence of all of these at every level
```
The result type of the leg and the premise of intro are **computed** from Θ through Cone. Instances:
- empty Δ gives finite (lax, weighted) limits lim_Θ[θ] with their universal cone;
- Φ = X gives initial models μΔ (INIT), with recursor rec_σ := π_σ, and the uniqueness of model morphisms out of μΔ derived from (cone), (β) and (η).

**(FULL) Full sub-objects.** The parameters are an object L, a body c(x) over a point variable x : ⊤ → L, and a list of marks ms. The result is Full(L; x. c ms) : ⋆ with ι : Full → L. The rules are:
- a factorization ⟨h⟩ of any h : W → L whose points satisfy the marks, with `inv` cells ι ∘ ⟨h⟩ ⇒ h and ⟨ι ∘ f⟩ ⇒ f;
- full on cells at every level;
- FULL-mark: c(p) ms for a point p written as a composite ending in ι, in any bracketing.

Its result types are **templates**.

**(SUB) Wide sub-objects.** For an object L and a set S of levels, Sub(L; S) keeps the cells invertible at the levels in S. Its rules are a factorization, ι, `inv` cells, and a mark rule read on whiskers α ▹ ι. Its result types are **templates**. The case S = all levels is the groupoid core.

**(DESC) Descent.** The parameters are a finite context Γ with a marking μ of some positive-dimensional variables, and a diagram γ over Γ. The context **Desc^μ(Γ; γ)** is computed from Γ in four steps:
1. Take the Gray cylinder Γ ⊗ D¹. Its cells over a coherence of Γ are chosen templates on Q ⊗ D¹ for the coherence's pasting context Q. The construction is literally functorial in substitutions.
2. Substitute γ at the end Γ × {1}.
3. Mark `inv` every transversal cell over a positive-dimensional variable.
4. Add, for each object x, the cocartesian structure of the transversal map p_x : E_x → γ(x). For each marked arrow f : x → y, mark `inv` the comparison E_x → γ(x) ×_{γ(y)} E_y.

The heads lift along restriction R_μ from fibrations over the partially lax colimit S of γ:
- glue(e) : ⋆ with gp(e) : glue(e) → S and an `inv` cell R_μ(glue(e)) ≅ e;
- for each lift θ : R_μ u → R_μ u′, which must be cocartesian when μ leaves a variable unmarked, a cell v : u → u′ over S with an `inv` cell R_μ v ≅ θ.

Desc^μ is a **computed** shape.

All of these formers have coherent invertible cylinder actions. The actions are given by their universal properties, so they are unique up to contractible choice. For BREP the action on a change of parameters is Λ of the transported cone.

## 3. What is known

1. **Head-free case (H0).** For CaTT_G without marks, destructors or heads, T_≈ is conservative over T in every finite context and degree, for the relation ≈ above (unpublished).
2. **Opaque heads.** If no step of a T_≈ derivation is a congruence step inside a head's arguments or a binder's body, (H0) gives conservativity by abstracting head subterms as variables.
3. **Generic heads fail.** A head h with arity (x, y : ⋆, f : x → y), type ⋆ and no other rules gives an inhabited T_≈ type h[a, d, (f;g);k] → h[a, d, f;(g;k)] with no T inhabitant.
4. **Coherent actions do not suffice for binders that compute their result type from the syntax of the body.** Text: <https://github.com/AHartNtkn/CaTTExp/blob/acf04828e4d8d4fff888467b7680272d6df75fd8/notes/conjectures/answered/semistrict-surface-heads-r3-2026-12-22.md#researcher-response-filed-2026-12-22>.
   - There is a dimension-0 counterexample, for both relations, with contractible, substitution-stable actions.
   - The binder's result type distinguishes the bodies u_i ; P_{i,j} ; u_j⁻ˡ and u_i ; u_j⁻ˡ, where P_{i,j} is an action comparison.
5. **A sufficient criterion (same text, §6).** Use labels, a congruence on raw expressions preserved by substitution. Conservativity holds under the following conditions:
   - (1) the labels contain ≈ and identify pure expressions on a pasting context with equal 𝔉-image;
   - (2) equally labelled parameters and bodies give equally labelled bound telescopes and result types, with the same marks;
   - (2′) side conditions of the rules depend only on labels, or are preserved by the translation;
   - (3) any two literally parallel raw terms of equal label are joined by a marked raw comparison of identity label.

   Conversely, (3) follows from conservativity given (1), (2) and (2′).
6. **For 𝒦 (unpublished sketches).**
   - Conditions (1), (2) and (2′) hold for DES, FULL, SUB and BREP at a fixed bound context.
   - For Cone the labels must identify Π(Q, B)-instances of equal Gray image. Read in strict ω-categories, the image of P(t) is the join cell c ⋆ ⟦t⟧, so it is determined by ⟦t⟧.
   - In the Gray kernel, (3) forbids labels coarser than Gray images, because the interchanger is not invertible. Whether the Gray image of Π(Q, B) is fixed by its boundary is not known.
   - Transport of cones along invertible cylinders is coherently functorial, and so are the BREP actions, for every finite diagram.

## 4. Questions

**Q1 (main).** Let T be CaTT_G with marks and the signature 𝒦 of §2, with all rules of every former at every dimension. Is T_≈ conservative over T, for the wide relation with A, U and D₀, closed under all formers including binder bodies, in every finite context and degree? Equivalently, is there a labelling satisfying (1), (2), (2′) and (3) of item 5? Prove it, or give a counterexample inside 𝒦 with its least failing dimension.

**Q2.** If Q1 holds, does the proof extend to the largest class of formers it uses? State that class explicitly: which property of a computed shape (as for Cone, Tr_n and Desc^μ) and of an action (as given by a universal property) the proof needs. If Q1 fails, which former of 𝒦 does the counterexample use, and which restriction of that former restores conservativity?

## 5. What counts as an answer

A proof or counterexample covering every finite context and degree for the signature 𝒦 as stated. A counterexample must use only the formers of §2 with their stated rules. A binder that inspects the syntax of its body, as in item 4, is not allowed.
