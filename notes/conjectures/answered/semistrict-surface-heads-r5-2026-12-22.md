# Conservativity of semistrict associativity for representability, descent and sub-object formers over a Gray kernel (round 5)

*Prompt as sent (outbox at [221891d4c1ccb5682d20c947e643c28cef8a1b46](https://github.com/AHartNtkn/CaTTExp/blob/221891d4c1ccb5682d20c947e643c28cef8a1b46/notes/conjectures/outbox/semistrict-surface-heads-r5.md)), followed by the correction sent after it, the researcher response, and the verification. Companion checks: `semistrict-surface-heads-r5-2026-12-22.ktt` and `semistrict-surface-heads-r5-2026-12-22-check.py` (the response refers to them under their outbox names `semistrict-surface-heads-r5.ktt` and `semistrict-surface-heads-r5-check.py`).*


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

For `t : u → v` with `t inv` there are destructor terms t⁻ˡ, t⁻ʳ : v → u, λ_t : t⁻ˡ ; t → 1_v and ρ_t : t ; t⁻ʳ → 1_u. All four are `inv`. There are no equations. The judgment `inv` is read off the syntax. A cell that has an inverse up to invertible cells need not be `inv`.

*Evidence.* A term t : u → v has **evidence** for `inv` if it is `inv`, or if there are terms s, s′ : v → u and cells s ; t → 1_v and t ; s′ → 1_u that again have evidence, or if t = coh_{Δ, A}[σ] would be `inv` by the coherence clause once the entries of σ that have evidence are marked. Evidence is a finite tree of such data. An `inv` premise of the rules (Λ on cells), (FULL), (SUB) and (DESC) of §2 may be met by evidence. The destructors apply to `inv` terms only.

**Operation heads.** A signature is a set of heads h, each with an arity context Γ_h and a type A_h over it. The rule is: from Δ ⊢ σ : Γ_h, conclude Δ ⊢ h[σ] : A_h[σ]. Substitution acts on arguments: h[σ][τ] = h[σ ∘ τ]. A head may declare marks on its value. Write T for CaTT_G with marks, destructors and a signature.

**Words and the relation ≈.**
- *Words* over a pasting context are terms built from variables, identities, vertical composition and whiskering.
- Let **≈** be the smallest equivalence on raw terms and types that is stable under well-typed substitution (Γ ⊢ σ : Δ), is a congruence for **every** term former (arrow types, coh, destructors, and every head: h[σ] ≈ h[σ′] whenever σ ≈ σ′ componentwise), and contains:
  - (i) w ≈ w′ for words, each well typed in T itself (not only by conversion), equal in the free algebra satisfying associativity, unit and whisker-distribution laws (A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z); U: 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b; D₀: f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b) for a 1-cell f and k ≥ 1, and its mirror image);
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

The signature 𝒦 below is the one whose conservativity is asked about. It is read in CaTT_G as follows:
- objects are 0-cells, and object variables are variables of type ⋆;
- maps are 1-cells, and a k-cell between maps is a (k+1)-cell;
- ⊤ is the limit of the empty diagram, by (BREP) below;
- there is no tensor product of objects in 𝒦.

**(DES) Destructors** of §1: t⁻ˡ, t⁻ʳ, λ_t, ρ_t for `inv` cells t. Their types are templates.

**(Cone) Specified cones.** For a finite context Θ and a fresh object c, Cone(Θ; c) consists of Θ, then c, then for each variable t of Θ, in order, a variable p_t:
- p_x : c → x for an object x;
- p_t : p_{τt} → p_{σt} ∗_{m−1} (p_{σ²t} ∗_{m−2} ( … (p_{σᵐt} ∗₀ t))) for t of dimension m ≥ 1, where σ and τ are source and target.

Variables of Θ may be marked `inv`, and then p_t is marked too. The boundary terms of Θ are built from variables and coherences only. (A substitution θ into Θ may use every former.) p extends to terms by the recursion
- P(x) := p_x;
- P(coh_{Q,B}[γ]) := Π(Q, B)[Cone(γ)].

Here Cone(γ) sends q ↦ γ(q), c ↦ c and p_q ↦ P(γ(q)). The term Π(Q, B) is **chosen once** for each accepted (Q, B). It is a term of Cone(Q; c) built from coherences, with source P(τc₀) and target the whiskered composite above at c₀ = coh_{Q,B}[id].
- Let 𝔉(Cone(Q; c)) be the free category enriched in strict ω-categories with the Gray tensor on Cone(Q; c). The image of Π(Q, B) there is prescribed: it is the component at ⟦c₀⟧ of the generic lax cone.
- Such a term exists, because on Cone(Q; c), for Q a pasting context, every cell of 𝔉 between images of terms is the image of a term with that boundary (unpublished).
- Two terms with the same boundary and the same image in 𝔉 are joined by an `inv` coherence. Equality of images in the free *strict* ω-category does not suffice, because the interchanger is not invertible.

The **transfor shapes** Tr_n(Θ; c), for n ≥ 0, are the contexts of n-dimensional transfors between cones. Tr₀ is Cone. Tr_n has Θ, c, and for each variable t of Θ and each cell l of Dⁿ a variable over the pair (l, t). Its type is the boundary of the corresponding generator of Dⁿ ⊗ (c ⋆ Θ), relative to Θ and c. Its values at coherences are again chosen terms with prescribed image in 𝔉.

Cone and Tr_n are **computed** shapes: the cones over (f ; g) ; k and over f ; (g ; k) use different chosen terms Π.

**(BREP) Representability with a bound context.** The parameters are as follows.
- A context Γ.
- A **positive** context Δ over Γ, with finitely many distinguished object variables X₁, …, X_m, all of type ⋆ with no map to a fixed object declared. Call an object over Γ *fixed*. Two classes of objects over Γ, Δ are used, and in both nothing is contravariant in the X_i:
  - *limit-type* objects are built from fixed objects and the X_i by finite limits (lax, partially lax and weighted), homs Hom_F(x, y) at points x, y : ⊤ → F, and cotensors and lax cotensors [K, F] by fixed objects K. A limit-type object is *pure* if the only fixed object used in it is ⊤, apart from the exponents K;
  - *source-type* objects are built in the same way, and also with finite colimits.

  The other entries of Δ are as follows.
  - *Operations* d : S → T, with S source-type and T **pure**.
  - *Cell variables* r : u ⇒ v, for u, v parallel composites S → T (or parallel cells between such) of earlier operations and structure maps, with S source-type and T **pure**.
  - Any cell variable may be marked `inv`. An operation may be marked `inv` only if its source S is a **pure** limit-type object too.

  With these conditions, X_i := ⊤ for all i is a model of Δ, marks included. Each of them is needed:
  - an `inv` operation d : A → X with a fixed source A, together with a point p : ⊤ → X, would join any two points of A by an `inv` cell;
  - an operation a : X → B into a fixed object, with d : X → Y `inv` and p : ⊤ → Y, would give a point of B for every B;
  - a cell between the two copies of a point p : ⊤ → X in X ⊔ X would leave Δ without models.

  Homs, cotensors and colimits here are the instances of (BREP) itself listed below.
- A **cone target** Φ = (Θ, θ): a finite diagram context Θ with a substitution θ into Θ over Γ, Δ, whose objects are limit-type (not necessarily pure).

Write Φ(W) := Cone(Θ; W)[θ]. The rules are:
```
(form)   ∀Δ.Φ : ⋆                                      (Δ bound)
(leg)    σ : Δ[A/X]               ⟹  π_σ : Φ(∀Δ.Φ)[A/X, σ]
(cone)   h : σ → τ strong model morphism  ⟹  inv  Φ(h)·π_σ ≅ π_τ
(intro)  Γ, Δ ⊢ c : Φ(W),  W an object over Γ alone   ⟹   Λ_Δ c : W → ∀Δ.Φ   (Δ bound)
(β)      inv  π_σ ∘ Λ_Δ c ≅ c[A/X, σ]
(η)      f : W → ∀Δ.Φ             ⟹  inv  Λ_Δ(π_gen ∘ f) ≅ f       (gen the generic model)
(mark)   each operation and cell of the generic model on the objects ∀Δ.X_i carries its mark in Δ
```
A *strong model morphism* is a map of carriers with an `inv` cell for each variable of Δ.

The rules hold at every dimension k ≥ 1 as follows.
- *Λ on cells.* Let u, u′ be parallel (k−1)-cells between maps W → ∀Δ.Φ, and let c be a k-transfor over Γ, Δ from the cone of u to the cone of u′, given in the shape Tr_k(Θ; W)[θ]. Then Λc : u → u′ is a k-cell, with an `inv` comparison between its composite with π_gen and c. If every top component of c is `inv`, then Λc is `inv`.
- *β and η on cells.* These are the `inv` cylinders over β and η on the boundary.
- *Coherence.* Λ is natural in W. The (cone) cells are given for cells between model morphisms as well. They respect composites and identities of model morphisms. Each of these statements is witnessed by `inv` cells in every dimension.

The result type of (leg) and the premise of (intro) are **computed** from Θ through Cone. Instances:
- empty Δ gives finite lax, partially lax and weighted limits lim_Θ[θ] with their universal cone, and so ⊤, products, homs and cotensors;
- Φ = X_i gives initial models μΔ, with recursor rec_σ := π_σ, and so finite lax and partially lax colimits, as initial cocones.

**(FULL) Full sub-objects.** The parameters are an object L and a cell c(x) over Γ and one point variable x : ⊤ → L. The rules are:
- Full(L; x. c) : ⋆ with ι : Full(L; x. c) → L;
- if p : ⊤ → L is written as a composite whose last factor is ι, in some bracketing, then c(p) is `inv`. Here an identity last factor is skipped: if u ends in ι, so does u ; 1_L;
- if h : W → L and c(w ; h) is `inv` over Γ, w : ⊤ → W, then there is ⟨h⟩ : W → Full(L; x. c) with an `inv` cell ι ∘ ⟨h⟩ ⇒ h;
- for f : W → Full(L; x. c), an `inv` cell ⟨ι ∘ f⟩ ⇒ f;
- for every k ≥ 1, every k-cell α between maps W → L whose boundary maps satisfy the premise lifts to a k-cell ⟨α⟩ between the maps ⟨–⟩, with `inv` comparisons. If α is `inv`, then ⟨α⟩ is `inv`.

Its result types are **templates**.

**(SUB) Wide sub-objects.** The parameters are an object L and a finite or cofinite set S of levels ≥ 1. The rules are:
- Sub(L; S) : ⋆ with ι : Sub(L; S) → L;
- if α is a cell at a level in S into Sub(L; S), then α ▹ ι is `inv`. More generally, if α is a cell at a level in S into any object Y, then α ▹ v is `inv` for any composite v : Y → L whose last factor is ι, in any bracketing and with identity last factors skipped as for FULL. For levels below the cofinite part of S, α must have domain ⊤. In the cofinite part α itself is `inv`;
- if h : W → L and h ∘ α is `inv` for the generic cell α of W at each level in S (with domain ⊤ below the cofinite part; in the cofinite part only its first level is asked for, with an arbitrary domain), then there is ⟨h⟩ : W → Sub(L; S) with an `inv` cell ι ∘ ⟨h⟩ ⇒ h;
- for f : W → Sub(L; S), an `inv` cell ⟨ι ∘ f⟩ ⇒ f;
- for k ≥ 1, a k-cell β between maps W → L lifts to a k-cell ⟨β⟩ between the maps ⟨–⟩, with `inv` comparisons, if its boundary maps satisfy the premise and either
  - β satisfies the premise at W ⊗ Dᵏ in place of W. That is, for the generic j-cell a of W with j ≥ 0 (a = w : ⊤ → W at j = 0), the component of β at a, a cell of level j + k, is `inv` whenever j + k ∈ S, and the same holds for the faces of β; or
  - β is `inv`. In that case ⟨β⟩ is `inv`.

Its result types are **templates**. The case of all levels is the groupoid core. An object C is *k-groupoidal* when it is given with a map s : C → Sub(C; {k, k+1, …}) and an `inv` cell ι ∘ s ⇒ 1_C. If C is k-groupoidal, every cell into C of level ≥ k is `inv`.

**(DESC) Descent.** A *cocartesian fibration* p : E → S is meant in the sense of Gepner–Heine (*Fibrations*, arXiv:2607.18418, Definitions 3.2.3–3.2.9). It is given by cells over the limits above:
- a left adjoint to the comparison from the pseudo cotensor [D¹, E] to the pseudo comma of p. Its unit is `inv`. Its counit is a pseudo transformation (its naturality cells are `inv`) with pseudo squares as components. The counit itself need not be `inv`;
- the dual data (a cartesian fibration) on the hom maps Hom_E(x, y) → Hom_S(px, py) over T, for all generalised elements x, y : T → E, where Hom_E(x, y) := T ×_{E × E} [D¹, E] is the fibred hom; and so on at every level;
- whiskering preserves these lifts.

Write Fib(S) for these data, with their k-cells read componentwise.

The parameters of descent are a finite context Γ, with boundary terms built from variables and coherences, a marking μ of some positive-dimensional variables, and a diagram γ over Γ. Let S be the partially lax colimit of γ, lax along the unmarked variables. The context **Desc^μ(Γ; γ)** is computed from Γ in five steps:
1. Take the Gray cylinder Γ ⊗ D¹. Its cells over a coherence of Γ are chosen terms on Q ⊗ D¹, for the coherence's pasting context Q, with prescribed image in 𝔉. The construction commutes literally with substitution.
2. Substitute γ at the end Γ × {1}.
3. Mark `inv` every transversal cell over a positive-dimensional variable.
4. Add, for each object x, the cocartesian structure of the transversal map p_x : E_x → γ(x). For each marked arrow f : x → y, mark `inv` the comparison E_x → γ(x) ×_{γ(y)} E_y.
5. For each marked variable v : w ⇒ w′ of Γ of dimension d ≥ 2, the descent datum includes a cell E_v : E_w ⇒ E_{w′} over γ(v), and its comparison is marked `inv`. The comparison is the vertical cell κ_v obtained by factoring E_v through the cocartesian (distinguished) lift of γ(v). At d = 2, for v = α : f ⇒ g, it is κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g over γ(x), where Ē_f : E_x → γ(f)*E_y and γ(α)_! is transport along γ(α). At d ≥ 3 it is defined in the same way from the comparisons of its boundary, and the transport alternates between source and target by the parity of d (target at odd d). Over unmarked variables of any dimension, the cells E_v are arbitrary cells over γ(v). In particular, the maps over unmarked 1-cells need not preserve cocartesian edges. A morphism of descent data (a higher cell, as used for gluing maps) has `inv` components at every marked variable, at the 1-cell comparisons and at every κ_v.

Restriction along the colimit's legs is a substitution R_μ from Fib(S) to Desc^μ(Γ; γ). The rules are:
- for e : Desc^μ(Γ; γ), an object glue(e) with gp(e) : glue(e) → S in Fib(S), and an `inv` cell R_μ(gp(e)) ≅ e;
- for parallel k-cells u, u′ of Fib(S), k ≥ 0, and θ : R_μ u → R_μ u′, a cell v : u → u′ over S with an `inv` cell R_μ v ≅ θ. Here θ is a morphism of descent data in the sense above: at every μ, θ's comparison cells along the marked variables are `inv`, in every dimension, including its components at the κ_v. If μ leaves a variable unmarked, θ must also be cocartesian, at every level. As a map, it preserves the lifts of arrows and of the hom maps at every level. As a higher cell, it has an `inv` mixed cell at each of these lifts. Its comparison cells along unmarked variables are `inv`;
- if θ is `inv`, then v is `inv`, at every μ;
- if θ is cocartesian, the components of v on the cocartesian structure (its mates) are `inv`;
- if μ marks every positive-dimensional variable, the comparison colim_Γ[E] → glue(e) is `inv`.

Desc^μ is a **computed** shape.

## 3. What is known

1. **Head-free case (H0).** For CaTT_G without marks, destructors or heads, T_≈ is conservative over T in every finite context and degree, for the relation ≈ above (unpublished).
2. **Opaque heads.** If no step of a T_≈ derivation is a congruence step inside a head's arguments or a binder's body, (H0) gives conservativity by abstracting head subterms as variables.
3. **Generic heads fail.** A head h with arity (x, y : ⋆, f : x → y), type ⋆ and no other rules gives an inhabited T_≈ type h[a, d, (f;g);k] → h[a, d, f;(g;k)] with no T inhabitant.
4. **Coherent actions do not suffice for arbitrary computed result types** (unpublished).
   - Take an object-valued binder B(a; t) with body a loop t on a bound point, and marked heads u_t : a → B(a; t). Let i = 1_y and j = 1_y ; 1_y, so B(x; i) ≈ B(x; j).
   - A second binder H takes a loop s on a bound point x and two parallel arrows r₀, r₁. Its result type is r₀ ⇒ r₀ or r₀ ⇒ r₁, according to whether u_i(x) and its inverses occur an even or odd number of times as arrow factors of s.
   - All heads can be given contractible coherent actions that commute with substitution. In T every loop s has even parity. In T_≈ the loop u_i ; u_j⁻ˡ is typed and has odd parity, so r₀ ⇒ r₁ is inhabited.
   - Let P_{i,j} : B(x; i) → B(x; j) be the action at i ≈ j. Then H gives different result types to u_i ; P_{i,j} ; u_j⁻ˡ and u_i ; u_j⁻ˡ.
5. **The two obvious labellings do not prove conservativity** (unpublished). A natural route is an induction on typing with *labels*: an equivalence relation on raw expressions, preserved by all formers and by substitution, such that (1) labels identify ≈-related expressions; (2) equally labelled parameters and bodies give equally labelled bound telescopes and result types; (2′) the premises of the rules other than typing depend only on labels; (3) any two literally parallel raw terms p, q of equal label are joined by an `inv` raw cell p → q with the label of 1_p. Condition (3) fails for the coarsest and for the finest natural choice.
   - *Image labels are too coarse.* Suppose labels identify pure expressions on pasting contexts with equal 𝔉-image. In the context X, C : ⋆, f : X → C, α : 1_f → 1_f (α a 3-cell), put A = α ▹ 1_f and B = 1_f ◃ α, the whiskerings at cut 1, both 3-cells 1_f ; 1_f → 1_f ; 1_f. There is a raw `inv` 4-cell ℓ : A ; B → A ; B, the composite of the interchange coherence A ; B → B ; A inside the hom and unit coherences B ; A → A ; B. Each factor is a substitution instance of a coherence on a pasting context with identity image, so ℓ has the label of 1_{A ; B}. But in the model with hom(X, C) = S², f the base point and α a generator of π₂(S²), ℓ is the self-braiding of α, whose class in π₃(S²) is the Hopf element. So no cell joins ℓ to 1_{A ; B}.
   - *≈ is too fine.* Take labels = ≈. Let d(g) be the unary composite of a 1-cell g, i.e. the operation head on the context (x, y : ⋆, f : x → y) with endpoints x and y, applied to g. Over a single object x, let a = (1_x ; 1_x) ; 1_x and b = 1_x ; (1_x ; 1_x). Then d(a) ≈ d(b), and they are parallel, but no raw cell d(a) → d(b) is ≈ to an identity. (The associator a → b is ≈ to an identity. It is the congruence step under d that fails.) An invariant that shows this is the multiset of literal arguments of the unary heads d occurring in a term. The same happens in every degree k ≥ 1, with the unary heads on the k-disc.
   - *Between the two* the question is open. One candidate is the least labelling that contains ≈ and gives coh_{Δ, p → q} the label of 1_p whenever p and q are parallel pure terms on a pasting context Δ that already have equal labels. It is not affected by d(a), d(b), and it does not identify the interchange coherence with an identity, so ℓ gives no obvious contradiction. Whether it satisfies (3), and (2) for the shapes Cone, Tr_n and Desc^μ, is not known. On pure terms its relation is the analogue, for CaTT_G with D₀, of the equality of Catt_sua restricted to endo-coherence removal. For Catt_sua, (3) on pure terms is the contractibility of the space of rehydrations: the globular set of Catt terms equal to a term t, with cells equal to identities. Rice observes that it holds over pasting contexts, where every higher cell is a single coherence (his rehydration theorem for pasting contexts is Theorem 4.5.3), and leaves general contexts open (C. Rice, PhD thesis, arXiv:2502.17068, §4.5.2). His example is a context with a scalar α : 1_x → 1_x. There, building normalisers step by step along a reduction fails: the pruning α ∗₀ 1_x ⇝ (α) changes the type, and padding it with right unitors gives a normaliser other than the canonical one.
   - The loop ℓ is head-free, so by item 1 it is no counterexample to conservativity. Both obstructions concern only the proof method. An alternative to labels is a proof-relevant induction that carries the comparison cells along, as the proof of item 1 does by lifting at prescribed faces.
6. **For 𝒦 (unpublished sketches).**
   - *Labels cannot come from strict ω-categories.* The two composites of a pair of 2-cells in adjacent homs have the same strict image, and no `inv` cell joins them.
   - *Cone.* P commutes with substitution. For pure t on a pasting context, the image of P(t) in 𝔉 is the component of the generic lax cone at ⟦t⟧, so it depends only on ⟦t⟧. The same applies to Tr_n.
   - *The mark rules of FULL and SUB match written forms.* They accept every bracketing and skip identity last factors, so they are closed under A and U. A point that is only joined by an `inv` cell to a composite ending in ι does not match. The property then holds by evidence, obtained by conjugation.
   - *Actions.* DES has a coherent action. So does BREP when Δ and Θ are fixed: a change of θ or of the body acts by Λ of the transported cone. For a change of Δ, the action is defined and has (C1), (C2′) and the comparison for composites. FULL and SUB act by ⟨–⟩ of the transported map, whose premise is met by evidence. DESC acts, for a fixed diagram γ, by the lift of the transported descent datum, which is `inv` at every μ. The transported datum keeps its marks, including those on the κ_v, because they are `inv` and the actions preserve `inv`. FULL, SUB and DESC have (C1) and (C2′) in these cases. Not established: (C3)–(C5) in all dimensions for BREP at changes of Δ, and any action for changes of the diagram context Θ or of γ.
7. **Cancellation of whiskering** (unpublished). Let x, y be parallel n-cells, 0 ≤ i < n, and v an `inv` (i+1)-cell. If x ∗ᵢ v and y ∗ᵢ v are joined by an `inv` cell, then so are x and y. The same holds for v ∗ᵢ x and v ∗ᵢ y. The proof uses only CaTT_G and DES, in every dimension.
8. **Non-degeneracy** (unpublished soundness sketch: T is interpreted in (∞,ω)-categories, each former read as the stated universal construction). In T:
   - there is no closed term ⊤ → 0, where 0 is ∀Δ.X for Δ = (X), the initial object;
   - over (x, y : ⋆, f, g : x → y) there is no term f → g;
   - over (x, y : ⋆, f : x → y) f is not invertible: there are no g : y → x and `inv` cells f ; g → 1_x and g ; f → 1_y.

   The conditions on operations, cells and marks of Δ in (BREP) are needed for this.

## 4. Questions

**Q1 (main).** Let T be CaTT_G with marks and the signature 𝒦 of §2, with all rules of every former at every dimension. Is T_≈ conservative over T, for ≈ with A, U and D₀, closed under all formers including binder bodies, in every finite context and degree? Prove it, or give a counterexample inside 𝒦 with its least failing dimension. By item 5, a proof by labels cannot use either of the two obvious labellings. It would need one in between, or a proof that carries comparison cells along, as the lifting proof of item 1 does.

**Q2.** If Q1 holds, which properties of a computed shape (Cone, Tr_n, Desc^μ), of an action and of a mark rule does the proof use? State the class of formers it covers. If Q1 fails, which former of 𝒦 does the counterexample use, and which change to that former's rules restores conservativity? If the failure comes only from the written form that a mark rule matches, say so, and decide Q1 with that rule closed under ≈.

**Q3 (fallback, only if Q1 is out of reach).** Decide Q1 for the sub-signature of DES, BREP with empty Δ (finite limits) and FULL, in every finite context and degree.

## 5. What counts as an answer

A proof or counterexample covering every finite context and degree for the signature 𝒦 as stated. A counterexample must use only the formers of §2 with their stated rules, and must work for every admissible choice of the terms Π and of the other chosen terms. A binder that inspects the syntax of its body, as in item 4, is not allowed. An argument that derives any of the statements of item 8 has misread a rule.


## Correction (sent 2026-12-22)


**The descent former (DESC) in §2 is inconsistent as written.** The fault is in step 5 of the computation of Desc^μ(Γ; γ), in the sentence

> "Over unmarked variables of any dimension, the cells E_v are arbitrary cells over γ(v)."

An answer whose only content is a consequence of this inconsistency is not wanted. Please decide Q1–Q3 for the corrected former below.

## Why the sentence is wrong

It gives different data for two presentations of the same colimit. Let D² be the walking 2-cell, with arrows r, s : 0 → 1 and generating cell β : r ⇒ s. Let J be a copy of D¹, and write J ⊗ D¹ for the lax colimit of the diagram 1 : J → J over a single arrow.
- *First presentation.* D² is the lax colimit of the constant diagram ⊤ over Γ = (x, y, f, g : x → y, v : f ⇒ g), with all of Γ unmarked. A descent datum is two objects A, Z, two maps a, b : A → Z, and a cell E_v : a ⇒ b. By the sentence, E_v is any cell between maps, which is a **lax** transformation A ⊗ D¹ → Z.
- *Second presentation.* D² is the quotient of J ⊗ D¹ that collapses each of its two ends, J ⊗ {0} and J ⊗ {1}, to a point. Index contexts of dimension 1 suffice for this. Let E over D² be glued from a datum (A, Z, a, b, E_v). Pull E back to J ⊗ D¹ and restrict it to the diagram 1 : J → J. Over the two copies of J this gives the constant families J × A and J × Z. So the map over the arrow is a map J × A → Z, and at the two ends of J it is a and b.

Hence, whenever there is a lax cell A ⊗ D¹ → Z from a to b, there is also a map J × A → Z with the same ends, which is a **pseudo-natural** cell.

This is false. Take A = D¹ and Z = D², let a and b select r and s, and let E_v be the square with identity sides at 0 and 1 that is filled by β. (If the orientation of the Gray square requires it, exchange a and b.) A map J × D¹ → D² with ends r and s would be a square in D² that commutes up to an invertible cell, with r and s as opposite sides and endo-arrows of 0 and of 1 as the other two. The only endo-arrows in D² are identities, so r and s would be joined by an invertible cell, and they are not. So the former is not sound in (∞,ω)-categories. Inside T, a longer argument from the same two presentations gives ∅ ≃ ⊤, against item 8 of §3.

The intended data are those of the classifier of cocartesian fibrations. Over the constant diagram ⊤, the maps at f and g are objects of the **cartesian** functor category Z^A. A lax index 2-cell gives an arrow of that category. It may be non-invertible, but it is pseudo-natural in A: a map A × D¹ → Z, not A ⊗ D¹ → Z.

## The corrected question

**(a) Required.** Decide Q1–Q3 with DESC restricted to **index contexts Γ of dimension at most 1**: every positive-dimensional variable of Γ is a 1-cell. Step 5 is then empty, and the faulty sentence plays no role. The rest of DESC is unchanged: the lax and pseudo arrows of γ, the transversal marks, the cocartesian structure and the comparison marks at marked arrows, the gluing and lifting rules, and the morphism conditions.

**(b) Also wanted, if the argument allows.** Decide Q1–Q3 for all finite Γ, with the sentence replaced as follows. Let v be a variable of dimension d ≥ 2 with 0-source x and 0-target y, and regard γ(v) as a map γ(x) ⊗ Dᵈ⁻¹ → γ(y). Then E_v is a map over γ(y)

> (γ(x) ⊗ Dᵈ⁻¹) ×_{γ(x)} E_x → E_y

with the given restriction to the boundary of Dᵈ⁻¹. Here γ(x) ⊗ Dᵈ⁻¹ → γ(x) is the projection. So E_v is lax along the base γ(x) and pseudo-natural along the fibres of E_x. Over a point, at d = 2, it is a map A × D¹ → Z. At a marked v its comparison κ_v is `inv`, as before.

This is what iterated colimits over index contexts of dimension 1 give, because Dᵈ is the quotient of Dᵈ⁻¹ ⊗ D¹ that collapses its two ends. An answer to (a) does not depend on (b).

All other parts of the question are unchanged.

### Further corrections (found after sending; not sent)

The researchers already had the prompt and the correction above, and both stay as sent. These are the differences from the kernel as repaired later (PR 1639, spec §9.2, `../../desc-by-construction.md`). Any follow-up round must state them.
1. *The restated datum over v.* The checked restated wording is: for each index variable v of dimension d ≥ 1 with 0-source x and 0-target y, put B_v := γ(x) ⊗ Dᵈ⁻¹ and read γ(v) as a map B_v → γ(y). The datum over v is any map E_v : B_v ×_{γ(x)} E_x → E_y over γ(v), with one invertible cell identifying its restriction to γ(x) ⊗ ∂Dᵈ⁻¹ with the boundary datum assembled from E_w, E_{w′} and the cells already given at lower dimension (a composite face is the pasting of its data; faces are not identified separately). At d = 1 this is any map E_x → γ(f)*E_y. If v is marked, its comparison is invertible. At d = 1 that is the pullback comparison, and at d ≥ 2 it is the naturality cell κ_v of E_v at the top cell of Dᵈ⁻¹. Over a point, E_v is a map Dᵈ⁻¹ × E_x → E_y. This is the same in substance as part (b) of the correction ("over γ(y)" there means the composite through γ(v)). It also fixes the face conditions and the marked case. *Corrected (PRs 1646, 1671; spec §9.2, `../../reviews/desc-by-construction-check-2026-12-22.md` §2):* the restated wording first said "whose restrictions to the two faces are E_w and E_{w′}". Two independent face identifications are unsound at d = 3, even with groupoid fibres (BG, G = ℤ/2; Agda: `Descent/DescBoundaryFaces`).
2. *Fib(S) includes the triangle cell τ_ℓ of ℓ^♮ ⊣ r^♮ (half-adjoint data; τ_r derived)*, marked `inv`, at every level of CF-hom (PRs 1639, 1644). The prompt's DESC paragraph lists only the left adjoint, its unit and its counit. Without a triangle those are free data of the kind the response exploits in FULL. Two free triangles would be free data one level up (`../../comparison-triangles.md` §5 (b)).
4. *BREP's cone cells are coherent with the β cells* (spec §9.3, BREP-cone). The prompt's coherence clause lists composition of model morphisms only.
3. *The marked cotensor* [D¹, E]^♮ is defined by its maps W × D¹ → E, and the marked comma is (p ↓ X)^♮ := E ×_X [D¹, X]^♮. The prompt says "pseudo cotensor" and "pseudo comma" without defining them.

None of these bears on the response. Its counterexample uses FULL alone, and its fragment of §7 has no DESC.

## Researcher response (filed 2026-12-22)

## R5 · Two independent comparisons for FULL

**Q1 is false at dimension 1, already over the empty context, for both (a) and (b) of the correction at d5173a0d.** One use of U in a FULL body suffices. The two maps being compared will be points of a lax limit. A second lax limit turns their distinguishability into failure of existence of a map. There is no mismatch of marks.

I use the raw soundness supplied in §3 item 8 of the question, specifically its interpretation by the stated universal constructions. I use it once, on an ordinary marked initial model and two diagrams of parallel arrows. The three negative sequents alone would be a weaker input. No soundness of conversion, completeness of the interpretation, or interpretation of arbitrary new binders is needed.

**Q2.** The problem is the independent choice of FULL's comparison back to a map into the subobject. Section 5 gives the local triangle that removes this example. Section 6 gives a stronger sufficient change to FULL with a conservativity proof for the whole signature. The distinction matters. Universal properties of objects alone do not imply coherence of chosen witnesses. Q3 is conditional on not settling Q1.

### 1. The closed type

Write composites in execution order. Use the legal positive telescope

\[
 D=(X:\star,\ a:\top\to X,\ s:X\to X\ {\rm inv},\
                    r:s\Rightarrow s\ {\rm inv}).
\]

Both ends of the marked operation are pure. The marked cell has the earlier operation itself for each boundary. Put \(M=\mu D\), with generic entries \(z,S,R\). Thus \(z:\top\to M\), \(S:M\to M\) and \(R:S\Rightarrow S\), the last two marked by BREP-mark. In particular \(z=\Lambda a\). Define over \(x:\top\to M\)

\[
 t(x)=x\,;\,{\rm rec}_{(M,x,1_M,1_{1_M})},\qquad
 c_0(x)=1_{t(x)},\qquad c_1(x)=1_{t(x)}\,;\,1_{t(x)}.
\]

Here rec is the leg at the displayed model. Its source is \(M\). Both bodies are marked for every point, just by the coherence test. U on the globe of a map, followed by substitution, gives \(c_0\approx c_1\). The apparent redundancy in \(t\) is useful in §2.

Let \(F_b={\rm Full}(M;x.c_b)\). For each choice suppress \(b\), and write the FULL rules as

\[
 i:F\to M,\quad jh=\langle h\rangle,\quad
 e_h:(jh);i\Rightarrow h,\quad d_f:j(f;i)\Rightarrow f .
\]

Use \(f=jz,\ m=f;i,\ n=jm\). There are **two** marked cells
\[
 E=e_m,\qquad H=d_f\mathbin{\triangleright}i,\qquad
                 E,H:n;i\Rightarrow m .
\]
Take the following marked loop on \(z\), restoring the index on the output.
\[
 \delta_b=(e_z^{-l};E^{-l});(H;e_z).
\]
These are literal boundaries. No triangle relating \(E\) and \(H\) occurs in FULL. Congruence, including in the parameters of the comparison heads, gives \(\delta_0\approx\delta_1\).

For \(P,Q:\top\to C\) write \(U(P,Q)\) for the unmarked limit on two objects and two parallel arrows, evaluated at \((\top,C,P,Q)\). The four entries of a cone from \(W\) are \(w:W\to\top,\ y:W\to C,\ u:y\Rightarrow w;P,\ v:y\Rightarrow w;Q\). For a loop \(d:P\Rightarrow P\) put

\[
 B(d)=\Lambda(1_\top,\ 1_\top;P,\ 1_{1_\top;P},\ 1_\top\mathbin{\triangleleft}d)
       :\top\to U(P,P).
\]

Set \(p_b=B(\delta_b)\), \(V=U(p_0,p_1)\). The counterexample type is
\[
                         \boxed{\top\to V}.
\]
All of this is raw. In the surface theory \(p_0\approx p_1\), so \(B(1_{p_0})\) at \(\top\to U(p_0,p_0)\) converts to the boxed type. At dimension zero the only type is \(\star\), inhabited by \(\top\) even in the empty context.

### 2. Freedom of the raw comparison

Here is a substitution issue that would invalidate a simpler independence argument. Assigning different values at two distinct **closed** expressions is insufficient. They might both be substitutions into a single generator with parameters. We will change a whole component of the family of raw comparison generators.

Index FULL instances \((L;x.c)\) over all contexts by ambient reindexing. Join each index to each of its substitution instances, and take undirected connected components. The following facts hold on the component of \((M;x.c_0)\).

1. The ambient object is literally \(M\).
2. The body is an identity on a map, and the component does not contain \((M;x.c_1)\).

To prove both, use the larger family whose bodies have the pattern
\[
 1_{\,x\,;\,{\rm rec}_{(Y,x,u,v)}} .
\]
Here the recursor is for a single bound sort \(X\), then an unmarked operation \(a:A\to X\), a marked \(s:X\to X\) and a marked \(r:s\Rightarrow s\), with target the single sort \(X\). Take \(A\) independent of \(X\) and otherwise leave \(A,Y,u,v\) unspecified. The pattern is preserved **and reflected** along each well-typed substitution. In fact the occurrence of the fresh \(x\) at the point entry pins down the recursor node and all nodes above it, including the identity and composition. An outer variable cannot be replaced by anything containing that \(x\). The left factor is pinned down in the same way. In the recursor index the bound variables \(X,s\) are fresh in turn, so an outer substitution cannot produce any of the indicated bound-variable endpoints or the target sort. Telescope lengths, marks and the one-object target shape are fixed. This argument uses capture-avoiding substitution on the full argument lists, before any conversion. It works for a substitution from a larger context too.

Independence of \(A\) from \(X\) is preserved and reflected because the new \(X\) cannot occur in any replacement for an outer variable, and no node containing it can disappear. Typing the point entry forces \(A=\top\) and \(Y=L\) literally. Hence the telescope is \(D\), and typing the left factor at the domain of the recursor forces \(L=M\). The outer vertical composite in \(c_1\) excludes it. This proves the claims.

The use of components is a metaproof about free generators. No binder tests a body, computes a result type from its spelling, or exposes the component as data. All terms of §1 are ordinary instances of the rules in the question. One can partition the indexing presheaf into the indicated component and its complement **before** giving the following two assignments of terms to the same raw rules.

### 3. A second reading of any raw derivation

Form a closed marked automorphism of the identity and its action on any \(h:W\to M\).
\[
 A=\rho_S^{-l};((R\mathbin{\triangleright}S^{-r});\rho_S),
 \qquad
 T_h={\rm ru}_h^{-l};((h\mathbin{\triangleleft}A);{\rm ru}_h).
\]
Here \(\rho_S:S;S^{-r}\Rightarrow1_M\) is DES and \({\rm ru}_h:h;1_M\Rightarrow h\) is the right unitor. Thus \(T_h:h\Rightarrow h\) is marked by ordinary inverse and whiskering rules.

Read raw syntax recursively, leaving variables, pure coherences and the head rules unchanged on the recursively read inputs, with the following one exception. On the component in §2 read \(d_f\) as
\[
                       j(T_{f;i})\,;\,d_f .                       \tag{1}
\]
The right side uses the already read parameters and the original output constructors. Do not iterate the assignment on inserted syntax. The lifted loop is based at \(j(f;i)\). Its boundary premise holds because the property is an identity, and FULL's last sentence marks the lift. Hence (1) has precisely the required type and mark. All other \(d\)'s retain their original reading.

For precision, the induction justifying this use of the raw rules is as follows.

* First commute reading with simultaneous substitution, lifting substitutions through the binders. In the exceptional case the same clause is used on both sides by the component argument, and the inserted expression is a fixed template in the translated inputs with closed \(S,R\). This proves the substitution equation by structural induction. The decision of component is always on the input side.
* Read contexts in declaration order and a tuple in that order. The substitution equation gives the exact type of each next entry. Pure arities and their tests are unchanged. Marks of coherence applications persist since an argument formerly marked remains marked, and adjoining more inverses preserves invertibility. DES applies to the translated marked input. Translate an evidence tree node by node, using the same monotonicity at its coherence steps.
* In FULL, the formation, point, inclusion, lift, \(e\) and higher lift comparisons retain their templates. The comparison for a lifted cell uses \(e\) on the boundary maps. It does not identify \(d_f\triangleright i\) with \(e_{f;i}\). The separate rule with conclusion \(d_f\) is exactly the case checked above. The written final-factor premises of FULL and SUB persist because no map constructor is replaced. Reindexing the property at a point commutes with reading. SUB's component premises, the groupoid witness and all its marks are transported on the very same diagrams.
* The BREP and DESC shapes are built on head-free diagram syntax. Every chosen pure term is fixed, and application to the actual diagram commutes with reading. Bound sorts, polarity, sources, targets and marks are preserved. The change inside a parameter replaces a 2-cell by a composite with the same translated boundary. It introduces no new free variable, no new fixed object at a sort position and no change at a pure diagram head. Generic-model operations, cone and transfor entries, strong comparisons, restriction, lift data and their mates are read componentwise. This also applies recursively to the hom data of Fib. In particular one need not compare two choices of \(\Pi\). In the higher rules the named structural maps, \(\Lambda,\pi,\beta,\eta\) of BREP, restriction and gluing are unchanged constructors. Their required cylinders and coherences are the same rule instances on the read data. None has a prescribed side which inserts the exceptional FULL comparison on its own. If a term using that comparison is supplied as data, its occurrences on the substituted sides are read by the substitution equation.

This is induction on raw rule instances, including their mark premises. It does not claim that a translation preserves a surface conversion. Nor does it posit any stability under *change of body by U* for the raw choice (1). The actions discussed in §1 of the question are properties to prove. They supply no extra equations in §2.

There is also a semantic way to see the freedom in (1). On this component the full subobject is the entire object. In the ordinary full-inclusion interpretation take inclusion, lifting and \(e\) to be identities there. The comparison from lifting back to \(f\) can be the identity, or the automorphism induced by \(A\) at \(f\). The latter is natural by whiskering the invertible transformation of the identity, including on higher cells. Inverse laws for that comparison separately still hold. This explains why merely supplying naturality in maps and separate inverse laws would miss the triangle.

### 4. Separation, including both corrections to DESC

Work in the standard raw interpretation of §3 item 8. Take \(G=B(\mathbb Z/2)\), the one-object groupoid. There is a model of \(D\) at \(G\) with the unique point, identity endofunctor, and natural automorphism of the identity with value \(1\) in the additive group. Write \(J:M\to G\) for the interpretation of recursion at that model. These are semantic tests, with no new constants in the type.

For any point \(h\) of \(M\), the loop \(J(T_h)\) has value \(1\). Indeed the strong recursion square for \(S\) identifies \(JS\) with \(J\) (here \(JS\) denotes \(S;J\)). Its compatibility at \(R\) identifies the image of \(R\) through that square with the specified natural automorphism at \(J\). Evaluating at any point gives \(1\), since conjugation does nothing. Whiskering \(R\) on the right by \(S^{-r}\) still gives \(1\) after \(J\). To see this, the same square and \(S;S^{-r}\simeq1_M\), or its other inverse law up to equivalence, give \(J S^{-r}\simeq J\). The remaining factors in \(A,T_h\) are conjugations. This calculation uses the ordinary initial-model interpretation of the generic marked entries. It does not require an equation for a syntactic recursor.

For a point of \(U(z,z)\), project to its cone \((w,y,u,v)\) and put
\[
                    I=J(v)-J(u)\quad\text{in }\mathbb Z/2 .
\]
The two arrows have the very same endpoints. Use the same composition identifications for both. This value is constant along **every directed arrow** of the limit. The two comparison squares, after \(J\), give equations in a groupoid with only identity higher cells. Both labels change by the same target contribution from the change of \(w\) through \(z\), minus the same source contribution from the change of \(y\). Subtraction cancels both. This argument also applies to an isomorphism of cones. In particular the full \(\beta\) comparison gives \(I(p_b)=J(\delta_b)\), with the harmless common unit identifications understood.

A point of \(V\) forces \(I(p_0)=I(p_1)\). Its two legs give arrows from one point to the two points precomposed with the same \(w:\top\to\top\), and \(w\simeq1_\top\). This explains the use of the second limit. Merely exhibiting unequal loops would only have given a higher-dimensional obstruction.

Suppose a raw inhabitant existed. Read it both identically and by §3, then interpret both raw derivations in **the same** model. Under the second reading the only changed part of the displayed target is \(d_{f_0}\) inside \(\delta_0\). The inserted factor projects to \(j(T_m)\triangleright i\). The FULL comparison on the lifted cell says precisely that its projection followed by \(e_m\) agrees up to an invertible cell with \(e_m;T_m\). Hence its label after \(J\) is \(1\). Whiskering distributes over composition up to the usual invertible comparison, which becomes equality of labels. Thus the two readings force
\[
             J(\delta_0)=J(\delta_1),\qquad
             J(\delta_0)+1=J(\delta_1).
\]
Impossible. No assumption on the original value of either \(d\) was made.

**Scope of the correction.** For (a) the raw induction uses just the object and arrow parts of DESC and their higher morphisms. For (b) write a bar for reading. At *every* higher index the new map has the following read type over \(\overline{\gamma(y)}\).
\[
 \overline{E_v}:
 \big(\overline{\gamma(x)}\otimes D^{d-1}\big)
       \times_{\overline{\gamma(x)}}\overline{E_x}
       \longrightarrow \overline{E_y}.
\]
Indeed the tensor with the fixed walking cell here is the same fixed cylinder construction on the read parameter, its projection is read along with it, and the pullback is the same limit construction on the two read maps. Restricting along a face and forming the map to the base commute with reading by the substitution equation. The boundary data therefore have exactly their required types by induction on the index. The marked comparison at a marked variable uses the same factorisation through the read distinguished lift, with the same parity choice, so the mark and all conditions on morphisms persist. This keeps the lax base direction and the cartesian fibre direction separate. No tensor of two variable objects has been introduced. Thus the argument applies to both corrected signatures with the stated raw soundness input. It neither relies on the withdrawn rule nor independently proves the semantic descent theorem.

All choices allowed in the question work. The induction fixes every chosen pure term, and the only limits observed here are on graphs, where the equations used are the two individual arrow squares. Higher comparisons in the target groupoid can only witness equality. Neither the finite computation below nor a claim of uniqueness of all possible actions is the source of non-inhabitation.

### 5. The local repair

Require a marked triangle
\[
               (d_f\triangleright i)\ \Longrightarrow\ e_{f;i}
\]
with its higher compatibilities, or specify \(d_f\) by full faithfulness **over** that comparison. With the triangle each \(\delta_b\) is joined to \(1_z\) by a marked 3-cell. Replace \(H\) by \(E\), associate, and use the two DES left inverse laws and unitors. In the cone defining \(B\), use identities at the objects, the unit squares on the first leg and this whiskered 3-cell on the second, with the unit comparisons on its sides. By \(\beta\) and \(\Lambda\) on cells this joins \(p_b\) to \(B(1_z)\) invertibly. A cone for \(V\) now uses the identity first leg and the resulting comparison from \(p_0\) to \(p_1\) whiskered by \(1_\top\) on the second. This is a raw solution of the particular type.

No FULL or SUB written-factor test was used to obtain a property mark. Even for \(m=f;i\) the property is already marked. The defect concerns the *choice of a comparison*. Its premise is available in both presentations. The conditional question about a failure solely from a written mark rule therefore does not arise. The triangle alone is not my sufficient hypothesis for global conservativity.

### 6. One sufficient FULL rule change for the entire conservativity question

Here is a deliberately strong option if an unconditional **return theorem** is wanted. It changes the scope of FULL. It is a relative fullness rule for the **contextual model** (so it also applies to choices of operations), in addition to ordinary full subobjects of individual objects. It has a cost in new generators. Whether the local triangle by itself suffices globally is left open. A smaller surface-only alternative at the end leaves the raw signature alone.

### The base of the relative rule

Fix a split algebra \(P\) of the rule presentation in which the requested word and coherence equations hold strictly. Here is a precise way of specifying the base, including an option that makes no choice of a semantic strictification theorem.

* Use sorts for contexts, substitutions, types, terms with boundary, and the auxiliary data of the rules. Interpret telescope extension and substitution strictly. Interpret a rule with inputs as an operation on those data wherever its premises hold, with the specified boundary. Keep auxiliary relations such as marks and admissibility as predicates. Include the pure arities and computed diagram operations, with the chosen terms of this instance of the question. For rules with syntactic side conditions one may index operations by the admissible shapes, with the formal parameters as slots. Require every instance of the original rules to be valid on interpretation, including under extension by arbitrary interpreted parameters. Require the sorts of types to be star and globular arrows with their displayed faces. One can equivalently use sorts of parallel boundaries in each dimension.
* Impose (i) and (ii) as equations at their generic arities, and their substitution instances. All operations are functions on their inputs, including the bound data of binders. In particular all instances of surface equality have equal values. Do not add a general rule identifying terms with the same strict Gray image. To handle the raw-expression convention for congruence, take the equational part on scoped expressions **before** restricting to defined tuples. In particular, impose equality at defined endpoints of a congruence derivation even if an intermediate expression is undefined. This convention also applies after plugging formal parameters into such a derivation.
* For a uniform syntactic choice take the **presented algebra**. Use formal applications of the operations of this many-sorted presentation, with the structural substitution laws. Close the domains and predicates under the rule implications and take congruence by the stipulated equations, simultaneously. More explicitly, start with the nullary data and variables in extensions, add an operation value on each tuple in its domain, add required boundary and substitution equations and predicates, identify outputs on identified inputs, and repeat to the least closed system. Concretely one may keep a sort of scoped codes for each degree with total syntactic substitution, and predicates recording which codes are actual cells at which boundaries. Equations on codes are closed under all operations and substitution, predicates under passage to equal codes. A code at two boundaries forces equality of the boundary tuples, by the functionality rule for source and target. This is a simultaneous positive closure on codes and judgements. Take classes of defined codes. This is the term construction for partial operations with specified domains. Equality here is sorted, including equality of the boundary indices of identified cells. A context is a list of extensions, and an arrow type is a boundary tuple, so identification of boundaries entails componentwise identification. Auxiliary data given by whole towers may be treated as compatible families, closing under the corresponding family of premises. Use a larger universe if needed. The construction only uses the **old** operations. No judgement of inhabitation in the new theory enters this specification.

All that will be used about \(P\) is rule interpretation, strict equations, and a generating set for its globular cells over each context. Use as generators the operation outputs other than identities, binary compositions and whiskerings, including primitive coherence applications and all binder outputs. Include variables, which already have lifts. Take applications with their arguments, including reindexed applications. In the presented algebra these generate under identities, binary composition and whiskering. Indeed push substitutions into arguments, then decompose the outer word operations. Equivalently use any generating set with this property in a chosen split base. Generators are needed for objects too.

### The additional FULL clauses

Maintain the evaluation \(q\) of raw syntax in \(P\). Add the following ordinary heads, with raw context of declaration \(\Gamma\) as arity. Applications elsewhere always take actual raw substitutions into that arity.

1. **Lift generators once.** Over \(\Gamma\), for a generating cell \(g\) over \(q\Gamma\), take **one** representative with value \(g\). For an object its type is \(\star\). In positive dimension use one chosen raw globe for its boundary with the specified values, constructed below. Reuse an existing representative when available. There is no requirement to represent a generator at every presentation of its boundary.
2. **Fill the fibres.** For literally parallel raw \(u,v\) with \(q u=q v\) over \(\Gamma\), give a marked comparison \(u\to v\) over \(1_{q u}\). Include the object case. Repeat in every dimension.

The new heads have the indicated values under \(q\), extended by substitution. The comparison mark is valid because its image is an identity. Generator lifts need no mark. They have no reduction or conversion rules. One can freely attach them in stages, using a separate ordinary symbol for each declaration. Do not treat an arbitrary change of a symbol's *declaring context* as a new equation between symbols. Congruence on its argument tuple is the ordinary head congruence of R5. Once an arity is available, the construction below makes its declarations in increasing cell dimension. Iterate over newly available raw contexts and parallel pairs. Every finite request appears at a stage, and the assignments extend the previous evaluation. This also describes the schema without requiring decidable equality or a search for existing representatives.

This is the generating-set version of asking that the projection be surjective on generators with contractible fibres. Clause 2 alone would miss operations on bound presentations with no raw instance. Clause 1 alone at one boundary gives no way to prescribe another boundary. Neither clause is a type conversion rule or asks whether a specified raw type has a surface inhabitant.

### Proof of return

First, a raw cell over \(a\) can be put at **any** prescribed raw boundary over the boundary of \(a\). Starting at dimension zero correct its source face by precomposition from the requested face to the existing one, and its target face by postcomposition in the opposite direction. At step \(i\) the \(i\)-faces are literally parallel to the requested faces because lower faces have been corrected. Use clause 2 for these comparisons. Whisker at cut \(i\), using temporal products at the top and identity padding as appropriate in a hom. The globular boundaries of these operations retain the corrected lower faces. The value stays \(a\) by strict units, including the whiskerings by identities. Continue to the top. This uses no interchange equation and no reflection of marks.

Induct on dimension over a fixed raw context. Objects have representatives by clause 1. Given the assertion through dimension \(n-1\), represent a desired \(n\)-boundary by choosing its lower faces in order, representing both faces at each stage at the same already chosen lower boundary. This justifies the choice in clause 1 for dimension \(n\). Get representatives for general \(n\)-cells by induction on a generating expression. For a product or whiskering, choose a single raw presentation of its common lower interface by the lower-dimensional assertion. Correct the operands to that interface by the preceding paragraph, choosing the remaining faces over it in increasing dimension. Apply the ordinary raw product or whiskering. Identities use the already lifted base. A generator uses its one lift. Finally correct to any prescribed raw boundary. In this induction corrections of an \(n\)-cell use only clause 2 on faces of dimensions **below** \(n\).

Now interpret a converted derivation over a raw context with raw goal in \(P\). The new heads have the assigned interpretations with exactly the interpreted boundaries. In the presentation by codes, expand a new head in a scoped expression by its chosen value code with the argument list substituted. This commutes with substitution also on the intermediate expressions of an equality chain. The new heads occur only as arguments in instances of (i) and (ii), whose generic pairs are pure. Thus the original equations suffice after expansion, including for congruence under the new heads. All original rules hold there, and conversion preserves the interpreted type by the equations and congruence. The resulting cell has as boundary the values of the actual raw goal. The preceding construction returns a raw term at that very goal. This proves conservativity for the enlarged raw theory, for all finite contexts and degrees, with the original unrestricted surface congruence. The proof treats either corrected DESC in exactly the same way. For the example above the two loops have equal values, so clause 2 directly supplies their missing comparison.

**Cost and limits.** This extends FULL to the level of models and can require infinitely many symbols. It guarantees return relative to the enlarged raw theory. It does not prove that this enlargement is conservative over the original raw theory (the example proves it cannot be), or that the usual weak semantic model admits a split interpretation satisfying the strict equations. With the presented base, any strict model of the presentation receives its evaluation, so the added operations remain interpretable in every such model by composition. No assertion of non-degeneracy is inferred just from a formal quotient. If changing the surface instead is acceptable, the much cheaper established policy of §3 item 2 is to allow conversion with all heads and bound bodies opaque. That policy has return over the original raw theory but changes the requested congruence.

### 7. The fallback fragment also fails

There is a shorter example in a nonempty context for DES, empty-bound-context BREP and FULL alone. It has an elementary model proof independent of §3 item 8. Use the context \(L:\star,\ z:\top\to L\) and take
\[
                   c_0(x)=1_x,\qquad c_1(x)=1_x;1_x .
\]
Use the rest of §1 literally with \(L\) for \(M\). The property is always marked. The substitution component of the first index consists exactly of bodies \(1_x\) at arbitrary objects. The identity node over a bound variable is both preserved and reflected, and every such index is an instance of the one at a variable object. Again the other composite is outside it.

Here are details of a model for this smaller raw theory.

* Use small groupoids, functors, natural transformations and only identity higher cells. Interpret contexts by assignments of the displayed data. Variables above dimension two require equality of the already parallel faces. A declared mark on a functor requires an equivalence. Interpret ordinary coherences through the strict 2-category. Equal-image coherences go to identities, operations to the indicated pastings. This respects the Gray criterion by the strict projection. An inverse test with marked inputs gives equivalences at dimension one and all higher cells are invertible. Choose adjoint equivalence data once for each equivalence, and actual inverses of natural isomorphisms. This validates DES and finite evidence.
* For an empty-bound-context limit use the groupoid of the specified cones from the terminal groupoid. An object consists of the vertex entries and the leg isomorphisms satisfying the equations at the 2-generators. An arrow consists of a tuple of isomorphisms on the object entries commuting with the leg isomorphisms. It is invertible componentwise. In a strict 2-category the prescribed pure cone images evaluate to the pastings of these leg isomorphisms, by induction over the diagram terms. Thus a higher generator beginning in dimension two asks for equality of its two pastings, then only identities. Similarly in the transfor shape the first new components are the vertex isomorphisms and its next components impose exactly those commuting squares. A second transfor requires equality on the vertex isomorphisms. Above that everything is forced. This follows also by dimension counting in the displayed tensor generators, projecting Gray interchanges to strict interchange. It works for all the permitted filler choices. Marks on positive-dimensional diagram variables impose no extra restriction on the cone components, all of which are isomorphisms or higher identities.
* A functor from \(W\) to this groupoid is exactly a cone of functors from \(W\), by evaluation at objects and arrows of \(W\). A natural transformation is exactly a transfor by the same evaluation. This gives \(\pi,\Lambda\), strict comparison identities including on all cells, and naturality by precomposition. For the empty diagram choose the terminal groupoid. The strong-model comparison for the empty bound context is trivial.
* For FULL take the actual full subgroupoid on the points where the interpreted property is invertible. There is no need for repleteness here. Written composites ending in the inclusion land in that subset literally, with any indicated bracketing. A qualifying map factors by restriction of its codomain, since the generic point premise holds at each object. All transformations between such maps lift unchanged. Use identity comparisons for \(e\) and for the lifts. With literal subsets and restricted codomains \(j(f;i)=f\).
* For the independent comparison \(d\) choose the identity except on the first component above. On it choose the following natural automorphism of the identity of \(L\), evaluated at the functor \(f\). At an object \(b\), if the centre of \({\rm Aut}(b)\) has exactly two elements, use its unique nonidentity element, and otherwise use the identity. Conjugation along every arrow identifies these centres and preserves the choice. Thus this is natural, even under isomorphisms of groupoids. It gives an invertible comparison at every \(f\), natural under precomposition and along transformations of \(f\). Separate inverse laws hold strictly.

The assignments commute with substitution by evaluation. In the last clause this follows from the split into substitution components just proved. This is a choice of values for the given independent generators of the free raw rules. In particular there is no syntactic test in either property, and the **types** of all outputs are the original templates. No term can use the model's choice procedure as an operation.

Evaluate at \(L=B(\mathbb Z/2)\) and its unique point. Now \(\delta_0\) has value \(1\) and \(\delta_1\) has value \(0\). The difference of the two leg labels is invariant exactly as in §4, here with \(J\) the identity. So \(V\) has no point. This proves the negative answer at dimension one also for Q3. The groupoid model is used only for the fragment. It would be invalid to infer non-inhabitation for a larger signature just from non-inhabitation in this model.

### 8. Checks

The companion file `semistrict-surface-heads-r5.ktt` checks the closed construction, the marked input to the twisted lift, its output boundary, the original diagonal and the expected raw type mismatch. The twist template is checked with \(S,R\) abstracted as marked parameters of exactly their generic types. The native slice at the time of writing does not implement the R5 mark propagation through FULL on cells. The inference in (1) uses the explicit last sentence of FULL. The failed diagonal alone would prove nothing about other raw terms.

Run `kcheck semistrict-surface-heads-r5.ktt` and `python3 semistrict-surface-heads-r5-check.py` from the directory containing the files. The finite check enumerates the groupoid calculation and exercises reindexing of the two patterns. The substitution and dimension inductions above are the unbounded arguments.

## Verification (thread "Settle what the surface may identify", 2026-12-22)

- **Independent check: CORRECT** (`../../reviews/semistrict-surface-heads-r5-response-check-2026-12-22.md`, PR 1635, thread "Check the DJ over L derivation"). Q1 is false at dimension 1. §§2–4 and 7 have no errors. §5's triangle removes the example. §6's clause 2 is false in the twisted model, so the strong rule is sound only where ≈ already holds semantically, and it is not a design option.
- **Re-run here.** `kcheck` on the companion file: 39 items, 0 failed, with the diagonal rejected before conversion as intended. The Python check passes (3888 substitution cases, groupoid counts C2–C5).
- **Bearing on the kernel.** The kernel has the same defect: spec §6.8 (FULL-η), `Binder/Full` (kEta) and kcheck (etaf) are all independent of ε. The kernel's FULL also has η on cells and inverse-law formers, which 𝒦 lacks. The twist then transfers semantically (η composed with j⟦T⟧), so the kernel counterexample rests on kernel soundness, while §7's fragment proof does not. Survey and repair: `../../comparison-triangles.md`.
- **Next question.** Conservativity with every primitive comparison derived (owner: this thread).
