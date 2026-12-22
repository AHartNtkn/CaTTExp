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

The parameters of descent are a finite context Γ, with boundary terms built from variables and coherences, a marking μ of some positive-dimensional variables, and a diagram γ over Γ. Let S be the partially lax colimit of γ, lax along the unmarked variables. The context **Desc^μ(Γ; γ)** is computed from Γ in four steps:
1. Take the Gray cylinder Γ ⊗ D¹. Its cells over a coherence of Γ are chosen terms on Q ⊗ D¹, for the coherence's pasting context Q, with prescribed image in 𝔉. The construction commutes literally with substitution.
2. Substitute γ at the end Γ × {1}.
3. Mark `inv` every transversal cell over a positive-dimensional variable.
4. Add, for each object x, the cocartesian structure of the transversal map p_x : E_x → γ(x). For each marked arrow f : x → y, mark `inv` the comparison E_x → γ(x) ×_{γ(y)} E_y.

For each marked variable v : w ⇒ w′ of Γ of dimension d ≥ 2, the descent datum includes a cell E_v : E_w ⇒ E_{w′} over γ(v), and its comparison is required to be invertible. The comparison is the vertical cell κ_v obtained by factoring E_v through the cocartesian (distinguished) lift of γ(v). At d = 2, for v = α : f ⇒ g, it is κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g over γ(x), where Ē_f : E_x → γ(f)*E_y and γ(α)_! is transport along γ(α). At d ≥ 3 it is defined in the same way from the comparisons of its boundary, and the transport alternates between source and target by the parity of d (target at odd d). Over unmarked variables of any dimension, the cells E_v are arbitrary cells over γ(v). In particular, the maps over unmarked 1-cells need not preserve cocartesian edges. A morphism of descent data (a higher cell, as used for gluing maps) has invertible components at every marked variable, at the 1-cell comparisons and at every κ_v.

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

