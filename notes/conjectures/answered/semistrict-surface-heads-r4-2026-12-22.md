# Conservativity of semistrict associativity for representability, descent and sub-object formers over a Gray kernel

*Prompt as on main after PR 1486 (with the base clause). The response answers the earlier version at [0ae49b04](https://github.com/AHartNtkn/CaTTExp/blob/0ae49b04243943f57f0c6729ae97624bc01f8ad0/notes/conjectures/outbox/semistrict-surface-heads-r4.md), which lacked it.*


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
- A **positive** context Δ over Γ, with finitely many distinguished object variables X₁, …, X_m. Each X_i may have a fixed base, that is a map X_i → B_i with B_i over Γ, and then operations into X_i are taken over B_i.
  - In the target of each operation, X_i occurs only as X_i itself, or inside homs Hom_{X_i}(x, y), cotensors and lax cotensors [K, X_i] by objects K not mentioning the X's, and finite limits of these.
  - In the source of each operation, X_i occurs only inside finite limits, colimits, and cotensors by fixed objects.
  - Nothing is contravariant in X_i.
  - Δ may also contain cell variables between composites of earlier operations, and `inv` marks.
  - An operation of Δ may be marked `inv` only if its **source** also satisfies the target condition of the first bullet. For a sort over a base, the condition is read in the slice over the base of the operation's target, so a marked operation may not go from a sort over one base to a sort over another. (Without this the rule is unsound. With Δ = (X, d : A → X `inv`, p : ⊤ → X), the recursor at (A, id, a) inverts d for every point a, which joins any two points of any object by an `inv` cell.) `inv` marks on cell variables are not restricted.
  - Homs, cotensors and colimits here are the instances of (BREP) itself listed below.
- A **cone target** Φ = (Θ, θ): a finite diagram context Θ with a substitution θ into Θ over Γ, Δ, whose objects satisfy the target condition.

Write Φ(W) := Cone(Θ; W)[θ]. The rules are:
```
(form)   ∀Δ.Φ : ⋆                                      (Δ bound)
(leg)    σ : Δ[A/X]               ⟹  π_σ : Φ(∀Δ.Φ)[A/X, σ]
(cone)   h : σ → τ strong model morphism  ⟹  inv  Φ(h)·π_σ ≅ π_τ
(intro)  Γ, Δ ⊢ c : Φ(W),  W an object over Γ alone   ⟹   Λ_Δ c : W → ∀Δ.Φ   (Δ bound)
(β)      inv  π_σ ∘ Λ_Δ c ≅ c[A/X, σ]
(η)      f : W → ∀Δ.Φ             ⟹  inv  Λ_Δ(π_gen ∘ f) ≅ f       (gen the generic model)
(mark)   for Φ = X_i, each operation of the generic model on ∀Δ.X_i carries its mark in Δ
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
- every k-cell between maps W → L whose boundary maps satisfy the premise lifts to a k-cell between the maps ⟨–⟩, with `inv` comparisons, for every k ≥ 1.

Its result types are **templates**.

**(SUB) Wide sub-objects.** The parameters are an object L and a finite or cofinite set S of levels ≥ 1. The rules are:
- Sub(L; S) : ⋆ with ι : Sub(L; S) → L;
- if α is a cell at a level in S into Sub(L; S), then α ▹ ι is `inv`, and so is α ▹ v for any composite v whose last factor is ι, in any bracketing and with identity last factors skipped as for FULL. For levels below the cofinite part of S, α must have domain ⊤. In the cofinite part α itself is `inv`;
- if h : W → L and h ∘ α is `inv` for the generic cell α of W at each level in S (with domain ⊤ below the cofinite part; in the cofinite part only its first level is asked for, with an arbitrary domain), then there is ⟨h⟩ : W → Sub(L; S) with an `inv` cell ι ∘ ⟨h⟩ ⇒ h;
- for f : W → Sub(L; S), an `inv` cell ⟨ι ∘ f⟩ ⇒ f;
- the same for k-cells between maps W → L that satisfy the premise as k-cells.

Its result types are **templates**. The case of all levels is the groupoid core. An object C is *k-groupoidal* when it is given with a map s : C → Sub(C; {k, k+1, …}) and an `inv` cell ι ∘ s ⇒ 1_C. If C is k-groupoidal, every cell into C of level ≥ k is `inv`.

**(DESC) Descent.** A *cocartesian fibration* p : E → S is meant in the sense of Gepner–Heine (*Fibrations*, arXiv:2607.18418, Definitions 3.2.3–3.2.9). It is given by cells over the limits above:
- a left adjoint, with `inv` unit and counit, to the comparison from the pseudo cotensor [D¹, E] to the pseudo comma of p;
- the dual data on the hom maps Hom_E(x, y) → Hom_S(px, py), and so on at every level;
- whiskering preserves these lifts.

Write Fib(S) for these data, with their k-cells read componentwise.

The parameters of descent are a finite context Γ, with boundary terms built from variables and coherences, a marking μ of some positive-dimensional variables, and a diagram γ over Γ. Let S be the partially lax colimit of γ, lax along the unmarked variables. The context **Desc^μ(Γ; γ)** is computed from Γ in four steps:
1. Take the Gray cylinder Γ ⊗ D¹. Its cells over a coherence of Γ are chosen terms on Q ⊗ D¹, for the coherence's pasting context Q, with prescribed image in 𝔉. The construction commutes literally with substitution.
2. Substitute γ at the end Γ × {1}.
3. Mark `inv` every transversal cell over a positive-dimensional variable.
4. Add, for each object x, the cocartesian structure of the transversal map p_x : E_x → γ(x). For each marked arrow f : x → y, mark `inv` the comparison E_x → γ(x) ×_{γ(y)} E_y.

Restriction along the colimit's legs is a substitution R_μ from Fib(S) to Desc^μ(Γ; γ). The rules are:
- for e : Desc^μ(Γ; γ), an object glue(e) with gp(e) : glue(e) → S in Fib(S), and an `inv` cell R_μ(gp(e)) ≅ e;
- for parallel k-cells u, u′ of Fib(S), k ≥ 0, and θ : R_μ u → R_μ u′, a cell v : u → u′ over S with an `inv` cell R_μ v ≅ θ. If μ leaves a variable unmarked, θ must be cocartesian: its components preserve cocartesian lifts, and its comparison cells along unmarked variables are `inv`;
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
5. **A sufficient criterion** (unpublished; by induction on typing). Use labels: an equivalence relation on raw expressions, preserved by all formers and by substitution. Arrow types have equal labels only if their bases, sources and targets do. T_≈ is conservative over T under the following conditions:
   - (1) labels identify ≈-related expressions, and pure expressions on a pasting context with equal 𝔉-image;
   - (2) equally labelled parameters and bodies give equally labelled bound telescopes and result types, with the same marks;
   - (2′) the premises of the rules other than typing, such as `inv` premises and positivity, depend only on labels, or are preserved by the translation of T_≈-derivations into T;
   - (3) any two literally parallel raw terms p, q of equal label are joined by an `inv` raw cell p → q with the label of 1_p.

   A partial converse: if T_≈ is conservative over T and p ≈ q are raw and literally parallel, then p → q is inhabited in T, since it is ≈ p → p. The cell need not be `inv` or have the label of 1_p.
6. **For 𝒦 (unpublished sketches).**
   - *Condition (2)* holds for DES, FULL, SUB, and BREP at a fixed Δ and Θ.
   - *Cone.* P commutes with substitution. For pure t on a pasting context, the image of P(t) in 𝔉 is the component of the generic lax cone at ⟦t⟧, so it depends only on ⟦t⟧. So (2) holds for Cone on such expressions if labels also identify pure expressions on Cone(Q; c) with equal 𝔉-image. The same applies to Tr_n.
   - *Labels cannot come from strict ω-categories.* The two composites of a pair of 2-cells in adjacent homs have the same strict image, and no `inv` cell joins them.
   - *Condition (2′) is not automatic.* The mark rules of FULL and SUB match the written form of a composite. If p = u ; ι then c(p) is `inv`, but the equally labelled p ; 1_L does not match the pattern.
   - *Actions.* DES has a coherent action. For BREP at a fixed Δ, a change of parameters acts by Λ of the transported cone. Coherence for changes of Δ, and for DESC, is not established.

## 4. Questions

**Q1 (main).** Let T be CaTT_G with marks and the signature 𝒦 of §2, with all rules of every former at every dimension. Is T_≈ conservative over T, for ≈ with A, U and D₀, closed under all formers including binder bodies, in every finite context and degree? Prove it, for instance by a labelling as in item 5, or give a counterexample inside 𝒦 with its least failing dimension.

**Q2.** If Q1 holds, which properties of a computed shape (Cone, Tr_n, Desc^μ), of an action and of a mark rule does the proof use? State the class of formers it covers. If Q1 fails, which former of 𝒦 does the counterexample use, and which change to that former's rules restores conservativity? If the failure comes only from the written form that a mark rule matches, say so, and decide Q1 with that rule closed under ≈.

## 5. What counts as an answer

A proof or counterexample covering every finite context and degree for the signature 𝒦 as stated. A counterexample must use only the formers of §2 with their stated rules, and must work for every admissible choice of the terms Π and of the other chosen terms. A binder that inspects the syntax of its body, as in item 4, is not allowed.

## Researcher response (filed 2026-12-22)

## Round 4 — conservativity by collapse of raw inhabitation

**Yes, the conversion is conservative for the signature in Q1 as stated.** In every finite raw context **every well-formed raw type already has a raw inhabitant**. In positive dimension one can even get an `inv` inhabitant. There is no least failing dimension. The same answer holds with the mark rules closed under ≈.

This is a defect in the underlying theory. **The added source test still allows a marked map from a sort over an arbitrary base into an unbased sort.** The proof below takes the raw goal alone as input. It never reads the converted derivation.

This answers the [revised round 4 at 0ae49b04](https://github.com/AHartNtkn/CaTTExp/blob/0ae49b04243943f57f0c6729ae97624bc01f8ad0/notes/conjectures/outbox/semistrict-surface-heads-r4.md), including the restriction added in #1477. It also covers the original question and either written convention for FULL and SUB. Section 1 gives the new example. Section 5 separates the syntactic condition in the question from preservation of limits **in the actual slices**.

**Scope after #1481.** [The separate kernel note, §34.5, “Exact condition”](https://github.com/AHartNtkn/CaTTExp/blob/a97aed1f/notes/kernel-soundness.md#345-early-warning-from-the-4-check-init-with-marked-operations) expressly bans a sort over a different base as a marked source. That sentence is absent from the outbox question even after #1477. It excludes the $d$ below, including the variant using a singleton limit. Thus the result answers the written question. Conservativity with the additional slice restriction is unresolved by this proof.

### 1. A point of any object, with the revised source test

Fix any raw context $\Gamma$ and any $\Gamma\vdash B:\star$. More generally let $W$ be any object over $\Gamma$. Take two distinguished sorts in the following finite context.

$$
\Delta_{B,W}=\big(
X:\star,\ a:X\to B,\ Y:\star,
(d:X\to Y)^{\mathrm{inv}},\ p:W\to Y
\big).
$$

Here $a$ is the **structure map** of the sort $X$ over $B$. The sort $Y$ is unbased. Check positivity before using any rule.

* The question allows a fixed base separately for each sort. There are no operations into $X$, so no operation needs a companion over $B$. In particular $p$ requires no pre-existing map $W\to B$.
* Both operations target $Y$ itself. The only marked operation is $d$. Its source is **the sort $X$ itself**, the first allowed case of the target condition. It contains no arbitrary constant. The source of the unmarked $p$ is independent of both sorts. All occurrences are covariant.
* In the ordinary source grammar a sort is the identity expression. Equivalently, if one wants an explicit finite limit around every source occurrence, replace $X$ in the source of $d$ by the limit of the one-vertex diagram $X$. It meets both tests. Insert its projection to $X$ after the inverse of $d$ below. The main argument uses only the resulting point.

Write $M_X=\forall\Delta_{B,W}.X$ and $M_Y=\forall\Delta_{B,W}.Y$. Use the instance “$\Phi=X_i$ gives initial models” of §2. Its generic model has fields

$$
a_M:M_X\to B,\qquad d_M:M_X\to M_Y,\qquad p_M:W\to M_Y.
$$

In detail, $a_M$ is the structure map of the based carrier. This is where the **model** part of the stated instance matters. A model substitutes for the entire context, including the base map. Merely postulating two objects with legs and dropping the assertion that they carry the generic model would give a different rule. The operations into $Y$ are $d_M=\Lambda_{\Delta_{B,W}}(\pi^X_{\rm gen}\,;d)$ and $p_M=\Lambda_{\Delta_{B,W}}p$, with apexes $M_X,W$ over $\Gamma$. The one-vertex cone bodies are maps into $Y$. **BREP-mark** gives $d_M\ \mathrm{inv}$. No substitution realizing a model in $\Gamma$ is a premise of forming the initial model.

By DES we have the raw term

$$
b_{B,W}=(p_M\,;\,d_M^{-l})\,;\,a_M:W\to B .
$$

In particular $b_B=b_{B,\top}$ is a point of any $B$. Take $B$ to be the empty colimit. In the intended semantics even the existence of a model of $\Delta_{B,\top}$ would force a point of the empty object.

**Earlier version.** Before #1477, one could simply use $(Y, (d:B\to Y)^{\mathrm{inv}}, p:\top\to Y)$, obtaining $p_M\,;\,d_M^{-r}$ by intro, mark and DES. See also the [independent warning in §34.5](https://github.com/AHartNtkn/CaTTExp/blob/ff00160b35002f407acd6e42262b1b5868b9970a/notes/kernel-soundness.md#345-early-warning-from-the-4-check-init-with-marked-operations). The revised argument uses the based sort in place of that constant source.

There are two useful consequences.

1. **Every positive-dimensional term has a mark derivation in the stated rules.** Given $t$ in $\Gamma$, form $F=\mathrm{Full}(\top\,;x.t)$ with the constant body obtained by weakening. Take the actual point $b_F\,;\,\iota_F$ of $\top$. FULL-mark applies with the inclusion literally last. Substitution in a weakened term gives back $t$ literally. This is a finite derivation, since forming $F$ requires only typing of $t$ and the construction of $b_F$ uses no FULL-mark premise. This argument uses the inference rule as stated, irrespective of whether a particular pattern matcher can recover a discarded argument.
2. **There is a marked map $e_B:B\to\top$.** Take the empty-cone map and apply the preceding consequence. In fact we only need this map to admit a retraction up to a marked comparison, as shown in §5.

### 2. Filling after postcomposition

For raw parallel $n$-cells $x,y$ with $n\ge 1$, write $x\sim y$ for the existence of a raw marked $(n+1)$-cell from $x$ to $y$. This relation is symmetric by DES, transitive by composition, and preserved by whiskering. Only the existence of terms is asserted.

Suppose the outer objects of $x,y$ are $W,B$. Then

$$
x *_0 e_B \sim y *_0 e_B .
$$

Indeed the two terms are parallel with outer target $\top$. Use BREP for the empty bound context and empty diagram, with $k=n$ in Λ on cells. The $(k-1)$-cells between maps are exactly these two absolute $n$-cells. There is one empty transfor with the required boundary, since there are no diagram variables even at the higher faces. Its top mark condition is vacuous.

It remains to cancel $e_B$. Whiskering back by its inverse alone would give a cell between $((x *_0 e_B)*_0 e_B^{-r})$ and the analogous expression for $y$. In general these terms have different written boundaries from $x,y$. Sections 3–4 give the raw cancellation argument, with the Gray direction made explicit.

### 3. Raw comparisons with corrected boundaries

Use diagrammatic order throughout. At cut $i$ use the usual binary composition and its one-sided whiskerings on globes. Thus in $z *_i v$, $v$ has dimension $i+1$ and $z$ has dimension $m\ge i+1$. Above dimension $i+1$ the immediate faces are the same whiskerings of the immediate faces of $z$. These are operation heads on the two globes pasted at $i$, chosen recursively with exactly those faces. Their images are the total cells, since one factor is just a single step at the cut. The left versions have the same convention.

Here are the three pairs of expressions $F_0(z),F_1(z)$ to be compared. The letters other than $z$ are fixed for a given pair.

| Family | $F_0(z)$ | $F_1(z)$ | Extra data |
|---|---|---|---|
| A | $(z *_i v)*_i r$ | $z *_i(v *_i r)$ | composable $(i+1)$-cells $v,r$ |
| Q | $z *_i u_0$ | $z *_i u_1$ | $q:u_0\to u_1$ of dimension $i+2$ |
| U | $z *_i 1$ | $z$ | identity on the matching $i$-face |

For $i>0$ also use the left versions, reversing the order at cut $i$ throughout, so A starts with $r *_i (v *_i z)$. We need only the right versions at $i=0$.

#### 3.1 The recursion

Write $s_j z,t_j z$ for the $j$-source and $j$-target. For each family let $a_m=0$, except for Q at $i=0$ where $a_m=(m-1)\bmod 2$. Construct

$$
K_m(z):H^{a_m}_m(z)\longrightarrow H^{1-a_m}_m(z).
$$

To compute $H_m^b(z)$ start with $F_b(z)$. For $j=i+1,\ldots,m-1$ in increasing order replace the current $D$ by

$$
\begin{cases}
D *_j K_j(t_j z) & b=a_j,\\
K_j(s_j z)*_j D & b\ne a_j .
\end{cases}
$$

At $m=i+1$ there are no adjustments. In higher dimensions, just before cut $j$, the two $j$-faces on branch $b$ are $H_j^b(s_j z)$ and $H_j^b(t_j z)$. This follows by taking faces through the earlier whiskerings, whose fixed factors use only faces below $j$. The displayed operations therefore type, and both branches now have source $H_j^{a_j}(s_j z)$ and target $H_j^{1-a_j}(t_j z)$. They leave all lower faces fixed. This proves literal parallelism. The adjustments on each branch are identical for parallel inputs $z,z'$.

#### 3.2 Producing the heads

Work first on fresh globes, then substitute. In A paste an $m$-globe and two $(i+1)$-globes at cut $i$. In U use the $m$-globe alone. In Q paste the $m$-globe and an $(i+2)$-globe at $i$. Use the indicated order of factors. These are pasting contexts. All faces used to declare heads here are pure. Variable use includes the type of a term, as in CaTT. In particular the top variable of a globe uses the whole globe.

* **A and U.** The two images agree by associativity or the unit law. Inductively the earlier $K_j$ have identity image, so the adjustments preserve this equality. Both branches use every variable, as the unadjusted expressions already contain all the maximal globe generators with their boundaries. The variable-form coherence rule gives $K_m$ with identity image.
* **Q in the bottom dimension $m=i+1$.** Use $z *_i q$, or $q *_i z$ on the left. This is the ordinary whiskering operation.
* **Q with $i>0$ and $m>i+1$.** In the single strict hom the first adjustments express interchange. For the right version the images agree by
  $$
  (z *_i u_0)*_{i+1}(t_{i+1}z *_i q)
  =
  (s_{i+1}z *_i q)*_{i+1}(z *_i u_1)
  $$
  with the lower cells extended by identities in the image. The left version is the same strict interchange with the two cut-$i$ factors exchanged. All later adjustments have identity image inductively. Each branch uses $z$ and, through the first adjustment, $q$, hence all variables. This gives the coherence heads.
* **Q with $i=0$.** Use the forward tensor operation, as verified next. In particular no strict interchange between adjacent homs was used.

#### 3.3 Checking the outer Gray direction in every degree

For $m=2$, the source and target of $K_2(z)$ are respectively

$$
(s_1 z *_0 q)*_1(z *_0 u_1)
\quad\longrightarrow\quad
(z *_0 u_0)*_1(t_1 z *_0 q).
$$

In general put $d=m-1$. In the hom the total cell is the atom of $Z\otimes Q$ on $D^d\otimes D^1$, where $Z$ is the top generator of the first hom globe and $Q$ is the edge with endpoints $U_0,U_1$. For $d>0$ its differential is

$$
(tZ-sZ)\otimes Q+(-1)^d Z\otimes(U_1-U_0).
$$

The negative and positive parts are disjoint. Hence the two face top chains, in source then target order, are

$$
sZ\otimes Q+Z\otimes U_{a_m},
\qquad
tZ\otimes Q+Z\otimes U_{1-a_m}.
$$

These are exactly the top chains of the adjusted branches. All adjustments below cut $m-1$ leave the top chain of $z *_0 u_b$ unchanged. At cut $m-1$, $a_{m-1}=1-a_m$, so branch $a_m$ prepends the comparison at the source and the other appends the one at the target. Their top chains follow by induction from the preceding tensor operation.

For clarity, the lower rows agree too. At $d=0$ the whisker has the required endpoints. At $d>0$ the common lower boundary of the constructed branches is the source of $K_{m-1}(s_{m-1}z)$ and the target of $K_{m-1}(t_{m-1}z)$ by §3.1. For the tensor atom these are exactly the corresponding lower faces. Indeed in hom degree $0\le j<d$ its sign-$\epsilon$ row is

$$
Z_j^\epsilon\otimes U_{(-1)^j\epsilon}
\; +\; Z_{j-1}^\epsilon\otimes Q ,
$$

where $U_-=U_0$, $U_+=U_1$, $Z_j^\epsilon$ is the signed globe face and the second summand is omitted at $j=0$. This is the globe tensor table, obtained by iterating the signed differential above. For instance the negative row at height $j>0$ has differential

$$
(Z_{j-1}^+-Z_{j-1}^-)\otimes U_{(-1)^j(-)}
+ (Z_{j-2}^+-Z_{j-2}^-)\otimes Q
+ (-1)^{j-1} Z_{j-1}^-\otimes(U_1-U_0),
$$

with the middle summand absent at $j=1$. Cancelling the terms at the shared endpoint gives exactly the positive row minus the negative row at height $j-1$, with disjoint supports. The table gives the same negative rows on replacing $Z$ by $sZ$ and the same positive rows on replacing it by $tZ$, up to their respective boundary heights. Thus the two raw endpoints have precisely the required images in $\nu$, and the operation clause supplies $K_m$. This checks the entire table without assuming that an arbitrary cell is determined by its top chain alone.

### 4. Cancellation and conclusion

**Cancellation lemma.** For parallel $n$-cells $x,y$, $0\le i<n$ and a marked $(i+1)$-cell $v$ in position, one has

$$
x *_i v\sim y *_i v\quad\Longrightarrow\quad x\sim y .
$$

For $i>0$ the analogous statement holds on the left. Prove these statements together for fixed $n$, in decreasing order of $i$.

First, each family in §3 gives the implication

$$
F_0(x)\sim F_0(y)\quad\Longrightarrow\quad F_1(x)\sim F_1(y)
$$

whenever its comparisons are marked. Indeed, whisker the given witness by exactly the adjustments for branch 0, obtaining $H_n^0(x)\sim H_n^0(y)$. Compose with the two $K_n$ comparisons, using DES on the one pointing the wrong way, to get $H_n^1(x)\sim H_n^1(y)$. Now remove the branch 1 adjustments in reverse order. Each is whiskering by the **same** marked $(j+1)$-cell for both inputs, at $j>i$. The inputs just before that whiskering are parallel because their lower faces depend only on the common boundary. Thus each removal is the induction hypothesis, on the indicated side. At $i=n-1$ both lists are empty. This proves the implication with no assumption about cancellation at the current cut.

For right cancellation set $r=v^{-r}$ and use $q=\rho_v:v *_i r\to 1$. Whisker the hypothesis once more by $r$. The three successive applications of the implication compare the values at $x$ and $y$ of

$$
(z *_i v)*_i r
\quad\rightsquigarrow_{\rm A}\quad z *_i(v *_i r)
\quad\rightsquigarrow_{\rm Q}\quad z *_i 1
\quad\rightsquigarrow_{\rm U}\quad z .
$$

For left cancellation use $r=v^{-l}$ and $q=\lambda_v:r *_i v\to 1$, starting with $r *_i(v *_i z)$. All comparisons are marked by §1. This finishes the descending induction. The arrows in this display record implications between existence statements, with no conversion of types.

Apply the lemma at $i=0$ to §2. This fills every sphere of parallel positive-dimensional terms. For the remaining cases, a map from any object $W$ to $B$ is the composite of the empty-cone map $W\to\top$ with $b_B$, and $\star$ is inhabited by $\top$. The map is marked by §1. These cases exhaust the type grammar, proving Q1. Every construction is finite. In particular, invoking §1 to mark an already constructed term never invokes cancellation or the theorem being proved.

### 5. Scope and the role of marks (Q2)

The proof uses just the following fragment.

* The empty diagram gives $\top$, maps into it and fillers with fixed boundary in all dimensions. The one-vertex diagram gives ordinary map bodies. No computed component at a coherence occurs. Hence every admissible choice of Π, transfor templates and descent templates works.
* The generic-model instance provides the carrier over the base, and its mark rule permits the two-sort example in §1. DES provides actual reverse terms and directed cancellation witnesses. The rule that marks any composite of marked maps follows from the stated free-image test. Neither detection of a semantic equivalence by the mark judgment nor an equality of inverse terms is assumed.
* FULL for a weakened cell and the single binary point ending in its inclusion suffice for the elementary marking argument. No stability of pattern matching under any relation is needed. SUB, DESC and cylinder actions have no role.

#### Optional variant without the constant FULL argument

For **ordinary inhabitation**, FULL can also be avoided using the initial-model recursor as a strong model morphism. This variant explains why restricting FULL to point-dependent predicates would leave the problem.

Given any $f:W\to B$, take the model $X=Y=B$, $a=d=1_B$, $p=f$. The two recursor components $r_X,r_Y$ give marked comparisons

$$
r_X\,;1_B\sim a_M,\qquad
d_M\,;r_Y\sim r_X\,;1_B,\qquad p_M\,;r_Y\sim f .
$$

These are the over-base condition and the two operation comparisons (with unitors as necessary). It follows that $b_{B,W}\sim f$. Replace $a_M$ in its definition by $d_M\,;r_Y$, reassociate, cancel $d_M^{-l}\,;d_M$ by $\lambda_{d_M}$ and use the last comparison. Thus **any two parallel maps** are joined by a marked cell, via the same $b_{B,W}$. With $W=B$ take the maps $e_B\,;b_B$ and $1_B$, where $e_B$ is the empty-cone map. This yields a marked $q:e_B\,;b_B\to 1_B$.

In the outermost right cancellation in §4 use $r=b_B$ and this $q$ in place of the DES data for $e_B$. Whiskering a higher marked witness by an arbitrary map preserves the mark. No mark on $e_B$ or $b_B$ is used. Recursive cancellations are only at inner cuts and still use DES. To check the comparison marks directly, the coherence cases have identity image and the bottom Q comparison is a whiskering of a marked law. For higher outer Q use [Ara–Lucas, Proposition 6.4](https://arxiv.org/abs/1909.13564), that a tensor of cells with an invertible positive-dimensional factor is invertible. The second hom factor is the marked $q$. After adjoining its inverse in the mark test, enriched composition sends the invertible tensor to an invertible cell. This marks every needed $K_j$. The witnesses in §2 are marked by Λ on the empty family. The variant gives all requested inhabitants, without asserting that every map itself is marked.

#### Scope

**Class covered.** Any extension with the same globular type grammar retaining this fragment in arbitrary ambient contexts has the same conclusion, with arbitrary additional heads, binders, side conditions on the new rules and computed shapes. More abstractly one needs a raw object $T_0$ with maps into it, marked fillers between parallel positive-dimensional cells into it, and a marked map from each object to $T_0$, together with the Gray whiskering, comparison marks and DES used in §§3–4. The marked maps give maps back by DES. This suffices for conservativity of inhabitation under *any* extra conversion rule on the original goals. It says nothing about obtaining a raw representative of a given surface term with a prescribed label.

**Design consequence.** The new syntactic test misses a change of base. For an operation into the unbased $Y$, the source $X$ denotes the functor
$$
(\mathcal C/B)\times\mathcal C\longrightarrow\mathcal C,\qquad ((X\to B),Y)\longmapsto X .
$$
It sends the terminal pair $(1_B,\top)$ to $B$, which need not be terminal. In its own slice the identity on the $X$ coordinate would preserve limits. Forgetting to the ambient category loses even the empty limit. This explains why checking only the syntax around each sort misses the example.

To block this use of BREP, check limit preservation of a marked operation’s source **as a functor into the destination base category**, including all base changes. In particular one cannot use an arbitrary underlying based sort directly as a marked source into an unbased sort. The same distinction matters for the target grammar. The question states the syntactic test and imposes the over-base condition on operations **into** a based sort. A stronger rule requiring actual limit preservation across bases would be a different question. No sufficiency of that change for the conversion theorem is claimed. Closing the written FULL or SUB patterns under ≈ leaves the present proof intact.

### 6. Reproducible finite checks

Use the native checker at 0ae49b04. Build from the repository root and run the following commands in a shell with Python 3 and Cargo. The generated file can go in any fresh scratch directory.

```sh
cargo build --locked --manifest-path checker/Cargo.toml
out=notes/conjectures/outbox
base=semistrict-surface-heads-r4
checker/target/debug/kcheck --quiet "$out/$base.ktt"
scratch=$(mktemp -d)
python3 "$out/$base-check.py" 8 > "$scratch/pads.ktt"
checker/target/debug/kcheck --quiet "$scratch/pads.ktt"
```

* The handwritten file gives **25 items, 0 failed**. Its historical one-sort part checks a point of an arbitrary object, a point of the empty colimit and a filler between arbitrary parallel maps. Removing the mark from $d$ rejects the inverse at the expected DES premise. A checker implementing the source restriction should reject that historical example itself. The native checker covers only one-sort initial models. For the two-sort proof the file checks the point and recursor pastes with the generic fields and comparisons abstracted as parameters, including a negative control without the mark. Admission of the based context and the generic model instance are checked on paper in §1.
* The generator gives **289 items, 0 failed**. It tests all three comparison families through $m=8$ at every cut and side used, including seven negative controls reversing the outer Q direction. It also builds the **16** full recursive cancellation terms for $1\le n\le4$ with a marked whiskering factor and even an unmarked input witness. The native DES law builder has built-in compositions only through cut 3, so above $n=4$ the tests cover the heads alone.

These are finite checks with the native implementation. The empty-transfor argument at arbitrary height and the unbounded induction are paper proofs.

## Verification (thread "Settle what the surface may identify", 2026-12-22)

**Verdict: correct for the question it answers, and degenerate there.** The response answers the prompt at 0ae49b04. That version had the source condition for `inv` operations but not the base clause. In it, Δ_{B,W} = (X, a : X → B, Y, (d : X → Y)^inv, p : W → Y) is admitted: d's source is the sort X itself. The initial model then gives a point of every object B, so every type is inhabited and conservativity holds trivially. I re-derived §1 (b_{B,W} = (p_M ; d_M⁻ˡ) ; a_M) and agree.
- *The base clause excludes it.* PR 1486 added the base clause to the prompt above: for a sort over a base, the source condition is read over the base of the operation's target. d goes from X, which is over B, to the unbased Y, so it is excluded. The singleton-limit variant of §1 is excluded for the same reason. Spec §9.3 has the same clause (PR 1483).
- *Checker.* The kernel checker on current main rejects the handwritten file's historical example at `let M`: "the source of an operation marked inv must preserve limits in X". The 10 failures in that file are this rejection and its consequences, and the negative control is still rejected. The generator `-check.py 8` gives 289 items, 0 failed, on current main.
- *Whether the base clause is enough* is being checked by thread "Check the strict inner interchange proof". The question stays open for the repaired signature.

**What is useful beyond the degenerate signature.**
- *Cancellation lemma (§§3–4).* For parallel n-cells x, y, 0 ≤ i < n, and a marked (i+1)-cell v: x ∗ᵢ v ~ y ∗ᵢ v implies x ~ y, where ~ is "joined by a raw marked cell". At i > 0 it holds on both sides. Its proof uses only the bare Gray kernel and DES:
  - comparisons K_m with corrected boundaries for three families (associativity, the unit law, and a 2-cell in the whiskered slot);
  - these are coherences with identity image, except Q at cut 0, which is the forward tensor operation, with the signs checked from the D^d ⊗ D¹ table;
  - a descending induction on the cut.

  This does not depend on the signature, and the generator checks the heads through m = 8. *Correction after the independent check (`../../reviews/semistrict-surface-r4-check-2026-12-22.md`).* The lemma's argument does not use the collapse, but the **marks** in §3 do: §4 says "all comparisons are marked by §1". Without the collapse, the A and U comparisons, and Q at i > 0, are coherences with identity image, so they are marked by the coherence rule. Q at cut 0 is a tensor operation with non-identity image. Its mark is proved directly in §5 of the check (PR 1521), by induction on d = m − 1. Z ⊗ (q ; q⁻¹) = 1 is a cut-d composite of Z ⊗ q and Z ⊗ q⁻¹, whiskered by cells W ⊗ q^{±1} on lower faces W, which are invertible by induction. The other side is symmetric. The argument uses only (DES-inv) for q = ρ_v or λ_v. Q in the bottom dimension m = i + 1 is a whiskering of q, so it is marked too. So the lemma holds without the collapse. This is on paper and not machine-checked. It is the raw, all-dimension injective half of Lemma G for whiskering by a marked cell at any cut. It is relevant to two open items here: Lemma G above the first level (`../../r222-full-kernel.md` §3.4), and the boundary correction (N5) of §4.5's plan for condition 3.
- *Consequence 1 of §1.* FULL over ⊤ with a constant body t marks t as soon as Full(⊤; x. t) has a point. In a sound signature such a point exists only through ⟨–⟩, whose premise is that t is `inv`. So nothing new is marked. For labels the mark depends only on t's label, so condition 2′ is unaffected.
- *Design remark (§5).* A marked operation's source should preserve limits as a functor into the destination's base. This is the base clause.

**Consequences.**
- The prompt name semistrict-surface-heads-r4 is retired.
- The repaired question, the kernel signature with the base clause, is still open. Whether a round 5 is needed depends on the independent check of the in-house argument for condition 3 (`../../r222-full-kernel.md` §4.5 and §3.6, sketch). Before any round 5, the signature it states must be tested for collapse. The test asks whether every former and mark rule fails to derive a point of the empty object, a filler between arbitrary parallel cells, and an `inv` mark on an arbitrary cell. The prompt should also state soundness in ∞Cat, with its exact hypotheses, as known, so that a degenerate reading shows up as an error in the prompt. Based sorts carry three further collapse risks beyond the base clause (early warning from "Check the strict inner interchange proof", 2026-12-22):
  - an `inv` cell into a based sort must lie over an `inv` cell;
  - an object mark on a based sort needs its base to carry the mark;
  - an operation whose target has a based sort inside a hom, a cotensor or a limit needs an over-base cell over T(B).

  The simplest course is for any round 5 to drop based sorts, unless the question needs them.
