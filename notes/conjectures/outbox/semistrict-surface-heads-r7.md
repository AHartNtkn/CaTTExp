# Conservativity of semistrict conversion over a Gray-enriched type theory with binders

The question is whether one type theory T for weak ω-categories, given in full in §§1–2, stays conservative when it gains a conversion rule along associativity, unit and whisker-distribution laws. §3 lists what is known. §4 describes a reduction and the steps it leaves. §5 has the questions, §6 says what counts as an answer.

## 1. The base theory

### 1.1 CaTT_G

**CaTT** is Finster–Mimram's type theory for weak ω-categories (*A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv:1706.02866).
- Contexts are finite computads, written as lists of typed variables.
- Types are ⋆ or `t →_A u`.
- Terms are variables, `coh_{Δ, A}[σ]` (Δ a pasting context, A = `t →_B u` a type over Δ, σ : Γ → Δ a substitution) and the further term formers of §2.
- There is no definitional equality. Types are compared syntactically, and substitution is the only operation on terms.
- f ; g is the composite with f first, and g ∘ f is the same composite. Whiskering is written ▹ and ◃, and ∗ₖ is composition along a k-cell.

**The Gray variant CaTT_G.**
- Every pasting context decomposes uniquely as Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, with objects a₀, …, aₙ. Let 𝔉(Δ) be the free category on Δ enriched in strict ω-categories with the lax Gray tensor. Its homs are 𝔉(Δ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ). Here ν and λ are as in Steiner (*Omega-categories and chain complexes*, HHA 6, 2004), and ⊗ is the Ara–Maltsiniotis tensor.
- A term t over Δ built from variables and coherences has an image ⟦t⟧ ∈ 𝔉(Δ). τ_Δ is the total cell.
- The coherence rule:
```
Δ ⊢ps     Δ ⊢ t →_A u     Δ and t →_A u head-free     SC(Δ, t →_A u)     Γ ⊢ σ : Δ
───────────────────────────────────────────────────────────────────────────────────── (coh)
                     Γ ⊢ coh_{Δ, t →_A u}[σ] : (t →_A u)[σ]
```
  - *Head-free:* no term former of §2 occurs in Δ or in t →_A u, at any depth, except the destructors of (DES), which are read through their cell argument. Anything may occur in σ.
  - *SC* holds in either of two cases. *Coherence:* ⟦t⟧ = ⟦u⟧, and t and u each use every variable of Δ. *Operation:* ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ.
- In 𝔉, composition is strictly associative and unital, and interchange inside a hom is strict. The interchanger of cells in adjacent homs is a non-invertible generator: for whiskerable 2-cells α : f ⇒ f′, β : g ⇒ g′ across an object, there is a cell (f ◃ β) ; (α ▹ g′) → (α ▹ g) ; (f′ ◃ β), and no term has the reverse type.
- Only (coh) asks for a pasting context. Any other finite context Γ may be used as a base: a diagram over Γ is a substitution out of Γ.

### 1.2 Marks and evidence

**Cell marks.** Terms carry judgments `t m`, for marks m. The two built-in cell marks are:
- `t inv`: t is invertible;
- `t ps` (pseudo): for t of hom-dimension hd(t) := dim t − 1 ≥ 1, the Gray cell y ⊗ t is invertible for every y of positive hom-dimension composed before t.

A declared variable may carry marks, and a substitution must preserve them: x[σ] must have every mark of x, by the judgment or by evidence.

**Rules for `inv` and `ps`.**
```
(mark)      (x : A)^m ∈ Γ                                ⟹  x m
(DES)       t : u → v,  t inv (or by evidence)           ⟹  t⁻ˡ, t⁻ʳ : v → u,   λ_t : t⁻ˡ ; t → 1_v,   ρ_t : t ; t⁻ʳ → 1_u,   λ_t, ρ_t inv
(DES-inv)   t inv                                        ⟹  t⁻ˡ, t⁻ʳ inv
(COH)       ⟦coh_{Δ,A}⟧ has m in F(Δ, μ_γ)               ⟹  coh_{Δ,A}[γ] m
(LIFT-inv)  v a lift of θ (§2),  θ inv                   ⟹  v inv
```
- There are no equations on the destructors. A cell that has an inverse up to invertible cells need not be `inv`.
- F(Δ, μ_γ) is 𝔉(Δ) with an inverse adjoined for every variable that γ sends to an `inv` cell, and with the cells of hom-dimension ≥ k into every `grpd_k` object (below) inverted. (COH) is applied through decidable clauses. For a generator g = x₁ ⊗ … ⊗ xₙ of 𝔉(Δ), with dᵢ the dimension of xᵢ in its hom, and g *top* if its dimension is maximal:
```
(COH-inv)   coherence case                                                   ⟹  coh[γ] inv
(OP-inv)    operation case,  g[γ] inv for every top g                        ⟹  coh[γ] inv
(OP-ps)     operation case,  hd ≥ 1,  and for every top g:
            g[γ] inv, or some xⱼ[γ] ps with dⱼ ≥ 1                           ⟹  coh[γ] ps
(INV-fac)   some xᵢ[γ] inv with dᵢ ≥ 1                                       ⟹  g[γ] inv
(INV-obj)   all dᵢ = 0 and every xᵢ[γ] inv                                   ⟹  g[γ] inv
(PS-fac)    some xⱼ[γ] ps with dⱼ ≥ 1,  and some i < j with dᵢ ≥ 1           ⟹  g[γ] inv
(INV⇒PS)    t inv,  hd(t) ≥ 1                                                ⟹  t ps
(OBJ-k)     t has 0-target C,  C grpd_k,  hd(t) ≥ k                          ⟹  t inv
(OBJ-seg)   some p < m with Σ_{p<h≤m} dₕ ≥ k and the 0-target of xₘ[γ] grpd_k  ⟹  g[γ] inv
```
- Every comparison cell of a former in §2 is `inv`.

**Evidence.** `t inv` is not closed under giving explicit inverse data, since then it would not be decidable. *Evidence* covers that case. It is a finite tree, checked structurally:
- t is `inv`; or
- there are s, s′ : v → u and cells l : s ; t → 1_v and r : t ; s′ → 1_u, with evidence for l and r; or
- t = coh_{Δ, A}[σ] satisfies a clause above once the entries of σ that have evidence are marked; or
- a finite certificate of an infinite tower of inverses; or
- t's mark is transported from t₀'s along an invertible cylinder (*conjugation*, below); or
- (DES) and (DES-inv) applied to evidence.

Every premise that asks for a mark accepts evidence, including the premise of (DES), and so does substitution into a marked variable.

**Schemes.** `inv` and `ps` are instances of one form, a *scheme*: a finite marked extension of a context with a generic cell, read coinductively (`inv` is "∃ s, s′, l, r with l, r again `inv`"). A user may declare others. Every scheme has the rules (S-mark) (a marked variable carries it), (S-proj) (its existential clauses can be projected out), (S-intro) (clause cells with evidence give the mark), substitution, and (S-conj): if t has P by evidence and c : t ⇝ t′ is a cylinder all of whose cells are `inv` by evidence, then t′ has P. A user scheme gets closure or entailment rules only through a checked finite certificate.

**Object marks.** These are notation for data over the sub-objects of §2:

| Mark | Meaning | Datum |
|---|---|---|
| C `grpd_k` (k ≥ 1) | every cell into C of hom-dimension ≥ k is invertible | s_C : C → Sub(C; ∅, …, ∅; inv) (the k-core, §2) and an `inv` cell ι ∘ s_C ⇒ 1_C |
| C `linv_p` (p ≥ 1) | every cell of C of dimension d, 1 ≤ d < p, is invertible | the same over Sub(C; inv, …, inv; ∅) |
| C `trunc n` (n ≥ −2), written `C : ⋆^{≤n}` | every cell into C of level > n is invertible and has a filler | §2, (T-hom-pt) |

They are closed under trunc n ⇒ trunc n′ (n ≤ n′), trunc n ⇒ grpd_k (k ≥ n+1), grpd_k ⇒ grpd_k′ (k ≤ k′), grpd_1 ⇒ linv_p, and linv_p ⇒ linv_p′ (p′ ≤ p).

### 1.3 Cylinders and actions

**Invertible cylinders.** For a context Δ, Cyl(Δ) has two copies Δ⁰, Δ¹ of Δ and, for each variable x of Δ, a cell x̃ marked `inv`:
- for an object x, x̃ : x⁰ → x¹;
- for f : x → y, f̃ : f⁰ ; ỹ → x̃ ; f¹;
- for a higher cell, x̃ fills the square formed by x⁰, x¹ and the cylinder cells of its boundary, whiskered and composed by the standard coherences (Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types*, arXiv:2501.11620).

ι⁰, ι¹ : Cyl(Δ) → Δ are the two ends. The **reflexivity cylinder** ρ_Δ : Δ → Cyl(Δ) sends x⁰ and x¹ to x and x̃ to the canonical invertible comparison of its type (for f : x → y, the unitor comparison f ; 1_y → 1_x ; f). Cylinders compose, componentwise by the standard coherences. A *change* of the parameters of a rule is an invertible cylinder on them.

**Actions.** A term former h has a **coherent invertible cylinder action** if it assigns to every cylinder C on its arguments (and bodies) a term h̃[C] such that:
- (C1) h̃[C] is a cylinder from h at ι⁰ to h at ι¹, and is `inv`;
- (C2′) h̃[ρ] is joined to the reflexivity cylinder of h by an `inv` cell;
- (C3) for composable C, C′ there is an `inv` cell h̃[C] ∗ h̃[C′] ⇒ h̃[C ∗ C′];
- (C4) for an `inv` cell Θ : C ⇒ C′ between cylinders with the same ends there is an `inv` cell h̃[Θ] : h̃[C] ⇒ h̃[C′], and likewise in every dimension;
- (C5) the cells of (C2′)–(C4) satisfy the coherences of a weak functor, witnessed by `inv` cells in every dimension;
- all of these data commute with substitution.

When the output type of h mentions other formers, the two sides of (C2′)–(C4) are compared after pasting with those formers' cells. A former has **fibre uniqueness (FU)** if, in addition, its outputs over a change of premises are unique: for every change C of premises and every two outputs over C with the same comparison to h at the ends, there is an `inv` cell between them, and the same relative to any boundary in every dimension. Equivalently, the map from output data with their comparisons to premise data with their changes has contractible fibres.

## 2. The formers

### 2.1 Operation symbols and opaque definitions

An operation symbol h has an arity context Γ_h and a type A_h:
```
(op)    Δ ⊢ σ : Γ_h   ⟹   Δ ⊢ h[σ] : A_h[σ]
```
The operation symbols are (DES)'s destructors, the witnesses of (T-hom-pt) and (T-init) (§2.6), and the symbols of (DESC) and (LOC-fib) (§2.5).

An **opaque definition** o is an operation symbol with an arity Δ_o, a type B_o and marks M_o, admitted once from a body b_o with Δ_o ⊢ b_o : B_o and the marks M_o. No rule reads the body, so o[σ] is not identical to b_o[σ], and no cell joins them. Its rules are (op) and (opq-mark): o[σ] m for every m ∈ M_o. Unfolding every o[σ] to b_o[σ] maps each derivation to one without o.

### 2.2 Positive contexts

A positive context Δ over Γ has *sorts* X₁, …, X_m, each over a fixed *base* object, and comes with a **base model** t_Δ, a model of Δ over Γ. F[t] is F with t_Δ substituted. Two classes of object expressions over Δ are used:
```
F lim    fixed objects, sorts, ⊤; finite limits; homs Hom_F(x, y) at points; cotensors and lax cotensors by fixed objects; Sub(F; π)
F acc    all of these, and colimits, ⊗, ×, and μΔ′ when the sorts of Δ occur in Δ′ only in sources of
         entries not marked inv or grpd_k, covariantly, by acc
```
In Hom_F, the cotensors and Sub(F; π), F is `lim`, except that `acc` allows F `acc` in homs and cotensors. Every `lim` object is `acc`. Δ is built from three kinds of entry:
```
(SORT)   B : ⋆ over Γ                                                      ⟹  X : ⋆,  p : X → B                     t := (B, 1_B)
(OP)     S acc,  T lim,  d♭ : S[t] → T[t] over Γ                           ⟹  d : S → T,  d° : d ; T(!) ≅ s         t := d♭
(CELL)   S acc,  T lim,  u, v parallel (k−1)-cells S → T over Δ,
         β♭ : u[t] ⇒ v[t] over Γ                                           ⟹  r : u ⇒ v,  r° : r ▹ T(!) ≅ β         t := β♭
```
Here ! is the map from the generic model to t_Δ, s : S → T[t] is a term over the earlier entries with an `inv` cell s[t] ≅ d♭ (for example s := S(!) ; d♭), and β is the same one level up. The cells d° and r° are the *companions* of the entries. A sort over B = ⊤ is unbased. When T[t] is ⊤, the base part (d♭, d° or β♭, r°) is omitted. An (OP) may be a multimap (§2.7), with S the tensor of its inputs.

An entry may carry a mark only if its base part does, and only in these cases:

| Mark | Extra condition |
|---|---|
| `inv` or `ps` on a (CELL) | none |
| `mix(P\|Q)` on a multimap (OP) | none |
| `inv` on a unary (OP) | S `lim` |
| `grpd_k` or `⋆^{≤n}` on a sort over B | none; read relative to B |
| `linv_p` on a sort over B | none; read relative to B |
| `grpd_k` on a unary (OP) p : S → T | S `lim`; read relative to T |

`grpd_k` relative to p : S → T says that a cell u of S of level ≥ k is `inv` as soon as u ▹ p is. On a sort whose base is `grpd_k`, and so on every unbased sort, it is the `grpd_k` of §1.2. `linv_p` on a sort X over B says that a d-cell u of X, 1 ≤ d < p, is `inv` as soon as u ▹ p_X is. X itself, and μΔ, carry an object mark m only when X is unbased or its base carries m.

A **model** of Δ with carrier A is a substitution σ : Δ[A/X]. A **model morphism** is a map of carriers with an `inv` cell for each entry.

### 2.3 Computed shapes

**(Cone) Specified cones.** For a finite context Θ and a fresh object c, Cone(Θ; c) is Θ, then c, then for each variable t of Θ, in order, a variable p_t:
- p_x : c → x for an object x;
- p_t : p_{τt} → p_{σt} ∗_{m−1} (p_{σ²t} ∗_{m−2} ( … (p_{σᵐt} ∗₀ t))) for t of dimension m ≥ 1, where σ and τ are source and target.

Marked variables of Θ give marked p_t. The boundary terms of Θ are built from variables and coherences only (a substitution θ into Θ may use every former). p extends to terms by the recursion P(x) := p_x and P(coh_{Q,B}[γ]) := Π(Q, B)[Cone(γ)], where Cone(γ) sends q ↦ γ(q), c ↦ c and p_q ↦ P(γ(q)).
- The term Π(Q, B) is **chosen once** for each accepted (Q, B). It is a term of Cone(Q; c) built from coherences, with source P(τc₀) and target the whiskered composite above at c₀ = coh_{Q,B}[id].
- Its image in 𝔉(Cone(Q; c)) is prescribed: the component at ⟦c₀⟧ of the generic lax cone. Such a term exists (unpublished).
- Two terms with the same boundary and the same image in 𝔉 are then joined by an `inv` coherence.

**The transfor shapes** Tr_n(Θ; c), n ≥ 0, are the contexts of n-dimensional transfors between cones. Tr₀ is Cone. Tr_n has Θ, c, and for each variable t of Θ and each cell l of Dⁿ a variable over (l, t), typed by the boundary of the corresponding generator of Dⁿ ⊗ (c ⋆ Θ), relative to Θ and c. Its values at coherences are again chosen terms with prescribed image in 𝔉.

**The Gray cylinder** Γ ⊗ D¹ of a finite context Γ has two copies of Γ and, for each variable, a transversal cell typed by the corresponding generator of the Gray tensor. Its cells over a coherence of Γ are chosen terms on Q ⊗ D¹, for the coherence's pasting context Q, with prescribed image in 𝔉. The construction commutes with substitution.

These shapes are **computed**: Cone((f ; g) ; k) and Cone(f ; (g ; k)) use different chosen terms Π. Desc^μ (§2.5) is computed too.

### 2.4 BREP, FULL and SUB

**(BREP) Representability with a bound context.** Let Δ be a positive context, possibly empty. Let Φ = (Θ, θ) be a finite diagram context Θ with a substitution θ into Θ over Γ, Δ, whose objects are `lim` over Δ. Write Φ(W) := Cone(Θ; W)[θ].
```
(BREP-form)   ∀Δ.Φ : ⋆                                                      (Δ bound)
(BREP-leg)    σ : Δ[A/X]                                   ⟹  π_σ : Φ(∀Δ.Φ)[A/X, σ]
(BREP-cone)   h : σ → τ a model morphism,  Φ = X_i         ⟹  cone_h : h ∘ π_σ ≅ π_τ,  a cell of model morphisms
              Φ not an X_i                                 ⟹  u : Φ(rec_X)·π_G ≅ π_X  over Γ, Δ,   w : u[G] ≅ Φ(κ)·π_G
(BREP-intro)  Γ, Δ ⊢ c : Φ(W),  W over Γ alone             ⟹  Λ_Δ c : W → ∀Δ.Φ                       (Δ bound)
(BREP-β)      σ : Δ[A/X]                                   ⟹  β_σ : π_σ ∘ Λ_Δ c ≅ c[A/X, σ]
(BREP-mark)   at Φ = X_i, each operation and cell of the generic model on the carriers ∀Δ.X_i carries its mark in Δ,
              and ∀Δ.X_i → B_i carries the relative grpd_k of a sort X_i over B_i
```
- π_X is the leg at the *variable* model (σ the identity of Δ), over Γ, Δ. G is the generic model on the carriers ∀Δ.X_i, rec_X : G → X is the model morphism given by the legs at the variable model, and κ : rec_G ≅ 1 is derived from the case Φ = X_i.
- *Λ on cells.* For k ≥ 1, parallel (k−1)-cells u, u′ between maps W → ∀Δ.Φ, and a k-transfor c over Γ, Δ from the cone of u to the cone of u′, given in Tr_k(Θ; W)[θ], there is a k-cell Λc : u → u′ with an `inv` comparison between its composite with π_X and c. If every top component of c is `inv`, then Λc is `inv`.
- *Derived, not separate rules.* η_f : Λ_Δ(π_X ∘ f) ≅ f is Λ on cells at β. Naturality of Λ in W, the laws of the cone cells, and their higher versions are derived in the same way, one dimension up. For Φ not an X_i, cone_h : Φ(h)·π_σ ≅ π_τ is notation for the composite of Φ(h)·u_σ⁻¹, Φ at the cell cone_h of the case X_i, and u_τ.
- The apex may be a list of objects, and Δ and Θ may have multimap entries (§2.7). In a multimap entry of Θ, the apex is one consecutive block of inputs and the sorts occur only in the output.
- *Instances.* With Δ empty, ∀().Φ is the finite (lax, partially lax, weighted) limit lim_Θ[θ], and so ⊤, products, pullbacks, homs Hom_F(x, y) and cotensors. With Φ = X, μΔ := ∀Δ.X is the initial model, with recursor rec_σ := π_σ. So colim_Γ[γ] := μ(Cocone(Γ; X)[γ]), the free object ⟦Γ⟧ := μ(X, Γ placed in the maps ⊤ → X), U ⊗ V := μ(X, m : (U, V ▸ X)), and the closures A\C := ∀().(e : (A, Φ ▸ C)), C/A := ∀().(e : (Φ, A ▸ C)), and A\ᵐC, the same as A\C with e marked mix(A|Φ).

**(FULL) Full sub-objects on points with given marks.** Γ ⊢ L : ⋆, c(x) is a term over Γ, x : ⊤ → L, and ms is a list of marks.
```
(FULL-form)   Full(L; x. c ms) : ⋆,   ι : Full(L; x. c ms) → L
(FULL-mark)   p : ⊤ → L a composite ending in ι            ⟹  c(p) ms
(FULL-uni)    h : W → L,   Γ, w : ⊤ → W ⊢ c(w ; h) ms      ⟹  ⟨h⟩ : W → Full(L; x. c ms),   ε_h : ι ∘ ⟨h⟩ ≅ h
(FULL-lift)   u, u′ parallel k-cells of maps W → Full(L; x. c ms),  k ≥ 0,
              α : ι·u ⇒ ι·u′                               ⟹  ᾱ : u ⇒ u′,   E_α : ι·ᾱ ≅ α
```

**(SUB) Wide sub-objects on invertible cells.** A profile π = (ms₁, …, msₙ; τ) has each entry in {∅, inv}. It says at which levels 1, …, n, and whether at all levels above n, cells must be invertible.
```
(SUB-form)    Sub(L; π) : ⋆,   ι : Sub(L; π) → L
(SUB-mark)    θ a j-cell of maps ⊤ → Sub(L; π),  1 ≤ j ≤ n                   ⟹  ι ∘ θ ms_j
(SUB-tail)    τ = inv,  θ a cell of maps W → Sub(L; π) of level > n          ⟹  θ inv
(SUB-uni)     h : W → L,   h ∘ α ms_j for a generic j-cell α of W (1 ≤ j ≤ n),
              and if τ = inv, h ∘ α inv for a generic level-(n+1) cell α of maps X → W
                                                                             ⟹  ⟨h⟩ : W → Sub(L; π),   ε_h : ι ∘ ⟨h⟩ ≅ h
(SUB-lift)    u, u′ parallel k-cells of maps W → Sub(L; π),  k ≥ 0,  β : ι·u ⇒ ι·u′
              that satisfies (SUB-uni)'s premises at W ⊗ D^{k+1}             ⟹  β̄ : u ⇒ u′,   E_β : ι·β̄ ≅ β
(SUB-cons)    f, g : V → Sub(L; π),   e : ι ∘ f ⇒ ι ∘ g,   e inv             ⟹  ē : f ⇒ g,   ē inv,   ι ▹ ē ≅ e
```
For FULL and SUB, η_f : ⟨ι ∘ f⟩ ≅ f is derived as the lift of ε_{ι∘f}. (FULL-mark), (SUB-mark) and (SUB-tail) recognise a composite ending in ι in any bracketing, with identities after it skipped. The groupoid core of L is Sub(L; ; inv).

### 2.5 Descent

**Cocartesian fibrations.** The marked cotensor [⟦D¹⟧, E]^♮ := ⟦D¹⟧\ᵐE has as maps W → [⟦D¹⟧, E]^♮ the maps W × ⟦D¹⟧ → E, and (p ↓ X)^♮ := E ×_X [⟦D¹⟧, X]^♮. For p : E → X, the context Fib(X) consists of E, p and:
- **(CF-1)** a left adjoint ℓ^♮ to the restriction r^♮ : [⟦D¹⟧, E]^♮ → (p ↓ X)^♮, with an `inv` unit, a counit ε^♮ whose naturality cells are `inv`, and an `inv` triangle cell ε^♮ℓ^♮ ∘ ℓ^♮η ≅ 1. The counit itself is not `inv`. The other triangle is derived;
- **(CF-hom)** at every level, the dual structure, triangle cell included, on the map of fibred homs Hom_E(x, y) → Hom_X(px, py) at the generic pair x, y : E × E → E. At other pairs it is pulled back;
- **(CF-wh)** whiskering by cells of E preserves the cells that the lift structure produces.

These data have one finite block of entries per dimension.

**Descent data.** Γ is a finite context with boundary terms built from variables and coherences, μ is a marking of some of its variables of positive dimension, γ is a diagram over Γ, and S := colim^μ_Γ[γ], lax along the unmarked variables. Desc^μ(Γ; γ) is computed from Γ:
1. Take the Gray cylinder Γ ⊗ D¹ and substitute γ at the end Γ × {1}.
2. Mark `inv` every transversal cell over a positive-dimensional variable.
3. For each object variable x, add a fibration p_x : E_x → γ(x) with the data of Fib(γ(x)).
4. For each variable v of dimension d ≥ 1 with 0-source x and 0-target y, add a map E_v : B_v ×_{γ(x)} E_x → E_y over γ(v), where B_v := γ(x) ⊗ Dᵈ⁻¹, with one `inv` cell identifying its restriction to γ(x) ⊗ ∂Dᵈ⁻¹ with the boundary datum assembled from the faces of v and the lower cells. A composite face is read as the pasting of its data.
5. For each marked v, mark `inv` the cell κ_v: for d = 1 the comparison of E_x with the pullback γ(v)*E_y, for d ≥ 2 the comparison of E_v with the transport along the top cell of Dᵈ⁻¹.

A k-cell of Desc^μ has an `inv` component at every marked entry. R_μ : Fib(S) → Desc^μ(Γ; γ) is restriction along the colimit's legs.
```
(DESC₀)       e : Desc^μ(Γ; γ)                             ⟹  glue(e) : ⋆,   gp(e) : glue(e) → S with all the data of Fib(S),   R_μ(glue(e), gp(e)) ≅ e
(DESC_{k+1})  u, u′ parallel k-cells of Fib(S),  θ : R_μ u → R_μ u′,
              θ cocartesian if μ is partial                ⟹  v : u → u′ over S,   R_μ v ≅ θ
(DESC-cc)     θ cocartesian                                ⟹  the components of v on ℓ^♮, the unit, ε^♮ and the CF-hom data are inv
(DESC-univ)   μ marks every variable of dimension ≥ 1      ⟹  the comparison colim_Γ[E] → glue(e) is inv
(DESC-tr)     Y a groupoid                                 ⟹  base change along Y → ‖Y‖_{n+1} is an equivalence between families
                                                              with n-truncated fibres, with all maps between them
(LOC-fib)     (G, q) : Fib(C),  w : W → [⟦D¹⟧, G]^♮ vertical and stable under transport, up to inv cells
              ⟹  L := Loc_w(G) → C has the data of Fib(C);  G → L is a map of Fib(C);
                  Loc_{w_X}(X ×_C G) → X ×_C L is inv for every X → C;
                  a map of Fib(C) that preserves the markings induces a map of Fib(C) between the localisations
```
θ is *cocartesian* if its components are cocartesian functors and its comparison cells along the unmarked variables are `inv`. Loc_w(G) is the pushout G ⊔_{W×⟦D¹⟧} (W × ⟦J⟧), with J the walking invertible arrow, and w_X is the pulled-back marking.

### 2.6 Truncation

P_m(C) := lim_{(∂Dᵐ)°}(const C) carries the universal parallel pair u₀, v₀ of level-(m−1) cells into C. `C : ⋆^{≤n}` is the telescope
```
n ≥ −1:   (C : ⋆)^{grpd_{max(n+1,1)}},   fill_C : u₀ → v₀ over P_{n+2}(C)
n = −2:   (C : ⋆)^{grpd_1},   fill_C : π₁ → π₂ over C × C,   ctr_C : ⊤ → C
```
```
(T-hom-pt)  n ≥ 1;  Γ, x y : ⊤ → C ⊢ Hom_C(x, y) trunc (n − 1)          ⟹  trhom_C, a filler u₀ → v₀;  C trunc n
(T-init)    n ≥ 0;  every sort of Δ, nested sorts included, is unbased and either capped (it carries ⋆^{≤m}, m ≤ n,
            and no operation into it marked inv or grpd_k has a free sort in its source) or free (operations into it have
            sources built from sorts, trunc n parameters, coproducts, finite products and nested μΔ′, or are X_i → X_i
            marked inv; no other marked operations or cell variables; if a free sort carries grpd_k with k ≤ n, or linv_p,
            so does every parameter and capped sort it depends on)        ⟹  trinit_Δ, a filler u₀ → v₀;  μΔ trunc n
```

### 2.7 Multimaps and planar substitution

A multimap t : (X₁, …, Xₙ ▸ Z) is a map out of a list of objects, read as X₁ ⊗ … ⊗ Xₙ → Z. A map is the case n = 1. An input ⟦Dᵏ⟧ is a *shape input*: (B, ⟦Dᵏ⟧ ▸ C) is a lax k-cell between maps B → C, and (⟦Dᵏ⟧, B ▸ C) an oplax one. A cell at a shape input is `inv` if its full currying is.
- **Planar substitution** f ∘ ⟪L, g, R⟫ (g substituted into one slot of f, with L and R the other inputs) is a term former. Its laws are cells, given by
  (SLOT-coh): coh over a planar pasting context, with the side condition of §1.1 decided in the free planar multicategory on the context. A planar pasting context has objects, single-output multimaps, and cells that are `inv` in any slot, or directed in last slots of the last tree in a linear context, or `inv` 2-cells between composites that form an oriented rewriting system without critical pairs.
- **Marks on canonical comparisons:** I → ⊤ is `inv` for I := μ(X, x : ( ▸ X)); μ(X, m : (A, W ▸ X) mix(A|W)) → A × W is `inv`; C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C) is `inv`.
- **Gap marks.** For t : (L, P, Q, R ▸ Z) with P, Q nonempty blocks, `t mix(P|Q)` says that every mixed cell of ⊗P against ⊗Q is sent to an `inv` cell. It holds if declared; if every input of P is `linv_p`, every input of Q is `linv_q`, and Z is `grpd_{p+q}`; if some input of P or Q is `grpd_1`; it is closed under cuts into L, P, Q or R; and it holds given inverse data for the square t ∘ (a, b), for generic a : (X, ⟦D¹⟧ ▸ A) and b : (⟦D¹⟧, Y ▸ W).

Write **T** for CaTT_G with the marks of §1.2 and the formers of §2.

## 3. Conversion

**Words** over a context are terms built from variables, identities, vertical composition and whiskering.

**The relation ≈** is the smallest equivalence on raw terms and types that is stable under well-typed substitution, is a congruence for every term former of §1–§2 **except the arguments of an opaque definition**, and contains:
- (i) w ≈ w′ for words, each well typed in T itself, that are equal in the free algebra satisfying
  - (A) (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z);
  - (U) 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b;
  - (D₀) f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b) for a 1-cell f and k ≥ 1, and its mirror image;
- (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted, and every well-typed σ.

Congruence includes binder bodies (if c ≈ c′ over Γ, Δ, then Λ_Δ c ≈ Λ_Δ c′) and the context parameters of a binder (Δ, Θ, Γ), compared entry by entry with the same variables and marks and ≈-related types. Interchange is not in ≈: two words that differ by an interchange are not related, even though their images in 𝔉 agree.

For opaque definitions, o[σ] ≈ o[σ′] only if σ and σ′ are identical. The type B_o[σ] of o[σ] still converts.

**T_≈** is T plus the rule: from Γ ⊢ t : A and A ≈ B with Γ ⊢ B, conclude Γ ⊢ t : B. T_≈ is **conservative** over T if every T-type over a T-context that is inhabited in T_≈ is inhabited in T, in every finite context and degree.

Write **≈_{AU}** for the relation generated in the same way by (A) and (U) alone, without (D₀), and T_{≈AU} for T with conversion along it.

## 4. What is known

All results here are unpublished unless cited.

1. **Head-free case.** For CaTT_G without marks or formers, T_≈ is conservative over T in every finite context and degree. For ≈_{AU} this holds by a construction-level proof. For (D₀) it is relative to the contractibility of a resolution of the operad for (D₀): that resolution's rewriting system is terminating and confluent, with one normal form per operation, and contractibility has an argument (by contracting a polytope model over each normal form) that has not been checked. Pure conservativity holds for whole telescopes, not only for single types.

2. **The pure part as a weak equivalence (conditional on item 1's (D₀) input).** Let D be a finite context whose boundary terms are built from variables and coherences (a *pure computad*), with its marks forgotten.
   - A *raw algebra* is a globular set with an operation for every accepted coherence (Δ, A), of arity Δ, satisfying only the equations of substitution. HD is the raw algebra of terms over D.
   - V_∞D is the free algebra on D for the same operations modulo at least the equations (A), (U), (D₀) and (ii). U forgets it to a raw algebra, and e : HD → UV_∞D is the quotient.
   - Raw algebras carry a model structure in which every object is fibrant, trivial fibrations are the maps with the lifting property against the boundary inclusions of free globes, and weak equivalences are the maps that are essentially surjective at every prescribed parallel pair, in every dimension.
   - **Fact:** e is a weak equivalence. Consequences: for a fixed target value, the raw tuples decorated with a path to that value form a contractible Kan complex; these decorations are carried along raw substitutions on the nose; and two presentations of a pure computad that become equal in V_∞ are related by decorated maps, unique up to contractible choice.
   - Marks are forgotten without loss: a coinductively invertible cell over a finite pure computad has finite evidence.

3. **Coherence of a Gray shape.** If G is a finite pure computad whose homs are strong Steiner complexes, whose endpoint graph is acyclic, and whose generators have face tables equal to their atoms' tables, then HG → U𝔉(G) is a weak equivalence and 𝔉(G) has discrete invertible cores. The cone shape over **one disk**, and the Gray cylinders Dᵈ ⊗ D¹ and ∂Dᵈ ⊗ D¹, satisfy these hypotheses. The first hypothesis alone is not enough: a 25-variable context has strong Steiner homs and fails. Cones over a general finite Θ need not satisfy them: a loop f : x → x makes the endpoint graph cyclic, and α : 1_f → 1_f gives a hom that is not loop-free.

4. **A self-braiding that is not an identity.** Over X, C : ⋆, f : X → C, α : 1_f → 1_f (a 3-cell), put A = α ▹ 1_f and B = 1_f ◃ α. The interchange coherence A ; B → B ; A inside the hom, followed by unit coherences back, is an `inv` 4-cell ℓ : A ; B → A ; B. ℓ has the same image in 𝔉 as 1_{A;B}, but no cell joins them: in the model with hom(X, C) = S², f the base point and α a generator of π₂(S²), ℓ is the Hopf element of π₃(S²). ℓ is head-free, so by item 1 it is no counterexample to conservativity. It shows that "comparisons with equal 𝔉-image are joined" is false over contexts with identity-boundary cells.

5. **Opaque definitions under full congruence fail.** If ≈ were a congruence in the arguments of an opaque definition, then for o with arity (x, y : ⋆, f : x → y), type ⋆ and body y, the type o[a, d, (f;g);k] → o[a, d, f;(g;k)] would be inhabited in T_≈ by an identity and not in T (proved and machine-checked for a fragment of T with binders; argued for all of T). This is why §3 excludes those arguments. A head with no rule beyond (op) fails in the same way. So some form of coherent action is necessary.

6. **Actions of the formers at supplied changes (argued).** Every former of §2 has a coherent invertible cylinder action, (C1)–(C5), along *supplied* changes: changes given with a comparison of each boundary over the preceding changes and the transport of each variable. The actions are built from the lifting rules by relative filling of the pair (lift, comparison). For DES, BREP at a change of θ, FULL, SUB and DESC this is written out. For BREP at a change of Δ, (C1), (C2′) and the comparison for composites are written out, and (C3)–(C5) in all dimensions are not.

7. **Fibre uniqueness (argued).** (FU) holds for DES (contractible inverse data), for BREP at a change of θ (transport of cones is essentially bijective), for BREP's legs and cone cells (from Λ and η), for FULL and SUB at fixed parameters (from their lift rules one level apart; at a change of L or of the body c it is not written out), for DESC₀ and DESC_{k+1} (restriction is essentially bijective along cocartesian cells), and for the truncation fillers. It is **not known** for BREP at a change of Δ, for the companion cells d°, r° at a change of base model, for nested μ with parameters, and for (SLOT-coh) and planar substitution (whose cylinder actions are not yet defined).

8. **Bodies, reduced to (FU) and one compatibility (argued).** Let c be a body over Γ, Δ built from variables, pure coherences and applications of formers with (FU). A *decorated* change of presentation of a computed telescope (one that comes with a path in V_∞ to the identity, item 2) and a word conversion inside c give two paths p, q between c's readouts at the two presentations. Both lie in the image of one contractible space: the space of choices of the formers' arguments and changes, an iterated fibre product of contractible fibres, times the space of decorations of item 2. That does not yet make p and q homotopic relative to their ends, because their lifts to that space can have different ends over the same readouts. They are homotopic, with all higher joins, if the lifts of the ends agree or a comparison between them is supplied. That is the case if the reflexivity cells (C2′) of the formers' actions are compatible with e : HD → UV_∞D. Changes must be constant on the arguments of opaque applications, which have no action; such applications inside a body are moved only by the binder's own cells (for BREP, the cone cells along a model morphism).

9. **Two separating signatures.** There are signatures of lifting rules over CaTT_G for which conversion along ≈ is not conservative, at dimension 2 (one is valid on every reading; a second, at dimension 1, only if "chosen cells unique" is read for cells and not for objects). Both use a premise that compares how terms are written: one asks for a witness s : (u;R);1_Y ⇒ u;R that is an identity coherence; the other for k(s) `inv`, where a mark rule fires only if s is written as an identity. No rule of T has such a premise, apart from the written-form exception of (f) below.

10. **Independently chosen comparisons fail.** If a former had an introduction ⟨–⟩ with a comparison ε : ι ∘ ⟨h⟩ ⇒ h and also a separately chosen η_f : ⟨ι ∘ f⟩ ⇒ f with no triangle relating them, conservativity would fail at dimension 1 over the empty context. In T every inverse is a destructor of (DES), every η and naturality cell is derived from a lift, and the fibration data are half-adjoint. No comparison of a former is chosen independently of another with the same boundary.

11. **Computed result types from bodies fail.** A binder whose result type is computed from its body (for example, by the parity of occurrences of a head in a loop) breaks conservativity even when every head has a contractible coherent action. In T, result types are templates, or are computed only from a context whose boundary terms are pure, and a computed shape depends on a pure term only through its image in 𝔉, up to `inv` coherences.

12. **Non-degeneracy** (a soundness sketch: T is interpreted in (∞,ω)-categories, each former read as the stated universal construction). In T there is no closed term ⊤ → μ(X); over (x, y : ⋆, f, g : x → y) there is no term f → g; over (x, y : ⋆, f : x → y) f is not invertible.

## 5. The reduction, and what it leaves

A proof of conservativity can carry decorated comparisons (item 2) through a T_≈ derivation, and use the actions (item 6) at every congruence step inside a former. Bodies are handled by item 8, given (FU) for every former that occurs in them and one compatibility. Opaque applications may occur in bodies, applied to bound variables, and are rigid. What is left:

- **(FU) for the formers of item 7 where it is not known:** BREP at a change of Δ with (C3)–(C5), the companion cells at a change of base model, nested μ, FULL and SUB at a change of their parameters, and (SLOT-coh) with planar substitution.
- **(B′) The end compatibility of item 8:** the reflexivity cells of the formers' actions are compatible with e, so that a decorated change and a word conversion with the same readouts have lifts with the same ends.
- **(G) Gluing of computed shapes over a general index.** Cone, Tr_n and Desc^μ are defined one generator of the index at a time. At a generator v, the comparison between two presentations is made over the shape on the closure of v's faces, because a compound face is decorated by several lower generators. Item 3 applies when that shape satisfies its hypotheses, which holds for one disk. When the index has loops or cells with identity boundaries, the closure need not satisfy them, and item 4 shows that 𝔉 then has parallel comparisons with equal image that are not joined. The changes that a ≈-derivation produces are only those whose comparisons are A, U and D₀ coherences and their inverses, so ℓ is not one of them. Whether that restriction is enough is the question.

## 6. Questions

**Q1 (main).** Is T_≈ conservative over T, in every finite context and degree, with every rule of every former of §2 at every dimension, and with ≈ as in §3? Prove it, or give a T-type over a T-context that is inhabited in T_≈ and not in T, with its least dimension.

**Q2 (the general class).** Call a signature of formers over CaTT_G, with the marks of §1.2, **lifting-presented** if:
- (a) each former is given by formation, introductions, mark rules, *lifting rules* and finitely many further `inv` cells per dimension. A lifting rule is given for a map R and produces, for parallel u, u′ in a stated admissible class and θ : R u → R u′, a cell v : u → u′ with an `inv` comparison R v ≅ θ, in every dimension. The admissible class contains every `inv` cell between admissible ends. A rule may also produce an object or map x with an `inv` comparison R x ≅ y;
- (b) the chosen cells are unique, derivably: two families of terms on the same inputs that satisfy the same rules are joined by `inv` cells derivable in the theory, compatibly with all comparisons, in every dimension;
- (c) each result type is a template, or a shape computed from a context whose boundary terms are pure, that commutes with substitution and depends on a pure term only through its image in 𝔉, up to `inv` coherences;
- (d) every coherence comes in a tower given in every dimension;
- (e) every former has a coherent invertible cylinder action (§1.3) in all its parameters, bodies and context parameters included, built from the rules of the signature;
- (f) whether a rule applies is decided by finitely many judgments fixed by the rule: typings t : A and marks t m, over the ambient context or its extension by the rule's bound telescope.
  - Parameters and hidden witnesses form a telescope that is well formed in the theory without conversion. Each is introduced once, with one type, and each body is judged at one type. A rule may offer a finite choice of such telescopes. The admissible class of a lifting rule is given in this way.
  - Every mark premise may be met by evidence.
  - There is no other condition on terms. In particular none depends on how a term is written, or on two terms being the same expression. There are two exceptions. A parameter that is a context or an object may be required to lie in a grammar (such as "positive" or "lim") that is invariant under ≈. A mark rule may match the written form of its subject p, provided that p′ has evidence whenever p ≈ p′ and the rule marks p.

T satisfies (a)–(d) and (f), with (DES) accepting evidence, and the written-form exception used only by (FULL-mark), (SUB-mark) and (SUB-tail). Item 6 gives (e) at supplied changes. Is conversion along ≈ conservative for every lifting-presented signature, in every finite context and degree? Prove it, or give a lifting-presented signature for which it fails, with its least failing dimension. A positive answer also covers opaque definitions that come with a rule exporting their body's action: is that so?

**Q3 (fallbacks, if Q1 is out of reach).**
- (i) Decide Q1 for ≈_{AU}, which does not need the (D₀) input of item 1.
- (ii) Decide Q1 for the formers (DES), (BREP) at every Δ and (FULL), with arbitrary bodies.
- (iii) Prove or refute (FU), in the sense of §1.3, for BREP at a change of Δ, for the companion cells at a change of base model, for FULL and SUB at a change of parameters, and for planar substitution with (SLOT-coh); and prove or refute (B′) of §5.
- (iv) Prove or refute (G): for Cone, Tr_n and Desc^μ over every finite pure index, the generator-by-generator comparison of two presentations related by a ≈-derivation is well defined up to contractible choice, relative to the faces already compared. If (G) fails, give the index and say what must replace it.
- (v) If item 1's (D₀) input is needed for Q1: is the resolution of the (D₀) operad contractible?

**Q4.** If Q2 fails, which further property of the rules restores it, and does T have that property? If a failure comes only from the written form that a mark rule matches, say so, and decide the question with that rule closed under ≈.

## 7. What counts as an answer

- For Q1 and Q3 (i)–(ii), a proof or a counterexample using only the formers of §2 with their stated rules. For Q2, a proof for every lifting-presented signature, or one such signature with a failure, satisfying (a)–(f) as stated.
- T is defined with one admissible choice of each chosen term (the Π, the shape decorations, the fillers). A proof must work for every admissible choice. A counterexample must work for every admissible choice as well.
- A binder that inspects the syntax of its body, or any premise that inspects how a term is written beyond the exceptions of (f), is not allowed in a counterexample.
- An argument that derives any of the statements of item 12 has misread a rule.
