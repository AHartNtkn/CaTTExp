> **Retired 2026-12-23. Do not send.** It asks about the former kernel, with marks, schemes and rigid formers. For today's kernel Q1 is answered by Theorem F≡ (`notes/surface-faithfulness.md`). Earlier versions were answered; see `notes/conjectures/answered/`.

# Conservativity of semistrict conversion over a Gray-enriched type theory with binders

> *Changed since the previous version of this text:* raw syntax now records every premise of the rule that builds an expression, as one general condition, (D) in §3. In particular, term arguments display their boundaries, and evidence names its subject, scheme and clause. Rigid formers compare all of this literally. Item 5 gives the failures that (D) prevents, together with a display lemma. Q1 is asked with (D), and §3 now lists the further rules it covers: pure mark rules, formers in universal-property form, and rigid formers. §3 also states the conversion rule for evidence. §1.2 says that a scheme has no parameters besides its generic cell, and that a certificate does not apply to a scheme with a universal clause. §2.1 says that an opaque body is checked with the earlier opaque definitions unfolded, and §5 says how a translation treats rigid applications. Nothing else changed.

The question is whether one type theory T for weak ω-categories, given in full in §§1–2, stays conservative when it gains a conversion rule along associativity, unit and whisker-distribution laws (§3). §4 lists what is known, and §5 describes a reduction and the steps it leaves. §6 has the questions, and §7 says what counts as an answer.

*Terminology.* A **former** is any term former of §2 other than variables and coherences. A term is **former-free** if no former occurs in it. The **level** of a cell into an object C is its dimension as a cell of maps into C: a map is level 0, a cell between maps level 1, and so on. Its **hom-dimension** is its dimension minus one.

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
Δ ⊢ps     Δ ⊢ t →_A u     Δ and t →_A u former-free   SC(Δ, t →_A u)     Γ ⊢ σ : Δ
───────────────────────────────────────────────────────────────────────────────────── (coh)
                     Γ ⊢ coh_{Δ, t →_A u}[σ] : (t →_A u)[σ]
```
  - *Former-free:* no former occurs in Δ or in t →_A u, at any depth, except the destructors of (DES), which are read through their cell argument. Anything may occur in σ.
  - *SC* holds in either of two cases. *Coherence:* ⟦t⟧ = ⟦u⟧, and t : A and u : A each use every variable of Δ, counting the variables of their types. *Operation:* ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ.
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
(INV-pt)    α : f ⇒ g a k-cell between maps W → Z, k ≥ 1, with W, Z, α not mentioning w;
            α ps;   Γ, w : ⊤ → W ⊢ (w ; α) inv                             ⟹  α inv
```
- (INV-pt) adds no term: a pseudo cell between maps is `inv` when it is `inv` at a generic point. The decision procedure does not apply it at W = ⊤, and does not meet its `ps` premise through (INV⇒PS) on the same α.
- Every comparison cell of a former in §2 is `inv`.

**Evidence.** `t inv` is not closed under giving explicit inverse data, since then it would not be decidable. *Evidence* covers that case. It is a finite tree, checked structurally:
- t is `inv`; or
- there are s, s′ : v → u and cells l : s ; t → 1_v and r : t ; s′ → 1_u, with evidence for l and r; or
- t = coh_{Δ, A}[σ] satisfies a clause above once the entries of σ that have evidence are marked; or
- *relative*: t is a cell of level ≥ k into S, p : S → T carries the relative mark `grpd_k` (§2.2), and t ▹ p has evidence; or
- a *clock*: given 1-cells s, t : a → a, a cell f : 1_x ⇛ 1_x with x : a → b, cells u : s ⇒ t and v : t ⇒ s with evidence for u ; v, (t·u) ; (t·v), (t·v) ; (t·u) and t·f, a finite list W of prefix 1-cells with a successor map σ on W, and for each w ∈ W evidence for a comparison w ⇒ σ(w)·s, the cell w₀·f is `inv` for the first word w₀ (a finite certificate of an infinite tower of inverses); or
- t's mark is transported from t₀'s along an invertible cylinder (*conjugation*, below); or
- (DES) and (DES-inv) applied to evidence.

Every premise that asks for a mark accepts evidence, including the premise of (DES), and so does substitution into a marked variable. A premise that asks for an object mark accepts the mark's datum (below). Evidence is part of the term where it is used: in a destructor, in a substitution into a marked variable, and in ⟨h⟩. Two pieces of evidence for one t give destructors joined by an `inv` cell, not equal terms.

**Schemes.** `inv` and `ps` are instances of one form, a *scheme*: a closed, finite marked extension of the context of one generic cell t (a disk), read coinductively (`inv` is "∃ s, s′, l, r with l, r again `inv`"). A user may declare others. A scheme has no parameters besides t and t's faces, and one variable may carry several schemes. Every scheme P has these rules:
- (S-mark) a marked variable carries P; (S-intro) clause cells with evidence for their marks give P; substitution into a P-marked variable asks for evidence; (S-∀) if P has a universal clause "∀ δ : Π, s carries R" and e is P-evidence for t, then inst(e, δ) is R-evidence for s[t, δ], for every substitution δ into Π, evidence for its marked entries included; (S-coh′) a coherence whose clause cells can again be chosen as coherences carries P. (S-intro) and (S-coh′) do not apply to schemes with a universal clause, and neither do the certificates below;
- (S-proj) its existential clauses are projected out by π(t; e), which **takes the evidence** e. If e is built by (S-intro), (S-coh′) or a certificate, π(t; e) is the cell that e supplies. If e is a conjugation along c, it is the transport of the projection along c. Likewise, an instance inst(e, δ) at a conjugation e along c is the conjugation of the instance at δ transported back along c. For a user scheme, π and inst are primitive only at *neutral* evidence: the evidence of a marked variable, the evidence that (opq-mark) (§2.1) or (FULL-mark) (§2.4) gives, and instances and projections of neutral evidence;
- (S-conj): if t has P by evidence and c : t ⇝ t′ is a cylinder all of whose cells are `inv` by evidence, then t′ has P.

A user scheme without universal clauses may get closure rules ("every instance of these pasting templates carries P") and entailment rules ("a cell that carries Q carries P"), each through a checked finite certificate, which gives a term for every existential clause and evidence for its mark. No such rule concludes a user scheme with a universal clause. A **property scheme** is one whose evidence is unique up to contractible choice, derivably in T: for two pieces of evidence for one t, the projections are joined by `inv` cells, compatibly in every dimension. The projections include those of the evidence for marked clauses and of the instances of universal clauses. `inv` is one.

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

**Changes of a context parameter.** For contexts Θ, Θ′ with the same variables and marks and ≈-related types, the change Θ ⇝ Θ′ produced by a ≈-derivation is the pair of substitutions Θ → Θ′ and Θ′ → Θ that are the identity on variables, corrected by the associativity, unit and whisker-distribution coherences of the derivation and their inverses, with the cylinders that compare their composites to identities. An action of a former in a context parameter is an action along these changes, compatible with its action on cylinders.

When the output type of h mentions other formers, the two sides of (C2′)–(C4) are compared after pasting with those formers' cells. A former has **fibre uniqueness (FU)** if, in addition, its outputs over a change of premises are unique: for every change C of premises and every two outputs over C with the same comparison to h at the ends, there is an `inv` cell between them, and the same relative to any boundary in every dimension. Equivalently, the map from output data with their comparisons to premise data with their changes has contractible fibres.

## 2. The formers

### 2.1 Operation symbols and opaque definitions

An operation symbol h has an arity context Γ_h and a type A_h:
```
(op)    Δ ⊢ σ : Γ_h   ⟹   Δ ⊢ h[σ] : A_h[σ]
```
The operation symbols are (DES)'s destructors, the witnesses of (T-hom-pt) and (T-init) (§2.6), and the symbols of (DESC) and (LOC-fib) (§2.5).

An **opaque definition** o is an operation symbol with an arity Δ_o, a type B_o and marks M_o, admitted once from a body b_o with |Δ_o| ⊢ b_o : |B_o| and the marks M_o, where |−| unfolds the earlier opaque definitions. No rule reads the body, so o[σ] is not identical to b_o[σ], and no cell joins them. Its rules are (op) and (opq-mark): o[σ] m for every m ∈ M_o. Unfolding every o[σ] to b_o[σ] maps each derivation to one without o.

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

`grpd_k` relative to p : S → T says that a cell u of S of level ≥ k is `inv` as soon as u ▹ p is. A map carries this relative mark if it is declared with it, is the structure map of a sort that carries it, is `inv`, has a `grpd_k` source, or is a composite of such maps. On a sort whose base is `grpd_k`, and so on every unbased sort, it is the `grpd_k` of §1.2 and stands for its two entries. `linv_p` on a sort X over B says that a d-cell u of X, 1 ≤ d < p, is `inv` as soon as u ▹ p_X is. It stands for two entries for each such d, with π_d the profile that marks only level d: s_d : X ×_B Sub(B; π_d) → Sub(X; π_d) and an `inv` cell ι ∘ s_d ⇒ π₁. X itself, and μΔ, carry an object mark m only when X is unbased or its base carries m.

A **model** of Δ with carrier A is a substitution σ : Δ[A/X]. A **model morphism** is a map of carriers with an `inv` cell for each entry.

### 2.3 Computed shapes

**(Cone) Specified cones.** For a finite context Θ and a fresh object c, Cone(Θ; c) is Θ, then c, then for each variable t of Θ, in order, a variable p_t:
- p_x : c → x for an object x;
- p_t : p_{τt} → p_{σt} ∗_{m−1} (p_{σ²t} ∗_{m−2} ( … (p_{σᵐt} ∗₀ t))) for t of dimension m ≥ 1, where σ and τ are source and target.

Variables of Θ may be marked `inv` (and no other mark), and then p_t is marked `inv`. The boundary terms of Θ are built from variables and coherences only (a substitution θ into Θ may use every former). p extends to terms by the recursion P(x) := p_x and P(coh_{Q,B}[γ]) := Π(Q, B)[Cone(γ)], where Cone(γ) sends q ↦ γ(q), c ↦ c and p_q ↦ P(γ(q)).
- The term Π(Q, B) is **chosen once** for each accepted (Q, B). It is a term of Cone(Q; c) built from coherences, with source P(τc₀) and target the whiskered composite above at c₀ = coh_{Q,B}[id].
- Its image in 𝔉(Cone(Q; c)) is prescribed: the component at ⟦c₀⟧ of the generic lax cone. Such a term exists (unpublished).
- Two terms with the same boundary and the same image in 𝔉 are then joined by an `inv` coherence.

**Cocones.** Cocone(Θ; c) is the dual: for f : x → y it has q_f : q_x → f ; q_y, and in general it is Cone with odd dimensions reversed.

**The transfor shapes** Tr_n(Θ; c), n ≥ 0, are the contexts of n-dimensional transfors between cones. Tr₀ is Cone. Tr_n has Θ, c, and for each variable t of Θ and each cell l of Dⁿ a variable over (l, t), typed by the boundary of the corresponding generator of Dⁿ ⊗ (c ⋆ Θ), relative to Θ and c. Here c ⋆ Θ is the Ara–Maltsiniotis join, the free strict ω-category of Cone(Θ; c) for Steiner Θ. Its values at coherences are again chosen terms with prescribed image in 𝔉.

These shapes are **computed**: Cone((f ; g) ; k) and Cone(f ; (g ; k)) use different chosen terms Π. Desc^μ (§2.5) is computed too. Every chosen term in T is a term over a shape on a **pasting** context, with prescribed image in 𝔉. No choice is indexed by any other context.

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
- Φ(h), for a model morphism h, is the action of h on cones. On the objects of θ it exists because θ is covariant in the sorts. On the arrows of θ it needs their naturality along h, which is derived (with Λ) for cones that factor through a leg π_σ, and Φ(h) is used only on those. In particular no action of the terms inside θ is needed: a point o[X, d] of a `lim` object F over Δ gives Λ(o[X, d]) : ⊤ → ∀Δ.F, and the cone cells of F give its naturality.
- π_X is the leg at the *variable* model (σ the identity of Δ), over Γ, Δ. G is the generic model on the carriers ∀Δ.X_i, rec_X : G → X is the model morphism given by the legs at the variable model, and κ : rec_G ≅ 1 is derived from the case Φ = X_i.
- *Λ on cells.* For k ≥ 1, parallel (k−1)-cells u, u′ between maps W → ∀Δ.Φ, and a k-transfor c over Γ, Δ from the cone of u to the cone of u′, given in Tr_k(Θ; W)[θ], there is a k-cell Λc : u → u′ with an `inv` comparison between its composite with π_X and c. If every top component of c is `inv`, then Λc is `inv`.
- *Derived, not separate rules.* η_f : Λ_Δ(π_X ∘ f) ≅ f is Λ on cells at β. Naturality of Λ in W, the laws of the cone cells, and their higher versions are derived in the same way, one dimension up. For Φ not an X_i, cone_h : Φ(h)·π_σ ≅ π_τ is notation for the composite of Φ(h)·u_σ⁻¹, Φ at the cell cone_h of the case X_i, and u_τ.
- The apex may be a list of objects, and Δ and Θ may have multimap entries (§2.7). In a multimap entry of Θ, the apex is one consecutive block of inputs and the sorts occur only in the output.
- *Instances.* With Δ empty, ∀().Φ is the finite (lax, partially lax, weighted) limit lim_Θ[θ], and so ⊤, products, pullbacks, homs Hom_F(x, y) and cotensors. With Φ = X, μΔ := ∀Δ.X is the initial model, with recursor rec_σ := π_σ. So colim_Γ[γ] := μ(Cocone(Γ; X)[γ]), the free object ⟦Γ⟧ := μ(X, Γ placed in the maps ⊤ → X), U ⊗ V := μ(X, m : (U, V ▸ X)), and the closures A\C := ∀().(e : (A, Φ ▸ C)), C/A := ∀().(e : (Φ, A ▸ C)), and A\ᵐC, the same as A\C with e marked mix(A|Φ).

**(FULL) Full sub-objects on points with given marks.** Γ ⊢ L : ⋆, c(x) is a term over Γ, x : ⊤ → L, and ms is a list of marks, each a cell mark, an object mark, or a property scheme.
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
For FULL and SUB, η_f : ⟨ι ∘ f⟩ ≅ f is derived as the lift of ε_{ι∘f}. (FULL-mark), (SUB-mark) and (SUB-tail) recognise a composite ending in ι in any bracketing, with identities and composites of identities after it skipped. The groupoid core of L is Sub(L; ; inv).

### 2.5 Descent

**Cocartesian fibrations.** The marked cotensor [⟦D¹⟧, E]^♮ := ⟦D¹⟧\ᵐE has as maps W → [⟦D¹⟧, E]^♮ the maps W × ⟦D¹⟧ → E, and (p ↓ X)^♮ := E ×_X [⟦D¹⟧, X]^♮. For p : E → X, the context Fib(X) consists of E, p and:
- **(CF-1)** a left adjoint ℓ^♮ to the restriction r^♮ : [⟦D¹⟧, E]^♮ → (p ↓ X)^♮, with an `inv` unit, a counit ε^♮ whose naturality cells are `inv`, and an `inv` triangle cell ε^♮ℓ^♮ ∘ ℓ^♮η ≅ 1. The counit itself is not `inv`. The other triangle is derived;
- **(CF-hom)** at every level, the dual structure, triangle cell included, on the map of fibred homs Hom_E(x, y) → Hom_X(px, py) at the generic pair x, y : E × E → E. At other pairs it is pulled back;
- **(CF-wh)** whiskering by cells of E preserves the cells that the lift structure produces.

These data have one finite block of entries per dimension.

**Transport along lax cells.** One more operation acts on fibrations. It gives one lax lift of a lax cell, with a lifting rule in the pattern of (FULL-lift):
```
(FIB-tr)   (E, p, …) : Fib(X),   c : c₀ ⇒ c₁ a 2-cell between maps B → X (a lax cell, any B)
           ⟹  tr_c : c₀*E → c₁*E,  a map over B,  and
               λ_c : pr₀ ⇒ pr₁ ∘ tr_c,  a 2-cell between maps c₀*E → E over c ▹ π
(tr-mark)  λ_c is distinguished: its components at points are cocartesian, and its naturality cells at the cells of c₀*E
           are distinguished in E's CF-hom tower, at the variance of their level
(tr-lift)  s : W → c₀*E,  T : W → c₁*E over B;  write R_{s,T}(v) := (pr₁ ▹ v) ∘ (λ_c ▹ s), which takes
           cells v : tr_c ∘ s ⇒ T over B to 2-cells pr₀ ∘ s ⇒ pr₁ ∘ T over c ▹ (π ∘ s).
           θ such a 2-cell                         ⟹  θ̄ : tr_c ∘ s ⇒ T over B,   E_θ : R_{s,T}(θ̄) ≅ θ
           v, v′ parallel k-cells,  ζ : R v → R v′  ⟹  ζ̄ : v → v′,   E_ζ : R ζ̄ ≅ ζ
(tr-cc)    θ distinguished (in the sense of (tr-mark))  ⟹  θ̄ inv
```
pr₀ : c₀*E → E and pr₁ : c₁*E → E are the pullback projections, and π : c₀*E → B. A k-cell of E is *distinguished* if it is in the essential image of the lift structure at its level: (CF-1) for k = 1, and level k − 1 of (CF-hom) for k ≥ 2. That is, its comparison with the lift of its image, given by ε^♮ or its dual, is `inv`. The distinguished 1-cells of E are also called *cocartesian*. A k-cell u of Fib(X) is *cocartesian* if its components preserve distinguished cells at every level. tr_c, λ_c, the lifts and their cells E_θ, E_ζ are operation symbols. No comparison cell is chosen separately. Pseudo cells (via ℓ^♮), base change along B′ → B and along X → X′, and identities and composites of lax cells all give distinguished candidate 2-cells. So does u ▹ λ_c for a cocartesian k-cell u of Fib(X), read as a 2-cell at W := c₀*E ⊗ ⟦D^{k−1}⟧; for another u it is a candidate whose lift need not be invertible. Their lifts are the comparisons, invertible by (tr-cc) at distinguished candidates, and any two lifts of one 2-cell are joined by the higher lifts. Pointwise cocartesian components would not be enough for (tr-cc): at c = 1 over ⊤, a 2-cell with identity components and any naturality cell α would make α invertible. Semantically, tr_c is the third component of c*E as a fibration over B ⊗ ⟦D¹⟧, which is a triple (E₀, E₁, a map E₀ → E₁ over B).

**Descent data.** Γ is a finite context with boundary terms built from variables and coherences, μ is a marking of some of its variables of positive dimension, γ is a diagram over Γ, and S := colim^μ_Γ[γ], lax along the unmarked variables. Desc^μ(Γ; γ) is computed from Γ. It has:
1. For each object variable x, a fibration p_x : E_x → γ(x) with the data of Fib(γ(x)).
2. For each variable v of dimension d ≥ 1 with 0-source x and 0-target y, put B_v := γ(x) ⊗ Dᵈ⁻¹ and read the d-cell γ(v) as a map B_v → γ(y). Add a map E_v : B_v ×_{γ(x)} E_x → E_y over γ(v), with one `inv` cell identifying its restriction to γ(x) ⊗ ∂Dᵈ⁻¹ with the boundary datum assembled from the faces of v and the lower cells. A composite face is read as the pasting of its data.
3. For each marked v, mark `inv` the cell κ_v: for d = 1 the comparison of E_x with the pullback γ(v)*E_y, for d ≥ 2 the comparison of E_v with the transport along the top cell of Dᵈ⁻¹.

A k-cell of Desc^μ has an `inv` component at every marked entry. R_μ : Fib(S) → Desc^μ(Γ; γ) is restriction along the colimit's legs: E_x is the pullback along the leg at x, and E_v is (FIB-tr) along the colimit's cell at v, read as a lax cell between maps B_v → S.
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

For a context K, K° is K with all directions reversed. P_m(C) := lim_{(∂Dᵐ)°}(const C) carries the universal parallel pair u₀, v₀ of level-(m−1) cells into C. `C : ⋆^{≤n}` is the telescope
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

A multimap t : (X₁, …, Xₙ ▸ Z) is a map out of a list of objects, read as X₁ ⊗ … ⊗ Xₙ → Z. A map is the case n = 1. An input ⟦Dᵏ⟧ is a *shape input*: (B, ⟦Dᵏ⟧ ▸ C) is a lax k-cell between maps B → C, and (⟦Dᵏ⟧, B ▸ C) an oplax one. A cell at a shape input is `inv` if its full currying is. (OBJ-k), (T-fill) and (SUB-tail) apply at a shape input in any gap, and a gap mark (below) at a shape input is read on the cell itself.
- **Planar substitution** f ∘ ⟪L, g, R⟫ (g substituted into one slot of f, with L and R the other inputs) is a term former. Its laws are cells, given by
  (SLOT-coh): coh over a planar pasting context, with the side condition of §1.1 decided in the free planar multicategory on the context. A planar pasting context has objects, single-output multimaps, and cells of two kinds: `inv` cells in any slot, and directed cells in last slots of the last tree, in a linear context. The type is a type of cells between two parallel maps, never of maps between objects. Associativity, units, interchange of disjoint slots and the slot action on cells are instances.
  (SLOT-coh⊗): coh over Π ⊗ J, for Π a planar pasting context and J a shape generated from the point and the arrow by gluing along one object, filling a path with a new arrow and an `inv` 2-cell, and Gray products. Its generators (c, j) are `inv` once neither c nor j is an object, directed when c is directed and j is an object, and unmarked when c is an object and j is not. The type is a type of cells between two parallel maps, never of maps between objects. The side condition: J's derivation is checked, Π by itself is one of the planar pasting contexts above, the type is former-free apart from planar substitution and earlier instances of (SLOT-coh⊗), Π is the least subcontext containing the variables of the type's projection to Π, and the two top faces of that projection have equal images in Π's free strict planar multicategory.
- **Marks on canonical comparisons:** I → ⊤ is `inv` for I := μ(X, x : ( ▸ X)); μ(X, m : (A, W ▸ X) mix(A|W)) → A × W is `inv`; C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C) is `inv`.
- **Gap marks.** For t : (L, P, Q, R ▸ Z) with P, Q nonempty blocks, `t mix(P|Q)` says that every mixed cell of ⊗P against ⊗Q is sent to an `inv` cell. It holds if declared; if every input of P is `linv_p`, every input of Q is `linv_q`, and Z is `grpd_{p+q}`; if some input of P or Q is `grpd_1`; it is closed under cuts into L, P, Q or R; and it holds given inverse data for the square t ∘ (a, b), for generic a : (X, ⟦D¹⟧ ▸ A) and b : (⟦D¹⟧, Y ▸ W).

Write **T** for CaTT_G with the marks of §1.2 and the formers of §2.

## 3. Conversion

**Words** over a context are terms built from variables, identities, vertical composition and whiskering.

**The relation ≈** is the smallest equivalence on raw terms and types that is stable under substitutions typed in T_≈ (≈ and T_≈ are defined together), is a congruence for every term former of §1–§2, evidence included, **except in the arguments of a rigid former (below)**, and contains:
- (i) w ≈ w′ for words, each well typed in T itself, that are equal in the free algebra satisfying
  - (A) (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z);
  - (U) 1 ∗ₖ x = x = x ∗ₖ 1, and 1_a ∗ⱼ b = 1_{a ∗ⱼ b} = a ∗ⱼ 1_b wherever the whiskering is defined;
  - (D₀) f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b) for a 1-cell f and k ≥ 1, and its mirror image;
- (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted, and every σ typed in T_≈.

Congruence includes binder bodies (if c ≈ c′ over Γ, Δ, then Λ_Δ c ≈ Λ_Δ c′) and the context parameters of a binder (Δ, Θ, Γ), compared entry by entry with the same variables and marks and ≈-related types. Interchange is not in ≈: two words that differ by an interchange are not related, even though their images in 𝔉 agree.

**Displayed boundaries: every raw expression records its premises.** A raw expression is a context or telescope, a type, a term, a substitution, or a piece of evidence. The raw syntax satisfies one condition:

> **(D)** An expression built by a rule of T names the rule, and writes down every premise of that rule as a complete judgment, exactly as the premise is used. A part may be left unwritten only if it is computed from the parts that are written, by an operation on raw syntax that uses no typing and commutes with substitution.

- The *name of the rule* includes the former, the scheme and the clause concerned, and the certificate or template used.
- The *complete judgment* of a term t is t : A, with A written out down to ⋆ (the iterated sources and targets of t, its *boundary*). For a substitution, it includes the domain and the codomain. For evidence e, it is "e is evidence that t : A carries P", with the cell t : A (the *subject* of e) and P written, or the object, for an object mark. Under a binder it includes the types of the bound variables.
- *One exception.* When a mark holds by the rules of §1.2 (the first form of evidence, "t is `inv`"), the evidence is a leaf that writes the subject and the mark, and the derivation of the mark is not recorded. The same goes for further pure mark rules (below).

Examples:
- In coh_{Δ,A}[σ] and o[σ], the codomain of σ is fixed by Δ or by the name o, and σ passes every face as a separate entry. So the types of its entries are computed, and nothing more is written.
- FULL's body is written x. c : A ms, with A the type of c. ⟨h⟩, the lifts and ι write the whole sub-object, and ⟨h⟩ writes its evidence. The destructors of t : u → v carry u, v and the evidence for t.
- The evidence of a marked variable a, used at type A for the mark P, is written (a : A carries P; hyp_a). (FULL-mark) writes the point p.
- An instance inst(e, δ) writes the judgment of e and the clause. These fix the telescope that δ is a substitution into, and so the types of δ's entries.
- Evidence from a closure or entailment rule writes the rule and the whole substitution into its telescope, also the entries that its subject does not mention.

Below, these parts are omitted where the text gives them, as in inst(e, δ).

In T, typing is unique, so the boundary of a term is determined by the term, and terms with and without displayed boundaries correspond one to one. In T_≈, a term used at a boundary that it has only by conversion carries that boundary, also as the subject of evidence. Two applications of a rigid former then have identical arguments only if everything recorded in them is identical.

*Consequence (argued).* If a raw expression is derivable in T, then every judgment recorded in it, at any depth and under the binders above it, is derivable in T: the expression names its last rule and that rule's premises, and T has no conversion step, so induction applies. In particular, suppose that an expression built in T_≈ occurs in a T-type. Then every judgment recorded in it holds in T as written. A step that is typed only by conversion can therefore leave no trace in a T-type except where a parameter is not mentioned at all, or where a projection or instance is computed and its evidence disappears (item 5, the display lemma).

No clause of ≈ reads a mark. (i) compares words, and (ii) holds for every accepted coherence whose type is a pair of words, whatever the marks of σ. A mark rule such as (INV-pt) therefore adds no ≈-generator. The same holds for any **pure mark rule**: a rule whose conclusion is a mark for a property scheme, and which adds no term. Its premises must not compare how terms are written, and it must be sound in the interpretation of item 10. Such a rule adds no ≈-generator either. It only adds derivations of marks, which enlarges the set of substitutions typed in T_≈, and ≈ already quantifies over all of these. Evidence for `inv` is evidence for a property scheme, so it converts by congruence.

**Further rules.** Q1 is asked for T extended by any finite set of further rules of three kinds, each sound in the interpretation of item 10:
- pure mark rules;
- formers stated in universal-property form, binders included: an introduction, together with lifting rules in the pattern of (FULL-lift) and (tr-lift) that make a restriction an equivalence, with every comparison cell obtained as a lift. The restriction and the premises are built from coherences and congruent formers, applied to the former's arguments. Such a former is congruent for ≈, with the action that its lifts give;
- formers without such lifts, which are rigid.

Rules of all three kinds satisfy three conditions. Every new expression satisfies (D). No premise inspects how a term is written (for instance, no premise asks for a cell that is an identity coherence). The result type is a template in the premises, and is not computed by recursion on how they are written. Without the second condition Q1 fails for a trivial reason: from an identity coherence p ⇒ q, let a rigid former conclude ⊤ → o[p, q]. In T this needs p and q to be identical, but in T_≈ it applies to 1_f : f ⇒ f ; 1_y.

**Rigid formers.** Two kinds of former have no coherent action in their arguments, and are called *rigid*. Two applications of a rigid former are ≈ only if their arguments, evidence included, are identical. The rigid formers are:
- opaque definitions: o[σ] ≈ o[σ′] only if σ and σ′ are identical;
- *neutral eliminations of proof-relevant schemes:* an instance inst(e, δ) of a universal clause, and a projection π(t; e), when e is neutral (§1.2) and the scheme concerned is not a property scheme. For π(t; e) this is the scheme that e is evidence for, and for inst(e, δ) it is the scheme R that the clause concludes. So e, δ and t are compared literally.

At evidence that is not neutral, inst and π are not formers: they are computed as in §1.2, and the results are compared.

The type of a rigid application still converts: the type B_o[σ] of o[σ], and the type of a projection, are templates whose ≈-changes are carried by coherences. Every other former is congruent in all its arguments, (FIB-tr) included, whose action along a change of c, E or B comes from (tr-lift) at the candidate 2-cell that the change gives, and evidence for a property scheme converts with them. ≈ need not preserve types: π_σ ≈ π_σ′ can hold when Φ(∀Δ.Φ)[σ] and Φ(∀Δ.Φ)[σ′] are not ≈, if θ applies an opaque definition to a bound variable. This is harmless, since conversion uses ≈ only between types, and BREP's cone cells relate the two legs in T.

**T_≈** is T plus the rule: from Γ ⊢ t : A and A ≈ B with Γ ⊢ B, conclude Γ ⊢ t : B. Likewise, if e is evidence that t : A carries P, then e with its recorded subject rewritten to t : B is evidence that t : B carries P. T_≈ is **conservative** over T if every T-type over a T-context that is inhabited in T_≈ is inhabited in T, in every finite context and degree.

Write **≈_{AU}** for the relation generated in the same way by (A) and (U) alone, without (D₀), and T_{≈AU} for T with conversion along it. Words, (i) and (ii) are the same for ≈ and ≈_{AU}, except that only (A) and (U) are used.

## 4. What is known

All results here are unpublished unless cited.

1. **Former-free case.** For CaTT_G without marks or formers, T_≈ is conservative over T in every finite context and degree. For ≈_{AU} this holds by an unpublished argument. With (D₀) it holds by an unpublished argument that uses a resolution of the operad for (D₀), shown contractible as the nerve of a category of trees. Pure conservativity holds for whole telescopes, not only for single types.

2. **The pure part as a weak equivalence.** Let D be a finite context whose boundary terms are built from variables and coherences (a *pure computad*), with its marks forgotten.
   - A *raw algebra* is a globular set with an operation for every accepted coherence (Δ, A), of arity Δ, satisfying only the equations of substitution. HD is the raw algebra of terms over D.
   - V_∞D is the free algebra on D for the same operations modulo at least the equations (A), (U), (D₀) and (ii). U forgets it to a raw algebra, and e : HD → UV_∞D is the quotient.
   - Raw algebras carry a model structure in which every object is fibrant, trivial fibrations are the maps with the lifting property against the boundary inclusions of free globes, and weak equivalences are the maps that are essentially surjective at every prescribed parallel pair, in every dimension.
   - **Fact:** e is a weak equivalence. Consequences: for a fixed target value, the raw tuples decorated with a path to that value form a contractible Kan complex; these decorations are carried along raw substitutions on the nose; and two presentations of a pure computad that become equal in V_∞ are related by decorated maps, unique up to contractible choice.
   - Marks are forgotten in one direction only. Comparisons found without marks stay valid with them, and a coinductively invertible cell over a finite pure computad **without** marked variables has finite evidence. A marked context has inverses that HD lacks.

3. **Coherence of a Gray shape.** If G is a finite pure computad whose homs are strong Steiner complexes, whose endpoint graph is acyclic, and whose generators have face tables equal to their atoms' tables, then HG → U𝔉(G) is a weak equivalence and 𝔉(G) has discrete invertible cores. The cone shape over **one disk**, and the Gray tensors Dᵈ ⊗ D¹ and ∂Dᵈ ⊗ D¹ of a disk or its boundary with the arrow, satisfy these hypotheses. The first hypothesis alone is not enough: a 25-variable context has strong Steiner homs and fails. Cones over a general finite Θ need not satisfy them: a loop f : x → x makes the endpoint graph cyclic, and α : 1_f → 1_f gives a hom that is not loop-free.

4. **A self-braiding that is not an identity.** Over X, C : ⋆, f : X → C, α : 1_f → 1_f (a 3-cell), put A = α ▹ 1_f and B = 1_f ◃ α. The interchange coherence A ; B → B ; A inside the hom, followed by unit coherences back, is an `inv` 4-cell ℓ : A ; B → A ; B. ℓ has the same image in 𝔉 as 1_{A;B}, but no cell joins them: in the model with hom(X, C) = S², f the base point and α a generator of π₂(S²), ℓ is the Hopf element of π₃(S²). ℓ is former-free, so by item 1 it is no counterexample to conservativity. It shows that "comparisons with equal 𝔉-image are joined" is false over contexts with identity-boundary cells.

5. **Why rigid formers are rigid, and why boundaries are displayed.** Conversion is not conservative if ≈ is a congruence in the arguments of either kind of rigid former, or if (D) of §3 fails: if the boundary of a term argument, or the subject, scheme or clause of a piece of evidence, may be left out.
   - *Opaque definitions.* For o with arity (x, y : ⋆, f : x → y) and type ⋆, the type o[a, d, (f;g);k] → o[a, d, f;(g;k)] would be inhabited in T_≈ by an identity. It is not inhabited in a fragment of T with binders (proved and machine-checked), and is expected not to be in all of T (not proved).
   - *Neutral eliminations (dimension 1, for ≈ and for ≈_{AU}; argued).* Declare schemes Q(a : p ⇒ q) := ∃ b, c : p ⇒ q, R(f : x → y) := ∃ Z : ⋆, and P(f : x → y) := (∃ Z_* : ⋆) and (∀ δ : Π, f carries R), with Π = (i, j : ⋆, p, q : i → j, a : (p ⇒ q)^Q). Over (x, y : ⋆, f : (x → y)^P) put d = f ; 1_y. Take a₀ = coh_{D, w→w}[x, y, f] with D = (i, j, h : i → j) and w = h ; 1_j, and a₁ = 1_d. Both have type d ⇒ d, each with (S-coh′) evidence for Q. Let δᵢ := (x, y, d, d, aᵢ; (S-coh′)), and Zᵢ := π_Z(f; inst(e, δᵢ)) for the variable evidence e of f. Clause (ii) gives a₀ ≈ a₁, so congruence would give Z₀ ≈ Z₁, and 1_{Z₀} would inhabit Z₀ → Z₁. In T this type is not inhabited. To see this, give (S-coh′) evidence for Q at coh_{J, u→v}[γ] the bit 1 if u is a variable of J, and 0 otherwise. A conjugation keeps the bit, a variable takes the bit of the evidence put in its place, and other evidence has bit 0. Substitution does not change J, u or v, so the bits are stable under it. The bit is 0 for δ₀ and 1 for δ₁, since a₁ = coh_{D, h→h}[x, y, d]. Replace P by the scheme with three existential fields Z_*, Z⁰, Z¹ : ⋆, and interpret the Z-field of an instance at δ as the field that the bit of δ selects. No binder of §2 binds a Q-marked variable, so this commutes with substitution and interprets T. It sends Z₀ → Z₁ to a type Z⁰ → Z¹ between independent fields. At x = y = ⊤, f = 1_⊤, Z⁰ = ⊤ and Z¹ = μ(X), an inhabitant would be a map ⊤ → μ(X), against item 10. The same happens with (opq-mark) in place of the variable: for o with arity (x, y : ⋆, f : (x → y)^P), body f and mark P, unfolding o turns the type into Z₀ → Z₁. The example uses none of the formers of §§2.2–2.7.
   - *Undisplayed boundaries (dimension 1, for ≈ and for ≈_{AU}; argued, and machine-checked for its syntactic steps).* Suppose FULL's body were written without its boundary. Let H be the property scheme on 2-cells with no clauses. Let O be an opaque definition with arity (U, V : ⋆, r, s : U → V, t : (r ⇒ s)^H), type ⋆ and body ⊤. For a 2-cell a with H-evidence e, put
     - F_a := Full(⊤; y. a H),
     - G_a := Full(⊤; x. 1_{⟨x⟩_{F_a}} H),
     - p := ⟨1_⊤⟩_{G_a} ; ι,
     - j := ⟨p⟩_{F_a}, and b := (FULL-mark) at p,
     - Z(a, e) := O[⊤, F_a, j, j, 1_j; b].
     
     Let P(g) := ∀ δ : (i, k : ⋆, u : i → k, a : (u ⇒ u)^H), the map !_{Z(a, e_a)} : Z(a, e_a) → ⊤ carries `inv`, where e_a is the evidence of the marked entry a. Over (x, y : ⋆, f : (x → y)^P), take a₀ := coh_{D, (h;1_k) → h}[x, y, f], with D = (i, k : ⋆, h : i → k), with (S-coh′) evidence e₀.
     - In T_≈, the parameter (x, y, f, a₀) is typed by f ; 1_y ≈ f. Its instance gives `inv` evidence for !_{Z(a₀, e₀)}, so (DES) inhabits ⊤ → Z(a₀, e₀).
     - That type is a T-type, because Z(a, e) does not mention u. The substitution that produced it is illegal in T.
     - In T the type is not inhabited. An interpretation sends O[…; e] to the empty model μ(X) when e is (FULL-mark) at a body of the form 1_{⟨x⟩} whose inner evidence is (S-coh′) at the head (h;1_k) → h, and to a terminal object otherwise. Every raw instance of the clause has a parameter of type u ⇒ u, where that head cannot occur. So the interpretation is a map ⊤ → μ(X), against item 10.
     
     With displayed boundaries, the body inside Z(a₀, e₀) carries f ⇒ f, while the T-type's body carries f ; 1_y ⇒ f. O is rigid, so the two are not ≈. An opaque definition with evidence can replace (S-coh′) here.
   - *Undisplayed subjects of evidence (dimension 1, for ≈ and for ≈_{AU}; argued).* Suppose the evidence of a marked variable a were written hyp_a, and an instance inst(e, δ), without their subjects. Let H be the property scheme on 1-cells with no clauses. Let P(β : p ⇒ q) := ∀ (i : ⋆), 1_⊤ carries H. Let O be an opaque definition with arity (U : ⋆, t : (U → U)^H), type ⋆ and body ⊤. For P-evidence e put Z(e) := O[⊤, 1_⊤; inst(e, ⊤)]. Let P₂(g : x → y) := ∀ (i, k : ⋆, u : i → k, a : (u ⇒ u)^P), the map !_{Z(hyp_a)} : Z(hyp_a) → ⊤ carries `inv`. Take the context (x, y : ⋆, f : (x → y)^{P₂}, α : (f ; 1_y ⇒ f)^P).
     - In T_≈, (x, y, f, α; hyp_α) is a substitution into the telescope of P₂, because f ; 1_y ≈ f. Its instance gives `inv` evidence for !_{Z(hyp_α)}, so (DES) inhabits ⊤ → Z(hyp_α). This is a T-type.
     - In T it is not inhabited. Interpret O[U, t; e] as μ(X) if e is an instance inst(hyp_α, –), and as a terminal object otherwise. Read P and P₂ as schemes with no clauses, and instances of their clauses as evidence supplied directly. Only α has the evidence hyp_α, and no binder of §2 binds a P-marked variable, so this commutes with substitution. In T every instance of the clause of P₂ has a parameter a of type u ⇒ u, which is not α, so its Z is terminal and !_Z is invertible. (At a conjugate of hyp_α the instance is itself a conjugation, so its Z is terminal too.) An inhabitant would give a map ⊤ → μ(X), after x = y = ⊤, f = 1_⊤ and α a unitor: against item 10.

     With subjects displayed, the instance in T_≈ has the subject α : f ⇒ f, and the T-type has α : f ; 1_y ⇒ f. O is rigid, so the two are not ≈.
   - *Unnamed schemes (dimension 1, for ≈ and for ≈_{AU}; argued).* Suppose subjects are displayed, but inst(e, δ) does not name the scheme that e is evidence for, and δ is written as a substitution, without further annotation. Let H and O be as in the previous example. Let P(g) := ∀ (i, k : ⋆, u : i → k, a : u ⇒ u), 1_⊤ carries H, and let P′ be the same with a : u ; 1_k ⇒ u. For g : (⊤ → ⊤)^{P, P′} put Z(i, k, u, a, g) := O[⊤, 1_⊤; inst(hyp_g, (i, k, u, a))]. Let P₂(h : x → y) := ∀ (i, k : ⋆, u : i → k, a : u ⇒ u, g : (⊤ → ⊤)^{P, P′}), the map !_Z carries `inv`, with the instance taken from P. Take the context (x, y : ⋆, f : (x → y)^{P₂}, α : f ; 1_y ⇒ f, g : (⊤ → ⊤)^{P, P′}).
     - The raw type Z(x, y, f, α, g) is a T-type, with the instance taken from P′. In T_≈ the instance of P₂ at (x, y, f, α, g) is `inv` evidence for the same raw expression, with the instance taken from P. So ⊤ → Z(x, y, f, α, g) is inhabited in T_≈.
     - In T it is not inhabited. Read H as a scheme with one field Z_H : ⋆, and O[U, t; e] as that field of e. The field is μ(X) at an instance of P′'s clause and ⊤ at an instance of P's clause and at evidence given by any other rule. Conjugation keeps it, and a marked variable keeps its own field. In FULL, H is read without the field. Read P, P′ and P₂ as schemes with no clauses. In T, an instance of P₂ has a : u ⇒ u, so its Z is ⊤ and !_Z is `inv`. An inhabitant would give a map ⊤ → μ(X), against item 10.

     When the scheme is named, the two instances are different expressions.
   - *Display lemma (argued).* With (D), let B be a T-type over a telescope Π and δ′ a substitution into Π typed in T_≈. Substituting δ′ can make the evidence of a projection or instance in B non-neutral. The projection or instance is then computed, and its subject can disappear. Let Π₀ be the part of Π whose variables occur in B outside every projection and instance that is computed under δ′. It is closed downward, because every occurrence displays its type. If B[δ′] is a T-type, then the restriction of δ′ to Π₀, with marks forgotten, is typed in T, because each of its components appears in B[δ′] with its boundary. The lemma says nothing about the other components of δ′, or about evidence. For those one needs T-inhabitants of the rest of the telescope over the restricted δ′, with evidence whose computed projections and instances in B are the same. That is a case of Q1 for telescopes. The restriction to Π₀ is needed: for Q(a : p ⇒ q) := ∃ b : ⊤ → ⊤ and o opaque of arity (t : ⊤ → ⊤) and type ⋆, the type o[π_b(a; hyp_a)] over (i, k : ⋆, u : i → k, a : (u ⇒ u)^Q) becomes the T-type o[1_⊤] at any a₀ : f ; 1_y ⇒ f with (S-intro) evidence b := 1_⊤. The lemma is also false for a bare term in place of B: for the variable a over (i, k, u, a : u ⇒ u), the substitution above gives the T-term a₀, whose type in T is not of the form u ⇒ u.
   - The first two are the only sources of neutral output that is proof-relevant and depends on a convertible argument. The legs and diagram marks of BREP, the entries of positive contexts, the premises of FULL and SUB, and the gap and object marks carry only property marks, and the operation symbols of §2 come with lifting rules.

6. **Actions of the formers at supplied changes (argued).** Every former of §2 except planar substitution has a coherent invertible cylinder action, (C1)–(C5), along *supplied* changes: changes given with a comparison of each boundary over the preceding changes and the transport of each variable. The actions are built from the lifting rules by relative filling of the pair (lift, comparison). For DES, BREP at a change of θ, FULL, SUB and DESC this is written out. For BREP at a change of Δ, (C1), (C2′) and the comparison for composites are written out, and (C3)–(C5) in all dimensions are not. For planar substitution and its coherences, cylinders of multimaps have not been defined.

7. **Fibre uniqueness (argued).** (FU) holds for DES (contractible inverse data), for (FIB-tr) (a change of c, E or B moves λ_c to a distinguished 2-cell over the new cell, whose lift by (tr-lift) is the comparison, invertible by (tr-cc) and unique up to the higher lifts), for BREP at a change of θ (transport of cones is essentially bijective), for BREP's legs and cone cells (from Λ and η), for FULL and SUB, also at changes of L, of the body c and of the profile, provided c has an action along a change of its point variable (lifts one level apart; for SUB at every level, by (SUB-cons) applied to the two projections of the pseudo pullback Sub ×_L Sub), for DESC₀ and DESC_{k+1} (restriction is essentially bijective along cocartesian cells), and for the truncation fillers. For the formers listed in Q2 (iii) it is not known.

8. **Bodies, reduced to (FU) and one compatibility (argued).** Let c be a body over Γ, Δ built from variables, pure coherences and applications of formers with (FU). A *decorated* change of presentation of a computed telescope (one that comes with a path in V_∞ to the identity, item 2) and a word conversion inside c give two paths p, q between the values of c at the two presentations. Both lie in the image of one contractible space: the space of choices of the formers' arguments and changes, an iterated fibre product of contractible fibres, times the space of decorations of item 2. That does not yet make p and q homotopic relative to their ends, because their lifts to that space can have different ends over the same values. They are homotopic, with all higher joins, if the lifts of the ends agree or a comparison between them is supplied. That is the case if the reflexivity cells (C2′) of the formers' actions are compatible with e : HD → UV_∞D. Changes must be constant on the arguments of rigid applications, which have no action; such applications inside a body are moved only by the binder's own cells (for BREP, the cone cells along a model morphism).

9. **Pitfalls that T avoids.** Conservativity fails for rules with a premise that compares how terms are written (for instance one asking for a witness that is an identity coherence), for a former with an introduction and a separately chosen comparison not related to it by a triangle, and for a binder whose result type is computed from its body. In T, no premise inspects writing beyond the mark rules of FULL and SUB, which accept every bracketing and skip identities; every inverse is a destructor of (DES); every η and naturality cell is derived from a lift; the fibration data are half-adjoint; and result types are templates or are computed only from contexts with pure boundary terms.

10. **Non-degeneracy** (a soundness sketch: T is interpreted in (∞,ω)-categories, each former read as the stated universal construction). In T there is no closed term ⊤ → μ(X); over (x, y : ⋆, f, g : x → y) there is no term f → g; over (x, y : ⋆, f : x → y) f is not invertible.

## 5. The reduction, and what it leaves

A proof of conservativity can carry decorated comparisons (item 2) through a T_≈ derivation, and use the actions (item 6) at every congruence step inside a former. Bodies are handled by item 8, given (FU) for every former that occurs in them and one compatibility. Rigid applications may occur in bodies, applied to bound variables. A rigid application whose arguments are typed only by conversion must be replaced by one typed in T. So the translation elaborates every term, the arguments of rigid applications included, to a T-term at an elaborated type. It compares elaborated and original terms only through congruent formers. Suppose a T-type is reached by conversion from a type A_≈. By rigidity, every rigid application in it has the same arguments as in A_≈, and these are typed in T, so the comparison there is the identity. What is left:

- **(FU) where it is not known** (Q2 (iii)).
- **(B′) The end compatibility of item 8:** the reflexivity cells of the formers' actions are compatible with e, so that a decorated change and a word conversion with the same values have lifts with the same ends.
- **(G) Gluing of computed shapes over a general index.** Cone, Tr_n and Desc^μ are defined one generator of the index at a time. At a generator v, the comparison between two presentations is made over the shape on the closure of v's faces, because a compound face is decorated by several lower generators. Item 3 applies when that shape satisfies its hypotheses, which holds for one disk. When the index has loops or cells with identity boundaries, the closure need not satisfy them, and item 4 shows that 𝔉 then has parallel comparisons with equal image that are not joined. The changes that a ≈-derivation produces are only those whose comparisons are A, U and D₀ coherences and their inverses, so ℓ is not one of them. Whether that restriction is enough is the question. *Known (argued):* (G) holds for Cone and every Tr_n over every finite index without marked variables, for every admissible choice of cone terms, given the conclusion of item 3 for Cone(R; c) and Tr_n(R; c) over every pasting context R, and given that Tr_n's term over (l, t) depends only on the closure of l and on t. The proof cones the shape once more and contracts back by a substitution. Invertible loops at a cone value with fixed type then form a contractible space, by induction on the generators of the index. Over marked variables an invertible cell need not have the same variables as its source, so that step fails. Desc^μ has no apex.

## 6. Questions

**Q1 (main).** Is T_≈ conservative over T, in every finite context and degree, with every rule of every former of §2 at every dimension, user-declared schemes included, and with ≈ as in §3, rigid formers included, with raw syntax satisfying (D) (§3), and with any further rules of the kinds listed in §3? Prove it, or give a T-type over a T-context that is inhabited in T_≈ and not in T, with its least dimension.

If you prove Q1, identify a natural class of rules for which your proof works. In particular, say whether it still works when a rigid former is given a coherent action and made congruent: an opaque definition with a rule exporting its body's action, or a scheme declaration that supplies naturality data for its neutral instances.

**Q2 (fallbacks, if Q1 is out of reach).**
- (i) Decide Q1 for ≈_{AU}.
- (ii) Decide Q1 for the formers (DES), (BREP) at every Δ and (FULL), with arbitrary bodies.
- (iii) Prove or refute (FU), in the sense of §1.3, for BREP at a change of Δ with (C3)–(C5), for the companion cells d°, r° at a change of base model, for nested μ with parameters, for gap marks in FULL's premise along a change of their inputs or output, for planar substitution with (SLOT-coh) and (SLOT-coh⊗); and prove or refute (B′) of §5.
- (iv) Prove or refute (G) for Desc^μ over every finite pure index, and for Cone and Tr_n over indices with marked variables: that the generator-by-generator comparison of two presentations related by a ≈-derivation (a change of context parameter, §1.3) is well defined up to contractible choice, relative to the faces already compared. If (G) fails, give the index and say what must replace it.

**Q3.** If Q1 fails, say whether the failure comes only from the written form that a mark rule matches. If so, decide Q1 again with that rule closed under ≈.

## 7. What counts as an answer

- For Q1 and Q2 (i)–(ii), a proof or a counterexample using only the formers of §2 with their stated rules.
- T is defined with one admissible choice of each chosen term (the Π, the shape decorations, the fillers). A proof must work for every admissible choice. A counterexample must work for every admissible choice as well.
- An argument that derives any of the statements of item 10 has misread a rule.
