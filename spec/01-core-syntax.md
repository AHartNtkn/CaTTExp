# Chapter 1. Core syntax

This chapter fixes the syntax and the judgments shared by every later chapter. It is Finster–Mimram's CaTT, parameterised in two places:
- a **signature** of operation symbols (constants are the operation symbols with no arguments), through which every later kernel extension (limits, free objects, the closed structure) adds its term formers;
- the **side condition** of the `coh` rule. This chapter states the rule with the side condition as a parameter. Chapter 2 gives the side condition the kernel uses; plain CaTT's is given here as the reference instance.

Metatheory proved once for the parameterised rules holds for every instance, so substitution admissibility and checker completeness below cover the lax core of chapter 2 as well.

## 1.1 Raw syntax

```
Contexts       Γ, Δ ::= ε | Γ, x : A
Types          A, B ::= ⋆ | t →_A u
Terms          t, u ::= x | c | coh_{Δ, A}[σ] | h[σ]
Substitutions  σ, τ ::= ⟨⟩ | ⟨σ, x ↦ t⟩
```

- `c` ranges over the constants of the signature 𝕊. Each constant has a closed type `ty(c)` and a decidable validity predicate `Valid(c)`.
- `coh_{Δ, A}[σ]` is a coherence over the context Δ, at the type A (which must be an arrow type), substituted by σ.
- `h[σ]` is an **operation symbol** h applied to a substitution σ. Each operation symbol h of the signature has an **arity context** Γ_h, a type A_h with Γ_h ⊢ A_h, and a decidable validity predicate `Valid(h)`. An operation symbol works like a coherence whose context and type are fixed by the signature, not by the term: σ supplies its arguments, and h[σ] has type A_h[σ]. A constant c is the case Γ_h = ε, so `c` abbreviates c[⟨⟩].
- The **dimension** of a type is dim ⋆ = −1 and dim (t →_A u) = dim A + 1. The dimension of a term is the dimension of its type plus one, so objects have dimension 0.
- Substitution `t[σ]`, `A[σ]`, `σ ∘ τ` acts on raw syntax by replacing variables; on an operation symbol it acts on the arguments, `h[σ][τ] = h[σ ∘ τ]`, as on a coherence. It is the only operation on terms, and it is syntactic: there is no other definitional equality (chapter 0, §0.3).

**Binders (BREP).** The kernel's main binding former, BREP (chapter 9, §9.3), adds a binder, cone targets and the term formers of representability:
```
Binders        β ::= X₁ … X_m. Δ        Δ a context whose first entries are the sorts X_i : ⋆ (m ≥ 0; Δ may be empty)
Cone targets   Φ ::= (Θ, θ)             Θ a finite diagram context, θ a substitution into Θ over the surrounding context and Δ
Terms          t, u ::= … | ∀(β; Φ) | π_g(β; Φ; A, σ) | Λ(β; Φ; W, c) | β_σ | cone_h
```
- In `X₁ … X_m. Δ`, the sorts and every variable declared in Δ are **bound**. The free variables of β and Φ are the variables of the surrounding context that they mention (the parameters).
- `∀(β; Φ)` is the representing object ∀Δ.Φ. Write Φ(W) for the cone context Cone(Θ; W)[θ] of chapter 5, §5.4.
- For a carrier A and a model σ : Δ[A/X], `π_g(β; Φ; A, σ)` is the cell g of the leg π_σ : Φ(∀Δ.Φ)[A/X, σ].
- For an object W over the surrounding context alone (no variable of Δ) and a cone c : Φ(W) over the surrounding context and Δ, `Λ(β; Φ; W, c)` is the factorization W → ∀Δ.Φ. On cells, a k-cell body between bodies gives a k-cell between the Λs.
- β_σ and cone_h are the invertible comparison cells of BREP-β and BREP-cone (cone_h along a strong model morphism h). Their inverses are (DES)'s, and η_f is derived from Λ on cells (§9.3). Higher levels are the same formers at cell bodies (§9.3), so they need no further syntax.
- **Derived notation.** With Δ empty, ∀((); (Θ, θ)) is the limit lim_Θ[θ] of chapter 6, and its legs are the universal cone. With Φ = X_k, ∀Δ.X_k is the initial model μΔ, and INIT's formers are notation for BREP terms (chapter 9, §9.3, Proposition B.1): μ ↦ ∀Δ.X_k, the generic model (the structure that the initial model carries) η_y ↦ Λ of y's component at the variable model, rec_σ ↦ π_σ, rec_y ↦ β_σ at y's body, uni ↦ the composite of η, Λ on cells and the cone cells.
- Bound variables are **locally nameless**: inside a binder, the sorts and Δ's variables form a separate syntactic class (`bvar d j`: entry j of the binder d levels out), while free variables stay de Bruijn levels. Substitution acts on the parameters only, `∀(β; Φ)[τ] = ∀(β[τ]; Φ[τ])`, with no shift and no possible capture, and likewise for the other formers. Λ's body lives over the surrounding context and Δ; in Agda it is passed as tag entries of the binder's telescope, so the kernel's telescope premise types it. Checking a binder opens Δ with fresh free variables. Extending a context still never renames.
- Equality of terms stays syntactic identity. Positivity of Δ in its sorts and the target condition on Φ (§9.3) are typing side conditions, not part of the grammar.

**Binders (FULL).** The second binding former, FULL (chapter 6, §6.8), forms the full sub-object of an object on the points where a given term has given marks (FULL-inv: a cell is `inv`). Its premise binds one point variable.
```
Terms   t, u ::= … | Full(L; x. c : A ms) | ι | ⟨h : W → L⟩ | ε_h | ᾱ | E_α
```

**Binders (SUB).** The third binding former, SUB (chapter 6, §6.9), forms the wide sub-object of an object on the cells that carry given marks at each level (the groupoid core: `inv` at every level). Its premises bind a generic cell of each restricted level, and for an `inv` tail a generic object X with a cell of 𝒦(X, W).
```
Terms   t, u ::= … | Sub(L; π) | ι | ⟨h : W → L⟩ | ε_h | β̄ | E_β | ē
```

**Binders (G-abs).** The fourth binding former, (G-abs) (chapter 6, §6.10), extends a section over a generic point g of a groupoid G to a section over G. Its term premises bind g.
```
Terms   t, u ::= … | abs(G, q, r; g. t : A) | β_t        and their (LIFT) analogues at higher levels
```

**Binders (CYL-ind).** The fifth binding former, cylinder induction (chapter 3, §3.9), moves a term or a piece of evidence along an `inv` cylinder of parameters δ : Π. Its premise A lives over the telescope E_δ = (δ′ : Π, c : δ ⇝ δ′, q⃗), whose variables it binds.
```
Terms   t, u ::= … | ind(Π, δ, A; d; δ′, c, q⃗) | comp(Π, δ, A; d)        and, with the same forms, evidence and comparisons e ≈_c e′
```

**Displayed boundaries.** Every term argument of a former is written with its type, and so with its iterated sources and targets. An argument t of type u →_B v is written t : u →_B v. No rule has to infer the type of an argument. The general condition is that an expression names the rule that builds it and records every premise of that rule as a complete judgment. A part is left out only if it is computed from the parts that are written, by an operation on raw syntax that uses no typing and commutes with substitution. This is CaTT's own convention: in coh_{Δ, A}[σ], σ passes every face of an argument as a separate entry. For each former:

| Former | Raw arguments | What displays the boundaries |
|---|---|---|
| `coh_{Δ, A}[σ]`, `h[σ]`, opaque definitions | σ | the arity context lists every face as an entry. For (DES), t⁻ˡ is t⁻ˡ[u, v, t], with the entries on which the types of u and v depend |
| ∀(β; Φ), and the entries of a positive context | θ; the sources, targets and base parts of the entries | θ is a substitution into Θ. In an (OP) entry, S, T, d♭ : S[t] → T[t] and s : S → T[t] are written, and in a (CELL) entry S, T, u, v, β♭ : u[t] ⇒ v[t] and the cell β over it. The cells s[t] ≅ d♭ and β[t] ≅ β♭ are written with both ends (§9.3) |
| π_g(β; Φ; A, σ), β_σ, cone_h | (β; Φ; A, σ); for β_σ also W and c; for cone_h the models σ, τ and h | σ is a substitution into Δ[A/X], and h is a substitution into the arrow context Δ^→, which lists both models |
| Λ(β; Φ; W, c) | W and c; for Λ on cells also the prescribed boundary maps or cells into ∀Δ.Φ | c is a substitution into the cone context Φ(W), or into its cylinder relative to that boundary |
| Full(L; x. c : A ms) | L, A, c, ms | the type A of the body, over Γ, x : ⊤ → L |
| ι, ⟨h : W → L⟩, ε_h of FULL and SUB | the data of the sub-object; W and h | L is part of the data, and W is written |
| ᾱ, E_α of (FULL-lift); β̄, E_β of (SUB-lift); ē of (SUB-cons) | the data of the sub-object, W, the parallel cells u, u′ with their iterated faces, and the cell lifted | u and u′ fix the type of the cell lifted |
| abs, β_t of (G-abs), and their (LIFT) analogues | G, q : Y → G, r : P → Y; the section t over Γ, g and, at higher levels, the two sections of P → Y that are joined | the type of t over Γ, g, and the two sections with their types |
| ind, comp of (CYL-ind) | Π, δ, A over E_δ, d, and the substitution (δ′, c, q⃗) | Π and δ fix E_δ. The type of d is A[δ, 1, refl⃗], and (δ′, c, q⃗) is a substitution into E_δ. `ind(A; d; δ′, c, q⃗)` abbreviates the full form |
| f ∘ ⟪L, g, R⟫ | L, R, f : (L, Y, R ▸ Z), g : (P ▸ Y) | the blocks L, P, R and the objects Y, Z are written. For cells, so are their faces (chapter 8, §8.1) |
| a projection π(t; e) of a scheme, or an instance of one of its ∀-clauses (chapter 3, §3.9) | the scheme and the clause; t with its type, the evidence e, and for an instance the arguments δ of the clause | the scheme and the clause fix the context that δ is a substitution into |
| evidence (chapter 3, §§3.7, 3.9), as an argument | the cell or object that it is about, with its type; the scheme it is evidence for; the terms in it; for a certificate, its rule and the substitution into that rule's context; for (FULL-mark), the point p | every cell named in it is written with its type: s, s′, l, r in `inv(t; s, s′, l, r; …)`, the map p : S → T in `rel(p; e)`, the ends of the cell in `conj` |

- **Notation.** The rules of this spec omit a displayed type when the surrounding text gives it. So `t⁻ˡ`, `⟨h⟩`, `ᾱ` and `Full(L; x. c ms)` abbreviate the forms in the table.
- **Rules.** The premise for an argument t : A is Γ ⊢ t : A at the type written. Substitution acts on it as (t : A)[σ] = t[σ] : A[σ], under binders and in evidence too. Two terms are identical when their displayed types are too.
- **This choice concerns the syntax only.** A term has at most one type in a context (§1.5). So the type that is displayed is determined by the term, and erasing the displayed types is a bijection from the derivable judgments with displayed types to those without. The bijection commutes with substitution, by uniqueness and the substitution lemma.
- **What it is for.** If the surface has conversion along ≈ (Q0.3), an argument may have the type at which it is used only up to ≈, and the arguments of some formers, such as opaque definitions, are compared literally. The displayed type records the type at which an argument is used (`notes/conservativity-reduction.md` §9, (D)). A user does not write these types: the surface fills them in, as it fills in the lower entries of σ (Q1.2).

**Status.** Agda-checked: raw syntax and substitution, `CaTTExp.Syntax` (de Bruijn levels, so extending a context never renames); with binders, `CaTTExp.Binder.Syntax` (locally nameless) and `CaTTExp.Binder.Subst`. BREP's formers are an instance of the generic binder interface, `CaTTExp.Binder.Brep` (∀ and π for every diagram Θ, Λ at dimension 0 for every Θ; for the one-object diagram also Λ on cells, β, η and the cone rule), with comparison cells at general diagrams of dimension ≤ 1, the inverse laws and the coherence clauses (C1)–(C3) at the one-object diagram in `CaTTExp.Binder.BrepCoh`. INIT's formers (`CaTTExp.Binder.Init`, with laws in `InitLaws`) and the limit operation symbols (`CaTTExp.Binder.LimHeads`) translate into BREP terms with their stated types, checked on examples (`Binder/BrepInit`, `BrepInitExamples`, `BrepInitCohExamples`, `Binder/BrepLim`). Open (ledger S52(b1), (b2′), (b3), (b5′)): BinderLaws (substitution stability) for BREP's interfaces, cones over diagrams of dimension ≥ 2, uni_y, and the clauses (C1)–(C4) at a general diagram. Displayed boundaries in Rocq: a former's rule is computed from its name and index without typing (`rule_of`, `rocq/Kernel`), so every type that a rule mentions is in the index or the arity. Certificate rows display their types too (`Kernel/Certificates.v`: inv-intro rows carry the subject's type, which fixes those of s, s′, l and r; conjugation rows carry the type of t and t′ and the direction of θ). The older tree-shaped `Ev` of `Kernel/Evidence.v` still holds bare terms; it is superseded by certificates (owner in `notes/port-scope.md`, R6). The positivity check covers the fragment whose sources are X or X-free and whose targets are X or ⊤ (the other targets of §9.3: ledger S77(q)). **Source:** `notes/agda-sketch-findings.md` "What is formalized"; `notes/binder-representability.md` §1–2.

## 1.2 Judgments

```
Γ ⊢           Γ is a well-formed context
Γ ⊢ A         A is a well-formed type in Γ
Γ ⊢ t : A     t is a term of type A in Γ
Δ ⊢ σ : Γ     σ is a substitution from Γ into Δ
Γ ⊢ps         Γ is a pasting context
```

### Rules for contexts, types, terms and substitutions

```
                    Γ ⊢    Γ ⊢ A                Γ ⊢                Γ ⊢ t : A    Γ ⊢ u : A
──────── (ε)       ─────────────── (ext)       ────── (⋆)          ─────────────────────── (→)
  ε ⊢               Γ, x : A ⊢                 Γ ⊢ ⋆                 Γ ⊢ t →_A u

Γ ⊢    (x : A) ∈ Γ              Γ ⊢    Valid(c)              Δ ⊢ σ : Γ_h    Valid(h)
───────────────── (var)        ───────────────── (const)     ──────────────────────────── (op)
   Γ ⊢ x : A                     Γ ⊢ c : ty(c)                 Δ ⊢ h[σ] : A_h[σ]

  Δ ⊢                   Δ ⊢ σ : Γ    Δ ⊢ t : A[σ]
────────── (⟨⟩)        ───────────────────────────── (ext-sub)
Δ ⊢ ⟨⟩ : ε              Δ ⊢ ⟨σ, x ↦ t⟩ : Γ, x : A
```

**Side condition.** (const) checks `Valid(c)` and (op) checks `Valid(h)`, which every signature must make decidable. (const) is (op) at Γ_h = ε. The other rules have none.

**Status.** For constants: Agda-checked, `CaTTExp.TypingWith` (parameterised in 𝕊 and in the side condition). For operation symbols with a non-empty arity: Agda-checked in the kernel with binders, where an operation symbol is a binder with empty telescope and closed data and its binder rule is (op) (`CaTTExp.Binder.HonestHeads`; families given by arities and types, `CaTTExp.Binder.HeadSpec`; lim_Γ and the universal cone, `CaTTExp.Binder.LimHeads`; ledger S27b). uni^w and uni^y are operation symbols too, generic over the horn shape (`CaTTExp.Binder.UniHeads`), instantiated for the horns built so far, the arrow with n ≤ 1 (S27 (e)). The checker `CaTTExp.CheckWith` is certified (every success returns a derivation) and complete (`CaTTExp.Completeness`), so all five judgments are decidable, given that equality of constants is decidable and `valid?` is complete. **Source:** `notes/agda-sketch-findings.md`; ledger A1, A2 (closed).

## 1.3 Pasting contexts

A pasting context is a context that presents a globular pasting diagram, listed in a canonical order. The judgment is Finster–Mimram's, through an auxiliary judgment `Γ ⊢ps x : A` ("Γ is a partial pasting context whose current dangling variable is x : A").

```
───────────────────── (pss)
(x : ⋆) ⊢ps x : ⋆

Γ ⊢ps x : A
──────────────────────────────────────────── (pse)     y, f fresh
Γ, y : A, f : x →_A y ⊢ps f : x →_A y

Γ ⊢ps f : x →_A y                    Γ ⊢ps x : ⋆
──────────────────── (psd)          ─────────────── (ps)
Γ ⊢ps y : A                            Γ ⊢ps
```

**Boundaries.** For a pasting context Γ of dimension n and k < n, the source and target k-boundaries ∂⁻_k Γ and ∂⁺_k Γ are the sub-pasting contexts obtained by dropping every variable of dimension > k and, at dimension k, keeping the first (source) or last (target) variable of each maximal chain. Write ∂^± Γ for ∂^±_{n−1} Γ.

**Decision procedure.** Parse Γ left to right; at each object, descend with (psd) to the dimension of the next variable; reject on a mismatch. Equivalently, parse Γ to a Batanin tree and compare it with the context the tree generates.

**Example.**
- `(x : ⋆, y : ⋆, f : x → y, z : ⋆, g : y → z)` is a pasting context: a composable pair. Its source boundary is `(x : ⋆)` and its target boundary is `(z : ⋆)`.
- The 2-sphere `(x, y : ⋆, f, g : x → y, α, β : f ⇒ g)` is not: after (pse) adds α, (psd) can only move to g, and β would need a source variable equal to the dangling variable, which is g, not f.

**Semantics.** A pasting context Γ presents a pasting diagram, i.e. an object of Joyal's Θ. In a strict ω-category, Γ presents the free strict ω-category ν(λΓ) (Steiner), whose cells are determined by their supports (chapter 2, §2.2).

**Status.** Agda-checked: the judgments `CaTTExp.Pasting`; tree construction `CaTTExp.PastingTrees` (`psOf`); deterministic decision `CaTTExp.PastingCheck`. **Source:** `notes/agda-sketch-findings.md`; Finster–Mimram, *A type-theoretical definition of weak ω-categories* (LICS 2017).

## 1.4 The coherence rule

```
Δ ⊢ps     Δ ⊢ t →_A u     SC(Δ, t →_A u)     Γ ⊢ σ : Δ
──────────────────────────────────────────────────────── (coh)
         Γ ⊢ coh_{Δ, t →_A u}[σ] : (t →_A u)[σ]
```

**Side condition.** `SC(Δ, t →_A u)` is a decidable predicate that sees **only** the coherence's own pasting context Δ and its type. It never looks at Γ or σ. This is what makes substitution admissible for every choice of SC (§1.5).

The kernel's side condition is the lax one of chapter 2. For reference, plain CaTT's is:

```
(full coherence)   Var(t : A) = Var(Δ) = Var(u : A)
(operation)        Var(t : A) = Var(∂⁻Δ)   and   Var(u : A) = Var(∂⁺Δ),   with dim A + 2 = dim Δ
```

where Var(t : A) is the set of variables of t and of the terms in A.

**Operation-free types (ledger S69).** Every side condition of the kernel also asks that Δ and t →_A u be **operation-free**: no operation symbol h[σ] of positive arity and no binder former (∀, π, Λ, BREP's comparison cells, or any other former of a later chapter) occurs in them, at any depth (inside nested coherences too). Operation symbols may occur freely in σ. A constant (an operation symbol of empty arity) may occur only if its type is closed. The spec makes every constant's type closed (§1.1), and the kernel checks it at this point, since a constant with an open type would let the variable check accept types that are not coherences of Δ (ledger S70). With that, constants in fact never occur in a typable coherence type: over a pasting context every well-typed operation-free term is either closed, with a closed type, or constant-free, and a type that passes the variable check uses Δ's variables in each side, so it is constant-free (connectedness of pasting contexts and non-emptiness of Var(Δ), ∂⁻Δ, ∂⁺Δ). So allowing constants here, rather than forbidding them, changes no judgment. **Agda-checked** for the kernel with binders, every signature and every mark judgment (`Binder/CohConstFree`: `coh-const-free`, and `Same`, which shows that the kernel whose side condition also forbids constants derives the same judgments). The Agda check is stricter than this paragraph in one respect: it rejects every binder occurrence, operation symbols of empty arity included. The only exception is chapter 3's destructors t⁻ˡ, t⁻ʳ, λ_t, ρ_t, which two-tier L reads through their cell argument t (`Gray/DesSide`, ledger E4); plain CaTT's side condition excludes them like every other former.

*Why.* The coherence rule speaks about the cells of the pasting context Δ. An operation symbol is a former of the signature, not a cell of Δ, so the variable check says nothing about it, and without the premise it accepts unsound types. Over the 0-disc (x : ⋆), with X × X := lim_Two[x, x] and its legs π₁, π₂, both legs use the only variable x, so the variable check accepts `coh_{(x:⋆), π₁ → π₂}[x] : π₁ ⇒ π₂ : X × X → X`. In 𝒦 this has no interpretation: for X a two-element set the homs of Set are discrete and π₁ ≠ π₂. Likewise it accepts h[(f;g);k] → h[f;(g;k)] for every operation symbol h, which is an instance of h's functoriality, not a coherence of Δ. Chapter 2's 𝔉-images (§2.2) are defined only on variables and coherences, so L's clause already presupposes the premise; this paragraph makes it explicit for every side condition. Cells of the form h[α] for a coherence α are obtained from h's own rules (naturality, chapter 5; BREP's universal property, chapter 9), never from `coh`.

**Decision procedure.** For plain CaTT: check operation-freeness (a syntactic traversal), then compute the two variable sets and compare. For the lax side condition: chapter 2, §2.2 and §2.5.

**Example (plain CaTT).** Over the composable pair Δ above, take A = ⋆, t = x, u = z. Then Var(x : ⋆) = {x} = Var(∂⁻Δ) and Var(z : ⋆) = {z} = Var(∂⁺Δ), so `coh_{Δ, x → z}` is the composite of f and g, written f ; g after substitution. The "inverse" `coh_{(x,y,f), y → x}` is rejected: Var(y : ⋆) = {y} ≠ {x} = Var(∂⁻(x, y, f)).

**Semantics.** In a model, a coherence over Δ with the operation side condition is a chosen composite of the pasting diagram Δ; with the full-coherence condition it is a chosen cell between two parallel composites that are equal in the free strict ω-category, and it is invertible (Benjamin–Markakis, arXiv 2406.12127).

**Status.** Agda-checked for every decidable SC: `CaTTExp.TypingWith` (the rule), `CaTTExp.Typing` (the CaTT instance), `CaTTExp.Gray.Typing` (the L instance, chapter 2). Operation-free types in the kernel with binders (S69): `CaTTExp.Binder.Typing` (`cattSide` = `headFree` ∧ the variable check), with the defect and the repair machine-checked in `CaTTExp.Binder.CohHeadFree` (under the variable check alone the certified checker derives π₁ ⇒ π₂ above; under `cattSide` the term has no derivation at any type; every typable coherence has a operation-free context and type; on operation-free data the two checks agree), and for a constant with an open type in `CaTTExp.Binder.CohHeadFreeOpen` (S70). L's side condition on binder syntax, `Gray/DesSide.graySideD`, already rejects every former other than the destructors (for the `cellArg` instances in use, `cellArgD` and `cellArgI`). Soundness of plain CaTT in every strict ω-category: Agda-checked, `CaTTExp.Strict.OmegaSound.sound-in` (ledger A3a). **Source:** `notes/agda-sketch-findings.md`; `notes/strict-omega-soundness.md`.

## 1.5 Metatheorems

| Statement | Status | Where |
|---|---|---|
| **Substitution.** Δ ⊢ σ : Γ and Γ ⊢ t : A give Δ ⊢ t[σ] : A[σ]; likewise for types and substitutions. Holds for every side condition. | Agda-checked, operation symbols included: an operation symbol is a binder with empty telescope and closed data, whose binder rule is (op) | `CaTTExp.Subst` (ledger A1); operation symbols `CaTTExp.Binder.Heads` (`head-laws`), `HonestHeads` (`op-intro`, `op-inv`), `HeadSpec` (S27b) |
| **Decidability.** All five judgments are decidable, by a certified and complete checker, given decidable equality of operation symbols and decidable `Valid`. | Agda-checked, operation symbols included | `CaTTExp.CheckWith`, `CaTTExp.Completeness` (A2); operation symbols through `CaTTExp.Binder.CheckWith`, `Completeness` and `head-laws` (S27b) |
| **Uniqueness of types.** Γ ⊢ t : A and Γ ⊢ t : B give A = B. | Rocq-checked, for every table of formers whose result type is computed from the former and its arguments | `TypingWith.type_unique`, `Kernel/Typing.ok_unique` |
| **Weakening.** Γ ⊢ J gives Γ, x : B ⊢ J. | Agda-checked | `CaTTExp.Weakening` |
| **Suspension.** For constant-free syntax, Σ preserves all judgments, both side conditions and the pasting judgment. With operation symbols: for syntax whose operation symbols all have a provided suspension Σh (below), under plain CaTT's side condition and a mark judgment that Σ preserves (proved for (MARK) alone). | Agda-checked | `CaTTExp.Suspension`; operation symbols `CaTTExp.Binder.Suspension`, `SpecSusp`, `DesSusp` (S27c) |
| **Constant substitutions.** For constant-free Γ, (c : ⋆) ⊢ !_Γ : Γ. | Agda-checked | `CaTTExp.ConstSub` |
| **Soundness in strict ω-categories** (plain CaTT). | Agda-checked | `CaTTExp.Strict.OmegaSound` (A3a) |
| **With binders: substitution and decidability.** Both hold for every side condition and every binder interface satisfying the binder laws. INIT's interface satisfies them; BREP's interfaces do not yet have them proved (ledger S52(b1)). | Agda-checked | `CaTTExp.Binder.Subst`; `CaTTExp.Binder.CheckWith`, `CaTTExp.Binder.Completeness` (S26a) |
| **Opaque definitions are conservative.** Unfolding an opaque definition into its body maps every derivation to a derivation without it: Γ ⊢ t : A with o gives \|Γ\| ⊢ \|t\| : \|A\| without o, so an o-free judgment holds with o only if it holds without, and o is interpreted as its body. Proved for CaTT with operation symbols and marked contexts, any pasting predicate and side condition, given a mark judgment stable under unfolding; that stability is proved for (MARK) with (opq-mark), also with a clause that recurses into coherence arguments (`ExampleRec`), and argued rule by rule for the kernel's mark judgment (`notes/opaque-definitions.md` §4.3; Agda open, ledger S76(a)). | Agda-checked (with the stated hypothesis) | `CaTTExp.Opaque.Conservative` (`tm'`, `conservative`), `CaTTExp.Opaque.Example`, `ExampleRec` (S76) |
| **Binders are conservative.** The embedding of binder-free syntax preserves and reflects all five judgments, so adding binders derives nothing new about the binder-free fragment (for plain CaTT given closed constant types, ledger S70, trivial for the empty signature; in general when the side conditions agree on embedded syntax). | Agda-checked | `CaTTExp.Binder.Embed`, `CaTTExp.Binder.InitEmbed` (S26a) |

**Why suspension and constant substitutions are constant-free.** Suspension Σ raises every dimension by one, adding two new objects below. A coherence suspends to a coherence over the suspended context. A constant cannot: its type ty(c) is fixed by the signature, so Σ c would need a second constant of type Σ ty(c), which the signature need not have. Likewise `!_Γ`, which sends every object variable of Γ to one object c, is only well typed when no type in Γ mentions a constant of another object. So both statements are proved for syntax without constants. An operation symbol suspends when the signature also gives its suspension, an operation symbol Σh with arity ΣΓ_h and type ΣA_h. DES has one (Σ of a destructor at dimension n is the same destructor at n + 1, `CaTTExp.Binder.DesSusp`). The limit operation symbols lim_Γ, λ and the Gray tensor ⊗ do not in general: Σ lim_Γ would be a limit inside the hom 𝒦(N, S), and homs need not have limits (in Set the homs are discrete). Suspension therefore acts on terms built from coherences, variables and operation symbols with a provided suspension (ledger S27; `notes/operation-heads.md` §4).

## 1.6 Signatures

A signature 𝕊 is a set of operation symbols with decidable equality, an arity context Γ_h and a type A_h over it for each, and a decidable validity predicate `Valid(h)`. Constants are the operation symbols with empty arity. Pure CaTT is the empty signature.

Later chapters extend the kernel by adding operation symbols, families of them indexed by syntax, inductive judgments in the style of `⊢ps`, and five binding formers: BREP (§9.3), FULL (§6.8, full sub-objects on a mark property of points), SUB (§6.9, wide sub-objects on mark properties of cells), (G-abs) (§6.10, sections over a groupoid) and (CYL-ind) (§3.9, cylinder induction). They add no new definitional equalities. The operation symbols they add:

| Chapter | Symbol | Arity context Γ_h | Type A_h |
|---|---|---|---|
| 3 | `t⁻ˡ`, `t⁻ʳ`, `λ_t`, `ρ_t` (DES: the projections of the Inv scheme, §3.3), for t with `t inv` | (u, v, t : u → v) with t marked `inv` | v → u, v → u, t⁻ˡ ; t → id_v, t ; t⁻ʳ → id_u |
| 9 | `trinit_Δ`, `trhom_C` (the witnesses of the lemmas (T-init) and (T-hom-pt), §9.1: each names a term that the elaborator is to build, and the checkers read the clause until then; for the surface's faithfulness they count as opaque definitions and are unfolded to the term they name, so they are not rigid heads (`notes/conservativity-reduction.md` §9, condition C3); the term of `trhom` depends on the witness of the premise, i.e. the filler and the datum of Hom_C(x, y), so the symbol is to display that witness, as `abs` displays its type; `trunc n` is notation and adds no operation symbol) | Δ under T-init's side condition, resp. a context Γ with an object term C whose hom at two generic points is `trunc (n − 1)`, n ≥ 1 | the filler u₀ → v₀ over P_{n+2}(μΔ), resp. P_{n+2}(C) |
| 9 | `glue^μ_Γ`, `gp^μ_Γ` and its cocartesian structure, and the DESC_{k} fillers, one family per finite context Γ and marking μ (§9.2) | γ (the diagram) followed by Desc^μ(Γ; γ), a finite context since Fib(γ(x)) = (E_x, p_x cocart) (for the fillers: two parallel `cc` cells of Fib(S) and θ). Output: the mark gp cocart with an evidence head, whose projections are one head per level | ⋆; glue → colim^μ_Γ[γ]; the LIFT cells |
| 9 | `tr_c`, its lax lift λ_c and the fillers of (tr-lift) (§9.2) | objects X and B, (E, p, …) : Fib(X), and c : c₀ ⇒ c₁ between maps B → X. For the LIFT₀ filler also W, s : W → c₀*E and T : W → c₁*E over B, and the 2-cell α : pr₀ ∘ s ⇒ pr₁ ∘ T over c ▹ (π ∘ s), with its faces. For LIFT_{k+1}, two parallel k-cells u, u′ of the source and θ : R u → R u′, with their faces | c₀*E → c₁*E over B; the lax lift; the LIFT cells |
| 9 | the Fib(C)-data of (LOC-fib) on the localisation Loc_w(G) → C (§9.2) | (G, q) : Fib(C), the marking w and its cells ν, τ | that data's types |

**Limits, initial models and free objects are BREP terms, not operation symbols.** Chapter 6's `lim_Γ`, the universal cone `λ_{Γ,g}` and the fillers `uni^w_{Γ,n}`, `uni^y_{Γ,n}` (over the generic horn H_n(Γ): Γ, an apex c : ⋆, and the horn variables of Horn_n(Γ, id; c)) are BREP with an empty bound part: ∀, its legs, and Λ, β, η in horn form (chapter 6, §6.1; `Binder/BrepLim`). Chapter 9's μΔ and its formers are BREP at Φ = X (§1.1, derived notation). Chapter 7's ⟦Γ⟧, η_{Γ,x} and ⟨–⟩_Γ with its LIFT fillers are the instance ⟦Γ⟧ := μ(Δ_Γ): η_{Γ,x} is the generic model at x, and ⟨σ⟩ with its LIFT_n cells is rec with level n (chapter 7, §7.2; ledger S23, S49(c)). All of these are notation for BREP terms, not kernel formers. The Agda binder kernel also has them as operation symbols (`Binder/LimHeads`, `UniHeads`, `Init`, `FreeObj`), which translate into BREP terms (`Binder/BrepLim`, `BrepInit`). The colimits of chapter 6 are the instance colim_Γ[γ] := μ(Cocone(Γ; X)[γ]): the cocone components are the generic model, and couni at level n is INIT's level n (chapter 6, §6.3).

DESC (chapter 9, §9.2) is in this form: its premises are the computed context Desc^μ(Γ; γ), built from Γ by the cylinder construction of chapter 5, and its conclusions are the operation symbols above (ledger S41(b)). Lax functors (§9.8) need no operation symbol and no new context entry: they are substitutions into a computed context, and dcoh_S is a derived term (ledger S43). Chapter 8 has no operation symbols here: its formers, universal multimaps and cut goals are BREP terms read in the multimap judgment, and the shape-pair multimap with its row is derived from the `inv` clause (a′) (§8.0; ledger S40(e), S49(f)). Chapter 8's multimap judgment `t : (X₁, …, Xₙ ▸ Z)` is a judgment form beyond the five of §1.2, the kernel's judgment of maps out of a list (unary maps are arity 1); BREP is read in it (§9.3, (E1)–(E2); ledger S40). Why some primitive of this kind is needed (Theorem N): chapter 8, §8.0.

A use such as Θ ⊢ uni^w_{Γ,n}[σ] with σ : Horn_n(Γ, γ; c) in chapter 6 is h[σ′] with σ′ = (γ, c, σ) : H_n(Γ), the diagram and the horn data packed into one substitution.

The last kind of extension is a **binding former** in the sense of chapter 0, §0.2: a rule that binds variables in a premise and forms an object, a cell or evidence from it, with its universal property witnessed by cells. The kernel has five: BREP (chapter 9, §9.3), whose object ∀Δ.Φ binds the sorts and variables of a positive context Δ, FULL (chapter 6, §6.8), which binds one point variable, SUB (chapter 6, §6.9), which binds generic cells (binder syntax `CaTTExp.Binder.Sub`; its laws are open, ledger S64(c⁗)(ii″)), (G-abs) (chapter 6, §6.10), which binds a point variable of a `grpd_1` object in a term premise, and (CYL-ind) (chapter 3, §3.9), which binds the telescope E_δ in the type A. Their syntax is given in §1.1 (binders), and the kernel with binders is formalized in `CaTTExp.Binder.*` (§1.5; ledger S26a, S52(b)).

The signature is closed to users' assumptions. Every operation symbol is either a kernel former, which comes with its rules and an interpretation in the reference model 𝒦, or an opaque definition (below), which comes with a checked body. So a user cannot assert that something exists. A development's assumptions are context variables: a derivation in Γ is a hypothetical statement, valid for every instance of Γ, and asserts nothing (ledger S28).

**Opaque definitions (opacity; ledger S76, `notes/opaque-definitions.md`).** An opaque definition is a constant whose type and marks are checked once and whose body no rule can see, as with Agda's `opaque` and Rocq's `Opaque`. It may take parameters. Formally, an opaque definition o is an operation symbol with:
- an arity context Δ_o, a type B_o and a finite set of marks M_o, which may mention earlier opaque definitions but not o;
- a body b_o, admitted once by the ordinary judgments |Δ_o| ⊢ b_o : |B_o| and |Δ_o| ⊢ b_o m for m ∈ M_o, where |−| unfolds the earlier opaque definitions.

Its rules are (op), Γ ⊢ σ : Δ_o ⟹ Γ ⊢ o[σ] : B_o[σ], and (opq-mark), Γ ⊢ σ : Δ_o ⟹ Γ ⊢ o[σ] m for m ∈ M_o. M_o contains scheme marks and object marks only. It contains no gap marks, and no object mark (`grpd_k`, `linv_p`, `trunc n`) that is given only by its judgment, without its datum. These do not move along changes of the arguments, because an object mark moves through its datum, and the surface converts inside opaque arguments (`notes/conservativity-reduction.md` §9, condition C2). No rule reads the body, and o[σ] is not identical to b_o[σ], so a derivation that uses o depends on its interface only. This adds no definitional equality; it withholds one. Like every operation symbol, o is excluded from a coherence's context and type (§1.4).

A closed term that uses o need not compute: no `inv` cell joins o[σ] to b_o[σ], so canonicity (C5⁺) is stated for the unfolded term (`notes/kernel-soundness.md` §40.1). An opaque definition asserts nothing. Unfolding every o[σ] to b_o[σ] maps each derivation to one without o (§1.5), and a model interprets o as its body. The surface writes opaque definitions in a named block of typed definitions, which are transparent inside the block and opaque after its end.

**Status.** Agda-checked, `CaTTExp.Signature`. **Source:** `notes/agda-sketch-findings.md` "The sketch".

## 1.7 Open surface questions

**Q1.1. Names or positions.** The kernel uses de Bruijn levels in Agda; the spec writes names.
- *Option A: names with shadowing forbidden.* Simplest to read and to report errors in. Every context must be written with distinct names.
- *Option B: names elaborated to levels, shadowing allowed.* More convenient in long developments; error messages must reconstruct names.
- **Decision: Option A.** Names are distinct within every context, and a binder's variables are distinct from those of the context around it. In a flat context shadowing only makes variables unreachable (a hidden `x` still occurs in later types and must be printed as `x✝`), contexts are local to one coherence, diagram or binder so names do not accumulate, and the only saving B offers is picking a fresh name for a bound variable. The named layer over the limit rules (`CaTTExp.Lim.Named`, `WfCtx`) already requires distinct names.

**Q1.2. How much of a coherence the user writes.** The kernel term `coh_{Δ, A}[σ]` carries the whole pasting context Δ, the type A and the full substitution σ.
- *Option A: write everything.* No inference; terms are long (the composite of two arrows names five variables of Δ and five terms of σ).
- *Option B: write only σ's top-dimensional terms*, inferring the lower ones from their types (as in the CaTT implementation of Finster–Mimram). Typical terms shrink by a factor of about two to five; the elaborator must solve unification problems in globular types, which are first-order and decidable.
- *Option C: named operations* (`comp`, `id`, `assoc`, `unitor`) defined once as coherences and applied with inference as in B. Most readable; requires a library of names, and what each name denotes depends on the marks of its context (chapter 2, chapter 3).
- *Worked example.* Composing f : x → y and g : y → z: in A, `coh_{(x:⋆, y:⋆, f:x→y, z:⋆, g:y→z), x →_⋆ z}[x, y, f, z, g]`; in B, `coh_{…}[f, g]`; in C, `f ; g`.
- **Decision: B, with names as user-defined abbreviations.** A substitution out of a pasting context is determined by its values on the locally maximal variables, so the entries A adds are always redundant (A stays legal). C is B plus the user-defined abbreviations already required by Q0.2, not a separate option. Whether a standard library of named coherences ships is a later packaging question; any such library must be stated for the kernel's side condition and marks (chapters 2–3), and automatic coherence insertion (§0.5) removes the need to name associators and unitors at use sites.

**Q1.3. How pasting contexts are presented.** The kernel takes a context and checks `⊢ps`.
- *Option A: contexts written out.* Uniform with ordinary contexts; the user must list variables in the canonical order.
- *Option B: Batanin trees or a bracket syntax*, from which the context is generated. Can never produce a non-pasting context, so (ps) never fails; needs a second notation.
- **Decision: Option A′, an ordinary context in any dependency-respecting order.** The elaborator puts Δ in the canonical order, which is unique because a pasting diagram has no nontrivial automorphisms, and reports why a context is not a pasting diagram when it is not. Context syntax is needed anyway for diagrams and hypotheses, so a tree notation would be a second notation for one use; A's fixed order is busywork the system can do.
