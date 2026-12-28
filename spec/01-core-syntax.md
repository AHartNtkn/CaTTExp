# Chapter 1. Syntax, judgments and the coherence rule

This chapter fixes the syntax and judgments that every later chapter uses. The core is CaTT with two parameters: a set of operation symbols, through which later chapters add rules, and the side condition of the coherence rule, which chapter 2 supplies. The grammar and the full list of term formers are on the sheet (`kernel-summary.md` §1). Here is what they mean.

## 1.1 Raw syntax

```
Contexts       Γ, Δ ::= ε | Γ, x : A
Types          A, B ::= ⋆ | t →_A u | t ≡_A u
Terms          t, u ::= x | coh_{Δ, A}[σ] | h[σ] | …
Substitutions  σ, τ ::= ⟨⟩ | ⟨σ, x ↦ t⟩
```
- **⋆** is the type of objects, and **t →_A u** is the type of cells from t to u, where t and u have type A. The subscript is left out when it is clear.
- **t ≡_A u** is the type of invertible cells from t to u. It is new compared with CaTT, and chapter 3 is about it.
- **coh_{Δ, A}[σ]** is a coherence: Δ is a pasting context, A a type over it, and σ gives the arguments.
- **h[σ]** is an operation symbol h applied to arguments. h has an arity context Γ_h and a type A_h over it, and h[σ] has type A_h[σ]. It is like a coherence whose context and type are fixed in advance. A constant is an operation symbol with empty arity.
- The dots stand for the formers of chapter 3 (invertible cells) and chapter 9, §9.3 (first and last structures). The sheet lists them.

The **dimension** of a term is one more than that of its type, with dim ⋆ = −1 and dim(t →_A u) = dim A + 1. So objects have dimension 0.

**Substitution** t[σ] replaces variables by terms, and h[σ][τ] = h[σ ∘ τ]. It is the only operation on terms.

**Bound variables.** The formers of chapter 9, §9.3 bind the entries of a signature Δ. The other variables in them are parameters. Substitution acts on the parameters only and is capture-free.

**Every argument carries its type.** In raw syntax, a former records each premise of its rule as a complete judgment, so a term argument is written with its type. CaTT already does this: in coh_{Δ, A}[σ], σ lists every face of every argument. A part is left out only if it can be computed from the rest without typing. For example, in the general coherence (chapter 3, §3.2) the set C of contracted cells is written, and the context that is left is computed from it.

*Why.* The type of a term can then be read off its expression, so types are unique and checking needs no inference. The displayed types also record at which type an argument is used, which matters if the surface has an equality ≈ (chapter 10, §10.2). In this text a displayed type is omitted when the context gives it. Since types are unique, nothing is lost by that.

## 1.2 Judgments

```
Γ ⊢           Γ is a context                    Δ ⊢ σ : Γ     σ is a substitution from Γ into Δ
Γ ⊢ A         A is a type in Γ                   Γ ⊢ps         Γ is a pasting context
Γ ⊢ t : A     t is a term of type A in Γ         Θ ⊢ct Θ₀      Θ contracts to Θ₀  (chapter 3, §3.2)
Γ ⊢ t : (X₁, …, Xₙ ▸ Z)                          t is a map out of a list of objects  (chapter 8)
```
The structural rules are those of CaTT, with one rule for operation symbols:
```
                    Γ ⊢    Γ ⊢ A                Γ ⊢                Γ ⊢ t : A    Γ ⊢ u : A
──────── (ε)       ─────────────── (ext)       ────── (⋆)          ─────────────────────── (→)
  ε ⊢               Γ, x : A ⊢                 Γ ⊢ ⋆                 Γ ⊢ t →_A u

Γ ⊢    (x : A) ∈ Γ              Δ ⊢ σ : Γ_h    Valid(h)
───────────────── (var)        ──────────────────────────── (op)
   Γ ⊢ x : A                     Δ ⊢ h[σ] : A_h[σ]

  Δ ⊢                   Δ ⊢ σ : Γ    Δ ⊢ t : A[σ]
────────── (⟨⟩)        ───────────────────────────── (ext-sub)
Δ ⊢ ⟨⟩ : ε              Δ ⊢ ⟨σ, x ↦ t⟩ : Γ, x : A
```
The type t ≡_A u is formed as t →_A u is. `Valid(h)` is a decidable test on the name h, since some operation symbols are indexed by syntax.

## 1.3 Pasting contexts

A pasting context is a context that lists the cells of a globular pasting diagram in a canonical order. The judgment is CaTT's. It uses an auxiliary judgment Γ ⊢ps x : A, "Γ is a partial pasting context, and x : A is the variable where the next cell attaches".
```
                      Γ ⊢ps x : A                                      Γ ⊢ps f : x →_A y            Γ ⊢ps x : ⋆
────────────── (pss)  ──────────────────────────────────── (pse)      ────────────────── (psd)     ──────────── (ps)
(x : ⋆) ⊢ps x : ⋆     Γ, y : A, f : x →_A y ⊢ps f : x →_A y              Γ ⊢ps y : A                  Γ ⊢ps
```
with y and f new in (pse).

**Boundaries.** ∂⁻_k Γ and ∂⁺_k Γ are obtained by dropping every variable of dimension > k and keeping, among the parallel variables of dimension k, the first or the last one. For Γ of dimension n, ∂^±Γ is ∂^±_{n−1}Γ.

**Decision.** Read Γ from left to right. At each new object, use (psd) until the dimensions match, and reject if they cannot.

**Examples.** (x, y : ⋆, f : x → y, z : ⋆, g : y → z), listed as x, y, f, z, g, is a pasting context, with source boundary (x) and target boundary (z). Two parallel 2-cells α, β : f → g are not one: after α, the only variable at which β could attach is g, and β starts at f.

**Meaning.** A pasting context presents a diagram that has exactly one total composite.

**Planar pasting contexts.** Chapter 8, §8.1 extends the notion to trees of maps with several inputs. A context of this section is a tree in which every map has one input. Γ ⊢ps covers both.

## 1.4 The coherence rule

The rule is (coh) of sheet §2. A pasting context Δ, a type t →_A u over it that passes the side condition SC, and a substitution σ : Δ over Γ give a term coh_{Δ, t → u}[σ] : (t → u)[σ].

**The side condition sees only Δ and the type,** never Γ or σ. That is why every substitution of a coherence is again a coherence, whatever SC is.

**CaTT's condition,** for comparison:
```
(coherence)   Var(t : A) = Var(u : A) = Var(Δ)
(operation)   Var(t : A) = Var(∂⁻Δ)   and   Var(u : A) = Var(∂⁺Δ),   with dim A + 2 = dim Δ
```
Var(t : A) is the set of variables of t and of the terms in A. The operation case gives composites: over x, y, f, z, g the type x → z passes, and coh[x, y, f, z, g] is f ; g. The coherence case gives cells such as associators, between two composites that use the whole diagram. The type y → x over (x, y, f) is refused, since y is not the source boundary. The kernel's condition does not look at variables. It asks that the free structure on Δ has exactly one cell of the type (chapter 2). It accepts what CaTT accepts in dimension 2 and lower, and also types whose cell does not use all of Δ. In dimension 3 and higher it treats interchange differently.

**Types must be operation-free.** Δ and t →_A u are built from variables and coherences only, at every depth. Operation symbols and binding formers may occur in σ.

*Why.* The variables that a term uses say nothing about an operation symbol in it. Over the context (X : ⋆), both projections π₁, π₂ : X × X → X use exactly the variable X. So without this condition the rule would give a cell π₁ → π₂ for every X, which is false when X is a set with two elements.

## 1.5 Metatheorems

These hold for the core of this chapter with any operation symbols and any side condition, unless stated. What is proved by machine, and for which part of the kernel, is in `notes/spec-status.md`.
- **Substitution.** If Δ ⊢ σ : Γ and Γ ⊢ t : A, then Δ ⊢ t[σ] : A[σ]. Weakening is a case.
- **Uniqueness of types.** If Γ ⊢ t : A and Γ ⊢ t : B, then A and B are the same expression.
- **Decidability.** Every judgment is decidable, if equality of operation symbols, `Valid` and the side condition are.
- **Suspension.** Raising all dimensions by one, with two new objects below, sends derivations to derivations, for terms built from variables and coherences. An operation symbol h can be suspended only if there is an operation symbol for its suspension. Limits have none in general: the suspension of a limit would be a limit inside a hom, and homs need not have limits.
- **Opaque definitions are conservative** (§1.6).

## 1.6 Operation symbols and opaque definitions

**Operation symbols of the kernel.** There are three: (img) and (fill) (chapter 6, §6.8), and (prod) (chapter 8, §8.0). Each says that a map which the other rules can write down is invertible. They are assumptions about 𝒦, and each chapter says what its assumption is for.

Limits, colimits, free objects and function objects are not operation symbols. They are terms of the one rule for signatures (chapter 9, §9.3). So is a family over a glued object (chapter 9, §9.2). Lax functors are substitutions into a computed context (chapter 9, §9.8).

**Users cannot add assumptions to this list.** What a development assumes is a variable of its context, so a theorem always shows its hypotheses.

**Opaque definitions.** A user can name a term and hide its body. An opaque definition o has an arity Δ_o, a type B_o, which may mention earlier opaque definitions, and a body b_o : B_o over Δ_o that is checked once. After that o is an operation symbol, and no rule reads the body. The body may not be a single variable. Contraction (chapter 3, §3.2) asks whether an end of a cell is a variable, so putting such a body in place of o could change its result.
- *Why.* A proof that uses o depends only on its type. A new body of the same type leaves every use of o valid.
- *Several entries.* An opaque definition may be a list o₁ : B₁, o₂ : B₂[o₁], and so on. A cell is exported in this way with the data that it is invertible, and an object with the data that it is a groupoid.
- *It asserts nothing.* Replacing each o[σ] by b_o[σ] gives a derivation without o. But o[σ] and b_o[σ] are not equal terms, and no cell joins them.
