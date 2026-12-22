# Closed binders whose outputs are computed from stored closed data: presupposition and translation

*A self-contained problem.*

## 1. Setting

**CaTT.** This is Finster–Mimram's type theory for weak ω-categories (E. Finster, S. Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017).

- Types are ⋆ and arrows t →_A u.
- A term is a variable or coh_{Δ,A}[σ]. Here Δ is a pasting context and A is a type over Δ that satisfies a decidable side condition on (Δ, A) alone.
- The data (Δ, A) are closed, substitution acts on σ alone, and conversion is syntactic.

**A representable ∀ (open presentation).** A *telescope* Δ lists sorts X₁, …, X_m : ⋆ followed by arrows. The source of each arrow is an earlier sort or an ambient object, and its target is a sort. For a weight W, a body over Γ ⧺ Δ, and a model σ of Δ in Γ, the formers are:

- ∀Δ.X_j : ⋆;
- Λ on bodies of every dimension k ≥ 1 (Λc : W → ∀Δ.X_j for c : W → X_j, and Λα : Λa ⇒ Λb for a body α : a ⇒ b);
- π_σ : ∀Δ.X_j → X_j[σ];
- β_σ and β⁻_σ on bodies of every dimension. On maps this is Λ(c) ; π_σ ⇒ c[σ]. On a (k+1)-cell body α it is the cylinder of α[σ] along the β's of α's faces; for α : a ⇒ b this is (Λα ▹ π_σ) ∗ β_b ⇛ β_a ∗ α[σ];
- η and η⁻ on maps f : W → ∀Δ.X_j (η_f : Λ(f ; π_gen) ⇒ f), and on 2-cells between such maps (the 3-cell cylinder Λ(γ ▹ π_gen) ∗ η_{f₁} ⇛ η_{f₀} ∗ γ);
- laws t ∗ t⁻ ⇛ id and t⁻ ∗ t ⇛ id for each pair, inverses of invertible cells, and a cone rule h ∘ π_σ ⇒ π_τ along model morphisms.

In the open presentation, Δ, W and the body live in the ambient scope, and substitution enters them. Each former's output type is given by a template over its index and arguments. The template contains copies of the body and its faces, instantiated at the arguments, and *generated* occurrences built from them (β at the faces, Λ of the body, the projection, ∀Δ).

**Closed binders.** The binder is made to look like coh:

- **Parameters.** Each occurrence carries a parameter context P, is written over P, and is applied to arguments ρ : Γ → P followed by its own arguments.
- **Closed index.** Its index (P, Δ, W, body) is closed data, mentioning only P and its own entries. Nested occurrences are closed in turn.
- **Typing of the index.** The index is type-checked as closed syntax: each entry is checked in the scope of P and the earlier entries.
- **Side condition.** The former's side condition is the open one, applied to the erasure of the index.
- **Heads.** Substitution acts on arguments only. The argument telescope and the output type are functions of the closed index, with the arguments as bound slots.

Erasure U substitutes ρ into the index; it commutes with substitution. A closure of an open term t is a closed term t′ with U t′ = t.

**Two output rules.** Both compute the closed argument telescope and output type from the open template applied to U(index). They differ in how the template's binder occurrences are written closed.

- **(Reclose).** Every occurrence is closed again over the shortest prefix of its scope that contains the free variables of its index. A former may also declare, in a fixed traversal order, closed heads over P for some occurrences. This rule is known to fail (K1).
- **(Stored).** Let D be the set of closed occurrences and coherence terms that appear at depth 0 in the stored index entries after P. Each element s of D is recorded with its open form, which is its erasure with P as free variables and the index's own entries as bound variables. When the template contains, at depth 0 of the output or of a generated telescope, an occurrence equal to the open form of some s ∈ D, it is written as s, with the index's entries renamed to the current scope. Everything else is closed as in (Reclose). A generated occurrence is closed over at least the parameters its reused subterms need. Declared heads take priority, and reuse is allowed only where it consumes no declaration.

  For example, β on a body d : a ⇒ b stores d and its type entry a ⇒ b. Its output then contains d[σ] and copies of a[σ] and b[σ] that are literally the stored d, a and b instantiated. The generated β_a, β_b and Λd have indices built from the stored a, b and d.

## 2. What is known

**(K1) (Reclose) fails at β on a 2-cell body.** Work over (A). Put Δ = (X, x : A → X), D_X = (Y, y : X → Y), U_Y = (Z, z : Y → Z) and c = x ; (Λ_{U_Y}(y ; z) ; π^{U_Y}_{(Y,1_Y)}). Over Δ at (X, 1_X), put d = β^{D_X}_c : a ⇒ b with b = c[X, 1_X], and form T = β^Δ on the body d at (A, 1_A).

- T is typed openly.
- Under (Reclose), the closed checker rejects even Λ_Δ(d), because the stored body's closed type does not end at the closure of b.
- If the stored body's declared type is taken to be its actual closed type, T is accepted. Its returned type is ill-formed, though: its two 2-faces end at two different closures of b[σ], each forced by a head's own output rule.
- No declaration over P can name the projection involved, because its index mentions a formal argument slot.

This is verified on a certified checker. The general form (all prefixes, all insertions) is a scope argument.

**(K2) (Stored) repairs K1.** With the stored body at its actual closed type, under (Stored):

- Λ_Δ(d), T and id_T are accepted, so T's type is well-formed;
- η and η⁻ on the 2-cell Λ_Δ(d) are accepted, together with their identities, whereas (Reclose) rejects them;
- on ten earlier closed terms (laws with mixed declarations, parallel comparisons with declared heads, and their negatives), (Stored) gives the same verdicts and types as (Reclose).

All of this is checked on one certified checker.

**(K3) Both the arguments and the output must use the stored data.** Take a model telescope stored with a non-minimal closure S₁ of an entry source, and a body that pastes through S₁.

- If only the output reuses stored terms, a β at a model typed against the minimal closure S₀ is accepted at an ill-formed type: the output pastes the stored body through S₁ against an argument typed at S₀.
- Lifting the argument telescope with the same dictionary fixes this. A model at S₀ is then rejected, and a model at S₁ is accepted with a well-formed type.
- A generated occurrence closed only over the minimal prefix cannot hold a reused subterm that needs more parameters. Closing it over the parameters its reused subterms need fixes the second failure seen in this example.

**(K4) Comparisons.** For parallel k-cells R, N with literally equal boundaries and equal erasure, a marked comparison J_k(R, N) is derivable in every dimension k ≥ 1, using β_k and η on maps (cancellation of common whiskers). Different admissible repairs of one meeting need not be related by higher cells: an integer grading separates a repair through η from one through β alone.

**(K5) Ambiguity.** If D contains two closures of one open term, (Stored) takes the first in traversal order. In K2 this is harmless only because whole coherence terms are reused before their parts.

## 3. Questions

**Q1 (main: presupposition, all dimensions).** For the signature of §1 under (Stored), prove that typing implies well-formedness: if Γ ⊢ t : A in the closed system, then Γ ⊢ A. Assume presupposition for the open system, and that every stored index is type-checked as in §1. If this fails, give a counterexample, and the weakest decidable side condition on the closed index (local to the index, as coh's side condition is) under which it holds. Treat in particular:

- (a) generated occurrences whose telescopes mix reused and re-closed parts;
- (b) the ambiguity of K5: a canonical choice of stored term, or a proof that the choice does not matter;
- (c) nested telescopes of stored occurrences that mention the index's own entries.

**Q2 (main: translation under (Stored), all dimensions).** Prove the following, or show that it fails:

- every open derivation Γ ⊢ t : A translates to a closed derivation under (Stored);
- each body is stored at its actual closed type, and comparisons are inserted only where two typed closed terms with equal erasure meet, for example J_k of K4 at the instantiated outputs;
- the erasure of the translation is t with those comparisons inserted.

Include the law formers (whose outputs mention the raw β and η heads), inverses, and the cone rule.

**Q3 (fallback).** If Q1 or Q2 fails in general, find the largest fragment, by dimension of β bodies and η, for which both hold under (Stored), and give the first obstruction.
