# Translating open derivations into closed binder syntax, with β and η on cells and invertibility laws

*A self-contained problem.*

## 1. Setting

**CaTT.** This is Finster–Mimram's type theory for weak ω-categories (E. Finster, S. Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017).

- Types are ⋆ and arrows t →_A u.
- A term is a variable or coh_{Δ,A}[σ]. Here Δ is a pasting context and A is a type over Δ that satisfies a decidable side condition on (Δ, A) alone.
- The data (Δ, A) are closed, and substitution acts on σ alone.
- Conversion is syntactic.

Naturality (cylinders of coherences along cells) is the meta-operation of Benjamin, Markakis, Offord, Sarti and Vicary (arXiv:2501.11620).

**A representable ∀.** A *telescope* Δ is a list of sorts X₁, …, X_m : ⋆ followed by arrows. The source of each arrow is an earlier sort or an ambient object, and its target is a sort. ∀Δ.X_j represents models of Δ, projected to sort j.

For a weight W, a body over Γ ⧺ Δ, and a model σ of Δ in Γ, the formers are:

- **∀Δ.X_j : ⋆.**
- **Λ.** A body is a cell of dimension k ≥ 1 over Γ ⧺ Δ whose 1-dimensional part is W → X_j. For a body α of dimension k ≥ 2 between bodies a, b, Λα : Λa ⇒ Λb is a k-cell. At k = 1 this is Λ(c) : W → ∀Δ.X_j for c : W → X_j.
- **π_σ : ∀Δ.X_j → X_j[σ].**
- **β_σ and β⁻_σ on maps:** Λ(c) ; π_σ ⇒ c[σ] and back.
- **β_σ and β⁻_σ on a body α that is a (k+1)-cell, k ≥ 1:** the (k+2)-cell cylinder of α[σ] along the β's of α's faces. For example, for a 2-cell α : a ⇒ b this is (Λα ▹ π_σ) ∗ β_b ⇛ β_a ∗ α[σ] and back.
- **η_f and η⁻_f** on a map f : W → ∀Δ.X_j: η_f : Λ(f ; π_gen) ⇒ f and back. Here π_gen is the projection at the generic model of Δ (the bound variables).
- **η on a 2-cell γ : f₀ ⇒ f₁ between such maps:** the 3-cell cylinder Λ(γ ▹ π_gen) ∗ η_{f₁} ⇛ η_{f₀} ∗ γ and back.
- **Laws, for each pair (β, β⁻) and (η, η⁻) at every dimension:** t ∗ t⁻ ⇛ id and t⁻ ∗ t ⇛ id.
- **Inverses of invertible cells:** every law, and every composite of invertible cells, has an inverse with its own laws (the (DES) rule: invertibility is a mark on terms, closed under the formers above and under coherences).

In the *open* presentation, Δ, W and the body live in the ambient scope, and substitution enters them.

**Closed binders.** The binder is made to look like coh:

- **Parameters.** Each occurrence carries an explicit parameter context P, is written over P, and is applied to arguments ρ : Γ → P.
- **Closed index.** Its index (P, Δ, W, body) mentions only P and the bound part. Nested occurrences are closed in turn.
- **Declared targets.** A former may declare how each binder occurrence in its output type is written. It names a closed head (a closed index with parameter arguments over P) for each occurrence, in a fixed traversal order. The declaration is accepted if the declared output agrees with the canonical output after erasure, checked over P. This covers occurrences of every former in the output, including the β and β⁻ occurrences in a law's type.
- **Heads.** Every closed former is a head. Its side condition reads only its closed index, its output type is the closed template instantiated at its arguments, and substitution acts on arguments only.

**Erasure and closure.** Erasure U substitutes ρ into the index. It commutes with substitution. A closure of an open term t is a closed term t′ with U t′ = t. The canonical closure closes each occurrence over the shortest prefix of its scope containing the free variables of its index.

**The problem.** Conversion in the closed system is syntactic. So an open derivation can use one open term in two places where the closed system forces two different closures of it. For example, a β instantiates its generic body at a model, and the result R can differ from the canonical closure N of the instantiated body. Then the open derivation has no closed counterpart.

## 2. What is known

**(K1) The map-level signature.** Restrict the signature to β, β⁻, η, η⁻ on maps only, Λ on all bodies, and laws directed only (no inverses of laws). Then a translation exists in all dimensions. It inserts comparison cells only at the instantiated output of a map-level β. There R and N are parallel 1-cells with literally equal endpoints and equal erasure, so it inserts J(R, N) : R ⇒ N.

- **J when the target B is a variable.** Take H := ∀(Y, y : B → Y).Y and two β's at the model (B, 1_B), for the bodies R ; y and N ; y. Both declare the same head Λ_H(R ; y) on the composite face. Then J := ρ⁻¹ ∗ β⁻ ∗ β ∗ ρ, with ρ the right unitor.
- **J when B is a ∀.** Take η⁻ at R and then η at N, both declaring the same Λ_B(R ; π_gen).
- **Where insertion happens.** The decision whether R = N is a syntactic scan of the body for indices that mention the generic model. It is stable under weakening.

**(K2) Congruence-form comparison fails without inverses of laws.** In the signature of (K1), let B_r count the forward β heads with parameter length r. Every 3-cell between 2-cells over a context of object variables is monotone (non-increasing) in B_r. Two closures of one β with literally equal faces and different parameter lengths therefore have no 3-cell between them.

**(K3) With inverses of laws, the obstruction disappears.** Let h₁ and h₂ be two closures of one head that has an invertible partner, with literally the same type. Then h₁ ⇛ h₂ is derivable in five steps:

- a unitor;
- the inverse of the law h₂⁻ ∗ h₂ ⇛ id, whiskered by h₁;
- an associator;
- the law h₁ ∗ h₂⁻ ⇛ id, with its occurrences declared as h₁ and h₂, whiskered by h₂;
- a unitor.

This is argued in general and verified by a certified type checker on one instance.

## 3. Questions

**Q1 (main: translation for the full signature, all dimensions).** For the signature of §1, prove the following, or show that it fails:

- every open derivation Γ ⊢ t : A translates to a closed derivation Γ̂ ⊢ t̂ : Â;
- U t̂ is t with comparison cells inserted, and U Â is A up to the same insertions;
- the insertion points are determined by the derivation;
- the inserted cells are comparisons, for example parallel ones J_k(R, N) : R ⇒ N between k-cells with literally equal boundaries and equal erasure, at the instantiated outputs of β on bodies of every dimension, and at any other former whose output instantiates a generic term.

Treat in particular:

- (a) **J_k for every k.** Build a parallel comparison between two closures of one k-cell with literally equal boundaries. Here η exists only on maps and 2-cells, while β and Λ exist in every dimension. If J_k is not derivable for some k, give the obstruction.
- (b) **The law formers.** A law's output mentions raw β (or η) heads, while elsewhere the translation may have replaced them by b ∗ J. Give the required repair cells, in the closed system. Note that cancelling J(R, N) ∗ J(N, R) in closed syntax needs the two comparisons to share their declared heads.
- (c) **Telescopes with binders in entry sources,** closed differently in different places.
- (d) **The cone rule** (cells h_T ∘ π_σ ⇒ π_τ along a model morphism h : σ → τ, and back), if it needs insertions of its own.

**Q2 (main: invisibility, all dimensions).** Show that the inserted comparisons are invertible in the closed system, coherently in all dimensions. Show also that the translations of a derivation obtained from different admissible choices are related by higher cells. Or show that this fails.

**Q3 (fallback).** If Q1 fails in general, determine the largest fragment, by dimension of β bodies and of η, for which it holds. Give the first obstruction.
