# Closing binders in a CaTT-style theory: comparison cells between two closures of one term

*A self-contained problem.*

## 1. Setting

**CaTT.** Finster–Mimram's type theory for weak ω-categories (E. Finster, S. Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017). There are contexts Γ (finite computads), types ⋆ and arrows t →_A u, and terms. A term is a variable or coh_{Δ,A}[σ]. Here Δ is a pasting context, A is a type over Δ satisfying a decidable side condition on (Δ, A) alone, and σ : Γ → Δ is a substitution. The data (Δ, A) are *closed*: they mention nothing outside Δ. Substitution acts on σ alone. There is no conversion: two terms are equal only if they are syntactically equal, and terms that "should" be equal are related by cells.

**Naturality.** Benjamin, Markakis, Offord, Sarti and Vicary (*Naturality for higher-dimensional path types*, arXiv:2501.11620) define a meta-operation on CaTT. Given a term t over Γ and a choice of variables of Γ to be replaced by cylinders, it produces the cylinder of t: a term over the cylinder context whose boundaries are the two restrictions of t. It is a globular analogue of Reynolds parametricity.

**A binder: representable ∀.** Extend CaTT with a former for limits of the form ∀Δ.X_j. Here Δ is a *telescope* (X₁ : ⋆, …, X_m : ⋆, followed by arrows whose sources are earlier X's or terms of the ambient context, and whose targets are X's), and X_j is one of its sorts. Read ∀Δ.X_j as the object representing models of Δ, projected to sort j. Its formers, for a weight W and a body c : W → X_j over Γ ⧺ Δ, are:
- ∀Δ.X_j : ⋆;
- Λ_Δ(c) : W → ∀Δ.X_j;
- π_σ : ∀Δ.X_j → X_j[σ], for a model σ of Δ in Γ (a substitution);
- β_σ : Λ(c) ; π_σ ⇒ c[σ], and β⁻ in the other direction;
- η_f : f ⇒ Λ(f ; π_{generic}), and η⁻ in the other direction;
- Λ on cells, so that Λ applies to bodies of every dimension.

Each pair is meant to be invertible. In the *open* presentation, Δ, W and c live in the ambient scope, and substitution enters them.

**Closed binders.** Make the binder look like coh. Each occurrence carries an explicit parameter context P, is written over P, and is applied to arguments ρ : Γ → P:

  ∀_{P;Δ;j}[ρ],  Λ_{P;Δ;W;c}[ρ],  π_{P;Δ}[ρ, σ],  …

Here P, Δ, W and c are closed: they mention only P and the bound part. Nested occurrences inside Δ or c are closed in turn, over prefixes of their own scope. A former may also *declare* how the binder occurrences in its output type are written, by naming closed occurrences (with arguments) in its index. A declaration is accepted if it agrees with the canonical output after erasure (below). This plays the role of coh carrying its type A. Every closed former is then a "head": its side condition reads only its closed index, its output type is the closed template instantiated at its arguments, and the substitution lemma holds by the same one-line argument as for coh.

**Erasure.** uncl sends closed syntax to open syntax by substituting ρ into the index. It commutes with substitution, uncl(t[σ]) = uncl(t)[uncl σ], for locally closed σ.

**Closure.** For an open term t in Γ, a closure of t is a closed term t′ with uncl(t′) = t. The canonical closure closes each occurrence over the shortest prefix of its scope that contains its free variables. There are other closures. For example, take a closure over P and substitute into its arguments ("close, then substitute"), or close the substituted term ("substitute, then close"). These give different closed terms with the same erasure. For instance, over (A, B : ⋆) let S := ∀(X, g : A → X, k : B → X).X and substitute B := A. Then S_{(A,B)}[A, A] and ∀(X, g k : A → X).X closed over (A) are two closures of one open term.

**The failure.** Conversion in the closed system is syntactic. So an open derivation can use one open term in two places where the closed system forces two different closures of it. For example, it can be the target of one cell (forced as close-then-substitute in one former's scope) and the source of the next (forced in another former's scope). Then the open vertical composite is typed and no closed term erases to it. Concretely, over (A : ⋆), let S := ∀(X, x : A → X).X and U_X := ∀(Y, y : X → Y).Y. Let c := Λ_{U_X}(x ; y) ; π^{U_X}_{(X, id)} : A → X. The open composite β_{(S, Λ_S c)} ∗ β⁻″, where β⁻″ is β⁻ for the same body over ∀(W, X, x : A → X).X at (S, S, Λ_S c), has no closed counterpart. Its middle 1-cell c[S, Λ_S c] is forced with U_S closed over (A, X), parameters (A, S), on one side, and over (A, W, X), parameters (A, S, S), on the other.

**What is known (the repair by comparison cells).** Let T₁, T₂ be two closures of ∀Δ.X_j (any telescope Δ whose entry types contain no binder). Then:
- φ := Λ_{T₂}(π^{T₁}) : T₁ → T₂ and ψ := Λ_{T₁}(π^{T₂}) : T₂ → T₁ are typable (each Λ declares the other closure as its target);
- φ ; ψ ⇒ id and id ⇒ φ ; ψ, and the same for ψ ; φ, are typable as η⁻ ∗ Λ(α) ∗ η, with α built from associators, β_ψ, β_φ and unitors;
- for two closures g₁ : W → T₁ and g₂ : W → T₂ of one Λ, the cell θ : g₁ ; φ ⇒ g₂ is typable as η⁻_{g₁;φ} ∗ Λ_{T₂}(α), with α = assoc ∗ (g₁ ◃ β_φ) ∗ β_{g₁};
- in the example above, κ := (g₁ ◃ β⁻_φ) ∗ assoc⁻ ∗ (θ ▹ π²) relates the two forced closures of c[S, Λ_S c]. It is built over the generic model and then substituted, and β ∗ κ ∗ β⁻″ is typable.

All of this has been verified by a certified type checker on instances. None of it is proved in general.

## 2. Questions

Fix the closed system above: CaTT, the representable ∀ at the one-object diagram with its formers Λ, π, β, β⁻, η, η⁻ and Λ on cells, closed occurrences with declared targets, and syntactic conversion.

**Q1 (main: comparison in congruence form, all terms, all dimensions).** Define, for every pair of closed terms t₁, t₂ in a context Γ with uncl t₁ = uncl t₂, a comparison between them that lies over the comparisons of their types:
- for objects (t_i : ⋆), an equivalence;
- for an n-cell t_i of type a_i → b_i, a cell of the "square" shape t₁ ; e_b ⇒ e_a ; t₂ (in the appropriate globular sense in higher dimensions) over the comparisons e_a, e_b of the boundaries.

Prove that this comparison is derivable in the closed system for all t₁, t₂ and all dimensions, or show that it is not. The expected proof is an induction on the common erasure with one clause per head:
- variables: identity;
- coh: the naturality meta-operation of arXiv:2501.11620, applied along the comparisons of its arguments (coh's own data are binder-free);
- ∀: the equivalence (φ, ψ) above;
- Λ: θ above, with the comparison of the bodies inserted into α;
- π, β, η, Λ on cells: squares (for β and η, squares of squares) built from β_φ and η.

State precisely what is needed of the naturality construction when the arguments' comparisons are themselves equivalences or cells built from binders rather than variables. Treat in particular telescopes Δ whose entry types contain binders closed differently in T₁ and T₂. There the generic model of one closure is not a model of the other, so the model must be transported first.

**Q2 (main: the translation up to comparison cells).** Prove that every open derivation Γ ⊢ t : A translates to a closed derivation Γ ⊢ t′ : A′ such that uncl t′ is t with comparison cells (of Q1, erased) inserted at the places where two closures of one open term meet, and uncl A′ is A up to the same insertions. Or show that no such translation exists. The insertion points should be determined by the derivation, not by the term.

**Q3 (main: invertibility).** Assume the inverse laws for each former pair (β⁻ ∗ β ⇛ id, β ∗ β⁻ ⇛ id, and likewise for η, as cells). Show that the comparisons of Q1 are invertible: the comparison from t₁ to t₂ composed with the one from t₂ to t₁ is related to the identity by a derivable higher cell, coherently in all dimensions. Equivalently, show that inserting comparison cells is invisible up to higher cells. Show this in particular for κ above.

**Q4 (fallback, only if Q1–Q3 are out of reach in general).** Restrict to binder-free telescope entry types and to terms of dimension ≤ 2. Give the clauses of Q1 explicitly for coh (using naturality in dimension 1), ∀, Λ, π and β, and prove Q2 for derivations of dimension ≤ 2.
