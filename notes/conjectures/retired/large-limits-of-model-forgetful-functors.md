# Limits of forgetful functors from categories of finite-signature models in Cat_(∞,ω)

## Setting

Let 𝒦 = Cat_(∞,ω), the (∞,1)-category of (∞,ω)-categories (Campion's inductive model, or its coinductive completion; the answer may use either, but please say which). 𝒦 is presentable and cartesian closed. It has the Gray tensor ⊗ with its two closures, and the lax cotensor [⟦Dᵏ⟧, A] by the k-disc.

A **signature context** Δ over a sort X is a finite list of declarations, each of one of these kinds:
- an operation o : S(X) → T(X), where S and T are functors 𝒦 → 𝒦 built from X, constants (fixed objects of 𝒦), finite limits, finite colimits, ×, ⊗, cotensors [A, –] and lax cotensors by constants, and Hom_X(x, y) for points x, y : ⊤ → X declared earlier;
- a cell c : u ⇒ v of some dimension between composites of earlier operations;
- a mark: X lies in a reflective subcategory closed under limits and filtered colimits (e.g. n-truncated objects), or an operation is invertible.

S and T may use X with any variance (for example [X, X]).

A **model** is an object A with interpretations of the declarations. A **(strong) model morphism** is a map h : A → B with invertible cells h ∘ o_A ≅ o_B ∘ S(h) for each operation, where S(h) is defined. When S or T is not covariant in X, use the relational form instead: the pair (o_A, o_B) is related by the graph of h through Reynolds' relational action. Write Mod_Δ for the resulting (∞,1)-category, which may be large, and U : Mod_Δ → 𝒦 for the forgetful functor.

**Positivity** (known case). Call Δ *positive* if every target T preserves limits (it is built from X, ⊤, Hom_X, cotensors by constants and finite limits) and every source S is covariant and accessible. Then Mod_Δ has an initial object μΔ, U creates limits, and lim U ≃ U(μΔ). This follows from Adámek–Rosický-style arguments, as in Lurie, Kerodon 9.4.9 and 9.5.1–9.5.2, and from Freyd's observation that the limit of the identity of a category is its initial object.

**Representability with a binder.** For an object W, a **definable cone** is a term W → X in an internal language containing the formers above (and their universal properties), read over the generic model. Its interpretation is a family (f_A : W → U(A))_A. Say that **BREP holds at Δ** if lim U exists and every definable cone is natural along all strong model morphisms, coherently, so that it factors uniquely through lim U.

## What is known

1. For positive Δ, BREP holds (relational parametricity over spans of models, with the initial model computed over a base).
2. For Δ = (X, t : ⊤ → ⊤ ⊔ ⊤), Mod_Δ ≃ 𝒦 ⊔ 𝒦 has no initial object, but lim U ≃ ∅ × ∅ ≃ ∅ exists, and the factorization property holds. So BREP can hold where Mod_Δ has no initial object.
3. Let Δ = Δ₀ ∪ (t : C → T₁(X) ⊔ T₂(X)) with C a connected constant object, and suppose Δ₀ ∪ (t_i : C → T_i(X)) is positive for i = 1, 2. A map from a connected object into a coproduct factors through one summand, so Mod_Δ is the coproduct of the two model categories. Then lim U ≃ μ₁ × μ₂, and BREP holds.
4. For a fixed classifying object BG of a finitely presented group G, Δ = (X, t : ⊤ → BG) has an initial model iff G is trivial, which is undecidable (Adian–Rabin). Here, however, lim U exists for every G.

## Questions

**Q1 (main).** Characterize the signature contexts Δ for which lim U : Mod_Δ → 𝒦 exists, and those for which, in addition, every definable cone factors through it (BREP holds). Is there a decidable syntactic class that contains every positive Δ, is strictly larger, and on which BREP holds? If there is a maximal such class among those closed under the obvious syntactic operations (adding declarations, substituting constants), describe it. Otherwise prove that none exists. For example, show that any decidable class on which BREP holds and which contains a given non-positive Δ₀ fails to be closed under some such operation.

**Q2 (fallback).** If Q1 is out of reach, decide BREP for the two smallest non-positive families:
- (a) a target that is a finite coproduct of limit-preserving functors, T = T₁ ⊔ T₂, with a source that is not a connected constant (e.g. S(X) = X, or a constant ⊤ ⊔ ⊤);
- (b) an operation whose source uses X contravariantly, o : [X, X] → X.
