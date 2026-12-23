# Iterated spans and higher Morita categories

*2026-12-23, ledger S125, rows D32 and D33 of `wanted-results-literature-compared.md`. Thread "Extend classifiers and fibration colimits", at the coordinator's request. Argument level, **read** (`reviews/iterated-spans-and-morita-check-2026-12-23.md`): Theorem S holds, with L-1 and S-2; Theorem M holds as mathematics, and its kernel derivation needs M-1 (relative left Kan extension) and M-2. It uses:*
- *Theorems C, E and F of `segal-families-by-modules.md` (read);*
- *Theorem 1 of `en-algebras-and-additivity.md` (read);*
- *the row on pointwise Kan extension in `wanted-results.md` §3 (read).*

*No new rule. f ; g is f first. n is a numeral throughout. Each n is a separate theorem, proved by induction on numerals, as in `en-algebras-and-additivity.md`.*

## 0. Outcome

1. **One iteration scheme** (§2, Proposition I). Suppose a construction takes a structured (∞,1)-category A to a Segal family whose homs are made by the construction one level down, and works in families. Then iterating it gives objects F_n(A) with Hom_{F_n(A)}(x, y) ≃ F_{n−1}(Ch(A)_{x,y}). Two facts make the iteration go:
   - Theorem F of the module note, which does the construction in families;
   - Lemma P: the object L_X of a Segal family preserves finite products. This follows from Theorem E, since the nerve is fully faithful.
2. **D32, iterated spans** (§3, Theorem S). Let C be an (∞,1)-category with pullbacks. There is an object Span_n(C) such that:
   - its objects are those of C;
   - Hom_{Span_n(C)}(x, y) ≃ Span_{n−1}(C_{/x×y}), with Span_0 := Core;
   - composition is by pullback.

   So it is an (∞,n)-category. For n = 1 it is Span(C) of `objects-from-homs.md` §2.2.
3. **D33, higher Morita categories** (§4, Theorem M). Let S be an E_n-monoidal (∞,1)-category with geometric realisations, compatible with ⊗ in each variable. There is an object Mor_n(S) such that:
   - its objects are the E_n-algebras;
   - Hom(A, B) ≃ Mor_{n−1}(BMod_{A,B}(S)), with Mor_0(S) := S;
   - composition is the relative tensor product.

   It is an (∞,n+1)-category. For n = 1 it is the Morita (∞,2)-category of `objects-from-homs.md` §2.3.
4. **Duals and adjoints** (§5).
   - *Spans.* Every object of Span_n(C) is dualizable, and every k-cell for 1 ≤ k < n has both adjoints, given by the reversed span. Explicit data are written out.
   - *Morita.* When S is symmetric monoidal, every object of Mor_1(S) is dualizable, with dual A^op. The higher adjoints in Mor_n(S) are not written out (§6).
5. **C20 was already written out** (`sketched-rows-written-out.md` §17.3, Theorem 45, read). This note does not touch it.

The constructions are those of Haugseng, *Iterated spans and classical topological field theories* (arXiv:1409.0837), and *The higher Morita category of E_n-algebras* (Geom. Topol. 21 (2017), arXiv:1412.8459). Here they are reached through the hom recursion, which those papers prove as a theorem about their n-fold Segal spaces. The two routes agree by Theorem E: an object is determined by its nerve.

## 1. Products

> **Lemma P.** Let X and Y be Segal families of ω-categories with groupoids of vertices. Then L_{X×Y} ≃ L_X × L_Y, with vertices X₀ × Y₀. Here X × Y is formed levelwise over Δ.

*Proof.* X × Y is a Segal family, since the Segal maps are products of invertible maps.
- The nerve is a limit, so N(L_X × L_Y) ≃ N(L_X) × N(L_Y), which is X × Y by Theorem D.
- Every object of L_X × L_Y is merely a vertex, since this holds in each factor.
- So L_X × L_Y and L_{X×Y} are two objects with vertices X₀ × Y₀ and the same nerve, X × Y.
- By Theorem E, the identity of X × Y comes from a functor with vertices in each direction, and the two composites are the identity, again by Theorem E. ∎

The same argument gives L_⊤ ≃ ⊤.

## 2. The iteration scheme

A **chain structure** on a class 𝒜 of structured (∞,1)-categories, with a class of maps between them, consists of the following data, for each A in 𝒜:
- a groupoid V(A) of vertices;
- a family Ch(A) over the (∞,1)-category T_A := ∫_{Δ^op} V(A)^{•+1}. Its fibre Ch_k(A)_{x⃗} over (k, x⃗) is in 𝒜, and its transports are maps of 𝒜;
- Ch₀(A)_x ≃ ⊤;
- **the Segal condition**: along the spine, Ch_k(A)_{x⃗} ≃ ∏_{i<k} Ch₁(A)_{x_i, x_{i+1}}.

The data must be given in families. For a family A → T over an (∞,1)-category T, whose transports are maps of 𝒜, they must form a family over ∫_T T_{A_t} with the same properties.

> **Proposition I.** Let F₀ assign to each A in 𝒜 an object F₀(A). Suppose F₀ works in families, as a family over T for each family A over T as above, and preserves finite products. Define F_n(A) := L_{X_n(A)}, where X_n(A) is the family over Δ with fibre Σ_{x⃗} F_{n−1}(Ch_k(A)_{x⃗}) at [k].
>
> Then for every numeral n, F_n is defined, works in families and preserves finite products. Its vertices are V(A), and
>
>   Hom_{F_n(A)}(x, y) ≃ F_{n−1}(Ch₁(A)_{x,y}),   with composition F_{n−1} of the face [1] → [2].

*Proof by induction on n.* Suppose this holds for F_{n−1}.

1. *X_n(A) is a family over Δ.* Apply F_{n−1}, in families, to the family Ch(A) over T_A. This gives a family over T_A, of the same variance, since Ch is contravariant along Δ. Its total object, mapped to Δ^op through T_A, is X_n(A).
2. *It is a Segal family.*
   - Its vertices are Σ_x F_{n−1}(⊤) ≃ V(A), by Lemma P with no factors.
   - Its Segal maps are F_{n−1} of the Segal maps of Ch, which are invertible. Then F_{n−1} turns the product into a product.
   - The fibres are ω-categories, and the Segal maps are maps of objects, so this is a Segal family in the sense of Theorem C.
3. *F_n(A) and its homs.* Theorem C gives F_n(A) := L_{X_n(A)}, with homs X_n(A)₁ over (x, y), that is F_{n−1}(Ch₁(A)_{x,y}), and the stated composition.
4. *In families.* For A over T, step 1 gives a family over T × Δ. Each fibre over t is X_n(A_t), and the transports over T are F_{n−1} of maps of 𝒜. These preserve the arrows cartesian over Δ, since X_n is a functor of both variables, which is case (ii) of the hypothesis F-1 of Theorem F. So Theorem F gives F_n(A) as a family over T.
5. *Products.* Ch(A × B) ≃ Ch(A) × Ch(B) as families over T_A × T_B, since chains in a product are pairs of chains. So X_n(A × B) ≃ X_n(A) × X_n(B), by the induction hypothesis, and Lemma P gives F_n(A × B) ≃ F_n(A) × F_n(B). ∎

*No universe is used.* At each n, F_n is a construction on the given A, and n is a numeral. The statement "for all n" is a scheme, as for E_n.

*Levels.* If F₀(A) is an (∞,m)-category for every A, then F_n(A) is an (∞,m+n)-category. This is the wanted result "an object is an n-category if its homs are".

## 3. D32: iterated spans

𝒜 is the (∞,1)-categories with pullbacks, and its maps are the functors that preserve pullbacks.
- V(C) := Core(C).
- **Σ^k** is the poset of intervals (i, j), 0 ≤ i ≤ j ≤ k, with (i, j) → (i′, j′) when i ≤ i′ ≤ j′ ≤ j. A diagram Σ^k → C is **cartesian** if every square (i, j) → (i, j′), (i′, j) → (i′, j′) is a pullback.
- Ch_k(C)_{x⃗} is the full sub-object of Fun(Σ^k, C) on the cartesian diagrams whose values at the (i, i) are x_i. As a family over T_C it is a pullback of Fun(Σ^•, C) → Core(C)^{•+1}, where Σ^• is a family of posets over Δ. So it is formed by the present rules.
- **Segal.** A cartesian diagram is the right Kan extension of its restriction to the intervals of length ≤ 1, which is a chain of spans x_i ← s_i → x_{i+1}. So Ch_k(C)_{x⃗} ≃ ∏ C_{/x_i × x_{i+1}}. Right Kan extension into C along a functor between posets is the row on pointwise Kan extension, whose homs are groupoids as it requires.
- Ch_k(C)_{x⃗} has pullbacks, formed pointwise, since pullbacks commute with pullbacks. The restrictions along θ preserve them. So the fibres and transports are in 𝒜.
- Ch₀(C)_x is the one diagram with value x, so it is ⊤.
- F₀ := Core. It works in families, since Core of a family is formed fibrewise, and it preserves products.

> **Theorem S.** For every numeral n and every (∞,1)-category C with pullbacks, Span_n(C) := F_n(C) is an (∞,n)-category with objects those of C, and Hom(x, y) ≃ Span_{n−1}(C_{/x×y}). Composition is Span_{n−1} of the pullback functor C_{/x×y} × C_{/y×z} → C_{/x×z}. The same holds in families over any (∞,1)-category.

*Proof.* Proposition I. Ch₁(C)_{x,y} = C_{/x×y}, and the face [1] → [2] is the composite of spans, which is the pullback. The level count is that of §2 with m = 0. ∎

- **n = 1.** Span₁(C) has homs Core(C_{/x×y}) and objects those of C. This is the (∞,1)-category of spans. Its homotopy 1-category is C22, and it agrees with L_S of `objects-from-homs.md` §2.2 on objects and homs, so the two are equivalent by Theorem E.
- **n = 2.** The homs are Span₁(C_{/x×y}): spans of spans, with 3-cells the equivalences between them. This is Haugseng's Span₂(C).

## 4. D33: higher Morita categories

*Monoidal structure without a universe.* An **E_n-monoidal (∞,1)-category** S is a family S^⊗ → (Δ^op)^n that satisfies the nested Segal conditions of `en-algebras-and-additivity.md` §1 in each variable, with fibre S over ([1], …, [1]). It is cocartesian in each variable. This is a family, not a functor into a universe.
- *Algebras* are sections that send the inert arrows to cocartesian ones. Alg_{E_n}(S) is a full sub-object of the sections, since this is an Inv condition.
- **Geometric realisations.** S has colimits of Δ^op-diagrams, each given by a cone, and ⊗ preserves them in each variable (`standard-results-written-out.md` §5, the row on colimits from a cone for each diagram). This is a property of S.
- 𝒜_n is the E_n-monoidal (∞,1)-categories with geometric realisations compatible with ⊗. Its maps are the E_n-monoidal functors that preserve geometric realisations.

**The chain structure.** Write S as an E₁-monoidal category in 𝒜_{n−1}, by Theorem 1 of `en-algebras-and-additivity.md` (currying the first variable).
- V(S) := Core Alg_{E_n}(S), the E_n-algebras.
- **Ch_k(S)_{A⃗}** is the object of composite-cocartesian algebras over Δ^op_{/[k]} with vertices A⃗ (Haugseng 2017, §4, the composite-cocartesian algebras). These are sections of the pullback of S^⊗ along Δ^op_{/[k]} → Δ^op, inert-cocartesian, whose values at the vertices are the A_i. The condition *composite-cocartesian* says that the value at each interval of length ≥ 2 is the relative tensor product of its pieces. For k = 1, Ch₁(S)_{A,B} = BMod_{A,B}(S).
  - All of this is a limit, with Inv conditions.
  - Δ^op_{/[k]} is a slice of the object Δ^op, so it is formed by the present rules.
- **Segal.** Ch_k(S)_{A⃗} ≃ ∏ BMod_{A_i, A_{i+1}}(S). The map from left to right is restriction, and its inverse is the operadic left Kan extension along the inclusion of the spine. Its values are bar constructions, which are colimits of Δ^op-diagrams in S. They exist by hypothesis, and are compatible with ⊗, so the Kan extension is composite-cocartesian. This is the Segal condition for ALG_1(S) in Haugseng 2017, §4, and its kernel form is the row on pointwise Kan extension, along a functor of 1-categories.
- **In 𝒜_{n−1}.** Each Ch_k(S)_{A⃗} is E_{n−1}-monoidal, by the remaining n − 1 variables. It has geometric realisations, formed in S since the forgetful functor from bimodules creates them (bar constructions commute with geometric realisations). The face maps are relative tensor products, which are E_{n−1}-monoidal and preserve geometric realisations.
- Ch₀(S)_A is the algebras over Δ^op_{/[0]} at A: A as a module over itself, a contractible choice. So it is ⊤.
- F₀ := the identity. Its value is S itself, as an (∞,1)-category, not its core. It works in families and preserves products.

> **Theorem M.** For every numeral n and every S in 𝒜_n, Mor_n(S) := F_n(S) is an (∞,n+1)-category whose objects are the E_n-algebras in S, with Hom(A, B) ≃ Mor_{n−1}(BMod_{A,B}(S)), composition the relative tensor product, and Mor_0(S) = S. The same holds in families.

*Proof.* Proposition I, with m = 1 in the level count. Ch₁(S)_{A,B} = BMod_{A,B}(S), and the face [1] → [2] is (M, N) ↦ M ⊗_B N. ∎

- **n = 1.** Mor₁(S) has objects the algebras, homs BMod_{A,B}(S) with all bimodule maps, and composition ⊗_B. It agrees with `objects-from-homs.md` §2.3 on objects and homs, so the two are equivalent by Theorem E.
- **Agreement with the literature.** Haugseng's Mor_n(S) is an n-fold Segal space whose mapping (∞,n)-categories are Mor_{n−1}(BMod_{A,B}(S)) (Haugseng 2017, the theorem on mapping objects). So its underlying (∞,n+1)-category has the same nerve as F_n(S), and Theorem E identifies them.

## 5. Duals and adjoints

**Spans.** Let C have pullbacks and a last object ⊤, and give Span_n(C) the product ×, which is a monoidal structure on it by Lemma P, since Span_n(C × C) ≃ Span_n(C) × Span_n(C).
- *Objects.* The dual of x is x.
  - The evaluation is the span x × x ← x → ⊤, the diagonal.
  - The coevaluation is ⊤ ← x → x × x.
  - The two zigzags are spans x ← P → x, where P is the pullback of the diagonals, which is x with both legs the identity. So the zigzags are the identity span 1_x, by a cell of type ≡ in Hom(x, x) = Span_{n−1}(C_{/x×x}).
- *k-cells, 1 ≤ k < n.* A k-cell is an object s of some hom Span_{n−k}(C_{/b}) between a and a′. Its right and left adjoint is the reversed span s^R.
  - The unit 1 ⇒ s^R ∘ s is the (k+1)-cell given by the diagonal s → s ×_{a′} s.
  - The counit s ∘ s^R ⇒ 1 is the reversed diagonal.
  - The triangle identities are again pullbacks of diagonals, and so cells of type ≡, as for objects.

  This uses only the homs of Theorem S and the computation of pullbacks in C. It is Haugseng 1409.0837, the theorem on duals in Span_n.

**Morita.** Let S also be symmetric monoidal, so that Mor₁(S) is monoidal by ⊗ of algebras, using Lemma P.
- The dual of A is A^op.
- The evaluation and coevaluation are A as an A ⊗ A^op-module, read in the two directions.
- The zigzags are A ⊗_A A ≃ A, the unit law of the relative tensor product.

*Higher adjoints in Mor_n(S)* (Gwilliam–Scheimbauer, *Duals and adjoints in higher Morita categories*, arXiv:1804.10924) need finiteness conditions on the bimodules. They are not written out here (§6).

## 6. Items

| Item | Owner |
|---|---|
| A reading | done (`reviews/iterated-spans-and-morita-check-2026-12-23.md`); L-1, M-1, M-2, S-1, S-2 to do: this thread |
| Adjoints of k-cells in Mor_n(S), n ≥ 2, under the finiteness conditions of Gwilliam–Scheimbauer | this thread |
