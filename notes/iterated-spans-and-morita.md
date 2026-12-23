# Iterated spans and higher Morita categories

*2026-12-23, ledger S125, rows D32 and D33 of `wanted-results-literature-compared.md`. Thread "Extend classifiers and fibration colimits", at the coordinator's request. Argument level, **read** (`reviews/iterated-spans-and-morita-check-2026-12-23.md`): Theorem S holds, with L-1 and S-2; Theorem M holds as mathematics, and its kernel derivation needed M-1 (relative left Kan extension) and M-2. **All five points, L-1, M-1, M-2, S-1 and S-2, are written in**: Lemma P by one functor, Lemma K (relative and operadic left Kan extension of sections, **unread**), Proposition I for a sequence of classes, the spans Sp(x, y), and the tensor Span_n(×). §5.2, the adjoints in Mor_n(S), is new and **unread**. *Later:* the lemma (Glue) of the operadic form of Lemma K was false as stated. Step 4 has a new proof without it, by "List wanted results from the literature", **read, holds** (`reviews/lemma-k-step-4-check-2026-12-23.md`). *Closed, 2026-12-23:* §§5.2 and 5.3 are read (`reviews/rotation-adjoints-reading-2026-12-23.md`, `reviews/rotation-units-and-cuts-second-reading-2026-12-23.md`), so D33 is derived and read. *Earlier:* Proposition H₁ is rewritten on the researchers' answer to `conjectures/answered/rotation-in-iterated-segal-en-prompt-2026-12-23.md`, with a check of what the kernel needs for it (§5.2, **unread**). It uses:*
- *Theorems C, E and F of `segal-families-by-modules.md` (read);*
- *Theorem 1 of `en-algebras-and-additivity.md` (read);*
- *the row on pointwise Kan extension in `wanted-results.md` §3, in the general form of Theorem B of `pointwise-kan-extension.md` (read).*

*No new rule. f ; g is f first. n is a numeral throughout. Each n is a separate theorem, proved by induction on numerals, as in `en-algebras-and-additivity.md`.*

## 0. Outcome

1. **One iteration scheme** (§2, Proposition I). Suppose a construction takes a structured (∞,1)-category A to a Segal family whose homs are made by the construction one level down, and works in families. Then iterating it gives objects F_n(A) with Hom_{F_n(A)}(x, y) ≃ F_{n−1}(Ch(A)_{x,y}). Two facts make the iteration go:
   - Theorem F of the module note, which does the construction in families;
   - Lemma P: the object L_X of a Segal family preserves finite products. This follows from Theorem E, since the nerve is fully faithful.
2. **D32, iterated spans** (§3, Theorem S). Let C be an (∞,1)-category with pullbacks. There is an object Span_n(C) such that:
   - its objects are those of C;
   - Hom_{Span_n(C)}(x, y) ≃ Span_{n−1}(Sp(x, y)), with Span_0 := Core. Here Sp(x, y) is the (∞,1)-category of spans x ← s → y, which is C_{/x×y} when the product exists;
   - composition is by pullback.

   So it is an (∞,n)-category. For n = 1 it is Span(C) of `objects-from-homs.md` §2.2.
3. **D33, higher Morita categories** (§4, Theorem M). Let S be an E_n-monoidal (∞,1)-category with geometric realisations, compatible with ⊗ in each variable. There is an object Mor_n(S) such that:
   - its objects are the E_n-algebras;
   - Hom(A, B) ≃ Mor_{n−1}(BMod_{A,B}(S)), with Mor_0(S) := S;
   - composition is the relative tensor product.

   It is an (∞,n+1)-category. For n = 1 it is the Morita (∞,2)-category of `objects-from-homs.md` §2.3.
4. **Duals and adjoints** (§5).
   - *Spans.* Every object of Span_n(C) is dualizable, and every k-cell for 1 ≤ k < n has both adjoints, given by the reversed span. Explicit data are written out.
   - *Morita* (§5.2). When S is symmetric monoidal, every object of Mor_n(S) is dualizable, with dual A^op. For every S in 𝒜_n, every k-cell with 1 ≤ k < n has both adjoints (Proposition H), given the case of 1-cells for m ≥ 2 (Proposition H₁, now proved on the researchers' answer to the rotation prompt; read, except for the half turn). No finiteness is needed below the top. The n-cells have adjoints exactly when they are dualizable bimodules, which is a real condition.
5. **C20 was already written out** (`sketched-rows-written-out.md` §17.3, Theorem 45, read). This note does not touch it.

The constructions are those of Haugseng, *Iterated spans and classical topological field theories* (arXiv:1409.0837), and *The higher Morita category of E_n-algebras* (Geom. Topol. 21 (2017), arXiv:1412.8459). Here they are reached through the hom recursion, which those papers prove as a theorem about their n-fold Segal spaces. The two routes agree by Theorem E: an object is determined by its nerve.

## 1. Products

> **Lemma P.** Let X and Y be Segal families of ω-categories with groupoids of vertices. Then L_{X×Y} ≃ L_X × L_Y, with vertices X₀ × Y₀. Here X × Y is formed levelwise over Δ.

*Proof.* X × Y is a Segal family, since the Segal maps are products of invertible maps.
- The nerve is a limit, so N(L_X × L_Y) ≃ N(L_X) × N(L_Y), which is X × Y by Theorem D.
- Theorem E describes the functors *out of* L_{X×Y}. Applied to the identity of X × Y, read as a map into N(L_X × L_Y), it gives Φ : L_{X×Y} → L_X × L_Y. Only this direction is used: a functor in the other direction would need L_X × L_Y to be of the form L_Z already, which is the statement.
- Φ is the identity on vertices X₀ × Y₀.
- On homs Φ is the identity of X₁ × Y₁ over each pair of vertices. Theorem C identifies the homs of both sides with the fibres of X₁ × Y₁, and Φ comes from the identity of the nerves.
- Every object of L_X × L_Y is merely a vertex, since this holds in each factor.

So Φ is fully faithful and hits every object, and it is an equivalence. This is the step of Proposition 13, step 6, of `last-literature-rows.md`. ∎

The same argument gives L_⊤ ≃ ⊤. *Comparison by one functor.* Below, "the two are equivalent by Theorem E" always means this argument: Theorem E gives a functor out of the object built here, it is the identity on vertices and on homs, and every object of the target is merely a vertex.

## 2. The iteration scheme

A **chain structure** on a sequence of classes 𝒜_0, 𝒜_1, 𝒜_2, … of structured (∞,1)-categories, each with a class of maps and closed under finite products, consists of the following data, for each n ≥ 1 and each A in 𝒜_n. A constant sequence 𝒜_n = 𝒜 is allowed, and is the case of §3.
- a groupoid V(A) of vertices;
- a family Ch(A) over the (∞,1)-category T_A := ∫_{Δ^op} V(A)^{•+1}. Its fibre Ch_k(A)_{x⃗} over (k, x⃗) is in 𝒜_{n−1}, and its transports are maps of 𝒜_{n−1};
- Ch₀(A)_x ≃ ⊤;
- **the Segal condition**: along the spine, Ch_k(A)_{x⃗} ≃ ∏_{i<k} Ch₁(A)_{x_i, x_{i+1}}.

The data must be given in families. For a family A → T over an (∞,1)-category T, with fibres in 𝒜_n and transports maps of 𝒜_n, they must form a family over ∫_T T_{A_t} with the same properties.

> **Proposition I.** Let F₀ assign to each A in 𝒜_0 an object F₀(A). Suppose F₀ works in families, as a family over T for each family A over T as above, and preserves finite products. For A in 𝒜_n define F_n(A) := L_{X_n(A)}, where X_n(A) is the family over Δ with fibre Σ_{x⃗} F_{n−1}(Ch_k(A)_{x⃗}) at [k].
>
> Then for every numeral n, F_n is defined, works in families and preserves finite products. Its vertices are V(A), and
>
>   Hom_{F_n(A)}(x, y) ≃ F_{n−1}(Ch₁(A)_{x,y}),   with composition F_{n−1} of the face [1] → [2].

*Proof by induction on n.* Suppose this holds for F_{n−1}.

1. *X_n(A) is a family over Δ.* Apply F_{n−1}, in families, to the family Ch(A) over T_A, whose fibres are in 𝒜_{n−1}. Each step uses the induction hypothesis only on these fibres, so the classes may change with n. This gives a family over T_A, of the same variance, since Ch is contravariant along Δ. Its total object, mapped to Δ^op through T_A, is X_n(A).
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
- **Segal.** A cartesian diagram is the right Kan extension of its restriction to the intervals of length ≤ 1, which is a chain of spans x_i ← s_i → x_{i+1}. So Ch_k(C)_{x⃗} ≃ ∏ Sp(x_i, x_{i+1}). Right Kan extension into C along a functor between posets is the row on pointwise Kan extension, whose homs are groupoids as it requires.
- Ch_k(C)_{x⃗} has pullbacks, formed pointwise, since pullbacks commute with pullbacks. The restrictions along θ preserve them. So the fibres and transports are in 𝒜.
- Ch₀(C)_x is the one diagram with value x, so it is ⊤.
- F₀ := Core. It works in families, since Core of a family is formed fibrewise, and it preserves products.

> **Theorem S.** For every numeral n and every (∞,1)-category C with pullbacks, Span_n(C) := F_n(C) is an (∞,n)-category with objects those of C, and Hom(x, y) ≃ Span_{n−1}(Sp(x, y)), where Sp(x, y) has pullbacks, computed in C. Composition is Span_{n−1} of the pullback functor Sp(x, y) × Sp(y, z) → Sp(x, z). With finite limits, Sp(x, y) = C_{/x×y}. This is how Haugseng states it. The same holds in families over any (∞,1)-category.

*Proof.* Proposition I, with the constant sequence. Ch₁(C)_{x,y} = Sp(x, y), and the face [1] → [2] is the composite of spans, which is the pullback. The level count is that of §2 with m = 0. ∎

- **n = 1.** Span₁(C) has homs Core Sp(x, y) and objects those of C. This is the (∞,1)-category of spans. Its homotopy 1-category is C22, and it agrees with L_S of `objects-from-homs.md` §2.2 on objects and homs, so the two are equivalent by Theorem E.
- **n = 2.** The homs are Span₁(Sp(x, y)): spans of spans, with 3-cells the equivalences between them. This is Haugseng's Span₂(C).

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
- **Segal.** Ch_k(S)_{A⃗} ≃ ∏ BMod_{A_i, A_{i+1}}(S). The map from left to right is restriction, and its inverse is the operadic left Kan extension along the inclusion of the spine. Its values are bar constructions, which are colimits of Δ^op-diagrams in S. They exist by hypothesis, and are compatible with ⊗, so the Kan extension is composite-cocartesian. This is the Segal condition for ALG_1(S) in Haugseng 2017, §4. Its kernel form is Lemma K below, applied to the pullback of S^⊗ along Δ^op_{/[k]} → Δ^op, with i the inclusion of the spine, the active arrows those over active arrows of Δ^op, and hypothesis (2) the compatibility of ⊗ with geometric realisations. The colimit over the active slice at an interval (i, j) is the bar construction: the simplicial diagram of the bar construction is cofinal in that slice (Lurie, *Higher Algebra*, §4.4.2, the relative tensor product as an operadic colimit). So the values are the iterated relative tensor products, and the extension is composite-cocartesian. Conversely, a composite-cocartesian algebra is the extension of its restriction, since the counit is invertible at the intervals of length ≤ 1 and both sides are composite-cocartesian. So restriction is an equivalence.

> **Lemma K (relative left Kan extension of sections).** Let p : E → B be a family covariant over an (∞,1)-category B, and i : A → B a functor. Let B^a be a wide sub-object of B closed under composition, the *active* arrows (B^a = B is allowed), and A^a_{/b} := A ×_B (B^a)_{/b}. Suppose:
> 1. for each b in Core(B) and each section s of p over A, the diagram A^a_{/b} → E_b, (a, f : i a → b) ↦ f_!(s a), has a colimit (i_! s)(b) in E_b;
> 2. the transports g_! along arrows g : b → b′ of B preserve these colimits.
>
> If B^a = B, then i_! s is a section of p over B, and composition with the unit s → i^*(i_! s) is an equivalence Γ_B(t ∘ –)(i_! s, t) ≃ Γ_A(s, i^* t) for every section t over B: i_! is left adjoint to restriction. In general, suppose also that every arrow of B factors, uniquely up to a contractible choice, as an *inert* arrow followed by an active one, that E and the active slices decompose along inert arrows, as for an operad, and call a section an *algebra* when it sends inert arrows to cocartesian ones. For S^⊗ over Δ^op_{/[k]}: the fibre over an object with m pieces is S^m, the inert transports are projections, and the active slice at an object is the product of the active slices at its pieces. Suppose also that A is a full part of B closed under inert arrows, and (3) that the active slices are weakly contractible. Then the same holds with algebras in place of sections. If i is fully faithful, the unit is invertible.

*Proof.* (Argument level, the route (a) of the reading.)
1. *Fibrewise colimits are relative colimits.* For e over b′ and g : b → b′, the maps over g from x in E_b to e are the maps g_! x → e in E_{b′}, since p is covariant. By (2), g_! of the colimit (i_! s)(b) is the colimit of the transported diagram. So maps over g out of (i_! s)(b) are the cocones over g out of the diagram. This is the colimit relative to B (Lurie, HTT, Proposition 4.3.1.10).
2. *The extension as a family that is representable at each object.* Let M be the family over B × E whose fibre over (b, e) is the cocones, over the arrows from b to p(e), out of the diagram of (1) at b. It is contravariant in b and covariant in e. By step 1 it is representable at each b, by (i_! s)(b). Theorem A of `pointwise-kan-extension.md` is stated for any family M over B × C. With C := E, it gives L : B → E with L ↓ E ≃ M. Since the representing objects lie over b, L is a section of p.
3. *The adjunction.* As in the proof of Theorem B there, with maps over arrows of B in place of maps in C. A map of sections L → t is, at each b, a cocone from the diagram at b to t(b), naturally in b, and these are the maps s → i^* t over A. When B^a = B, no more is needed.
   L(g) lies over g for every g, so p ∘ L ≃ 1_B as a functor: L is a section.
4. *Operadic form* (K-1 of the second reading; proof replaced, see below). Take the full slices A_{/b}, with all arrows f : i a → b, in place of the active ones. Then steps 1 to 3 apply with B^a = B, and give i_! as a left adjoint among all sections. Three things are to be checked.
   - *The colimits exist, and are those of the active slices.* A is a full part of B that is closed under inert arrows (the intervals of length ≤ 1). Factor f : i a → b as an inert a → a′ and an active g : a′ → b. Then (a′, g) is the reflection of (a, f) into A^a_{/b}: a map from (a, f) to an active (a₁, g₁) factors through a → a′ in one way, by uniqueness of the factorisation. So A^a_{/b} → A_{/b} has a left adjoint, hence it is final (`literature-rows-written-out.md` §5), and the colimit over A_{/b} is the one over A^a_{/b}.
   - *Transports keep them.* This is hypothesis (2) along active arrows. Along inert ones the transport is a projection of a product of fibres, and colimits there are formed in each coordinate.
   - *i_! s is an algebra if s is.* Let b have the pieces b_j. The active slice at b is the product of the A^a_{/b_j}, and the j-th coordinate of the diagram depends on the j-th factor only: f_!(s a) = ((f_j)_!(s a_j))_j. This coordinatewise form is where s being an algebra is used. **Hypothesis (3): the active slices are weakly contractible.** Then the projection of the product to the j-th factor is final, so the j-th coordinate of (i_! s)(b) is (i_! s)(b_j), by the map i_! s gives for b → b_j. So inert arrows go to cocartesian ones. For intervals, (3) holds: at length ≤ 1 the slice has a last object, and at length ≥ 2 the simplicial diagram of the bar construction is final in it, and Δ^op is weakly contractible.

   Algebras are a *full* sub-object of the sections, and i_! and i^* keep them. So the adjunction restricts to algebras.

   *What was wrong before.* An earlier version built i_! over the active arrows and glued. Its lemma (Glue), that restriction from algebras over B to multiplicative sections over B^a is an equivalence, is **false** if "multiplicative" is a property of the section, with all maps of sections allowed. *Example:* B = Δ^op_{/[2]}, with values in vector spaces, A₀ = A₁ = A₂ = k, and bimodules M, N ≠ 0 with a pairing M ⊗ N → P. Active arrows keep the end points. Scale the piece M by c and the piece N by c⁻¹ at the objects from 0 to 2 that pass through 1, and do nothing elsewhere. This is an automorphism of the section over B^a. It is the identity at the object (0, 1), so for c ≠ 1 it does not come from a map of algebras. With the identifications of the values as structure the lemma may hold, but it is not needed.
5. *Fully faithful i.* The slice at i a has a last object (a, 1), so the colimit is s a. ∎

*What it rests on:* Theorem A of `pointwise-kan-extension.md`, read; the colimits of (1), from a cone for each diagram (`standard-results-written-out.md` §5); and covariant families. The homs of B here are sets, so the colimits in (1) are ordinary ones (the first bullet of "for users" in `pointwise-kan-extension.md`). For B with directed 2-cells the same proof gives the marked form of Theorem B there.
- **In 𝒜_{n−1}.** Each Ch_k(S)_{A⃗} is E_{n−1}-monoidal, by the remaining n − 1 variables. It has geometric realisations, formed in S since the forgetful functor from bimodules creates them (bar constructions commute with geometric realisations). The face maps are relative tensor products, which are E_{n−1}-monoidal and preserve geometric realisations.
- Ch₀(S)_A is the algebras over Δ^op_{/[0]} at A: A as a module over itself, a contractible choice. So it is ⊤.
- F₀ := the identity. Its value is S itself, as an (∞,1)-category, not its core. It works in families and preserves products.

> **Theorem M.** For every numeral n and every S in 𝒜_n, Mor_n(S) := F_n(S) is an (∞,n+1)-category whose objects are the E_n-algebras in S, with Hom(A, B) ≃ Mor_{n−1}(BMod_{A,B}(S)), composition the relative tensor product, and Mor_0(S) = S. The same holds in families.

*Proof.* Proposition I, with m = 1 in the level count. Ch₁(S)_{A,B} = BMod_{A,B}(S), and the face [1] → [2] is (M, N) ↦ M ⊗_B N. ∎

- **n = 1.** Mor₁(S) has objects the algebras, homs BMod_{A,B}(S) with all bimodule maps, and composition ⊗_B. It agrees with `objects-from-homs.md` §2.3 on objects and homs, so the two are equivalent by Theorem E.
- **Agreement with the literature.** Haugseng's Mor_n(S) is an n-fold Segal space whose mapping (∞,n)-categories are Mor_{n−1}(BMod_{A,B}(S)) (Haugseng 2017, the theorem on mapping objects). So its underlying (∞,n+1)-category has the same nerve as F_n(S), and Theorem E identifies them.

## 5. Duals and adjoints

### 5.1 Spans

Let C have finite limits. **The tensor is Span_n(×).** The product × : C × C → C keeps pullbacks, so it is a map of 𝒜, and F_n of it is a functor Span_n(C × C) → Span_n(C). By Lemma P, Span_n(C × C) ≃ Span_n(C) × Span_n(C). This tensor is not the categorical product of Span_n(C): in Span₁(C) that is the coproduct of C. The unit is ⊤.
- *Objects.* The dual of x is x.
  - The evaluation is the span x × x ← x → ⊤, the diagonal.
  - The coevaluation is ⊤ ← x → x × x.
  - The two zigzags are spans x ← P → x, where P is the pullback of the diagonals, which is x with both legs the identity. So the zigzags are the identity span 1_x, by a cell of type ≡ in Hom(x, x) = Span_{n−1}(Sp(x, x)).
- *k-cells, 1 ≤ k < n.* A k-cell is a span a ← s → a′ between two (k−1)-cells a, a′ with the same ends, an object of the Sp of the level below. Its right and left adjoint is the reversed span s^R.
  - The unit 1 ⇒ s^R ∘ s is the (k+1)-cell given by the diagonal s → s ×_{a′} s.
  - The counit s ∘ s^R ⇒ 1 is the reversed diagonal.
  - The triangle identities are again pullbacks of diagonals, and so cells of type ≡, as for objects.

  This uses only the homs of Theorem S and the computation of pullbacks in C. It is Haugseng 1409.0837, the theorem on duals in Span_n.

### 5.2 Morita

**Objects.** Let S be symmetric monoidal, with geometric realisations compatible with ⊗. Then S is in 𝒜_n for every n, and ⊗ : S × S → S is a map of 𝒜_n. So Mor_n(S) has the tensor F_n(⊗), by Lemma P, which is ⊗ of algebras.
- The dual of A is A^op: A with the first of its n multiplications reversed.
- The evaluation A ⊗ A^op → 1 and the coevaluation 1 → A^op ⊗ A are A itself, as a bimodule over A ⊗ A^op in the first direction, and an E_{n−1}-algebra in the others, read in the two directions.
- The zigzags are A ⊗_A A ≃ A, the unit law of the relative tensor product. This is an equivalence of E_{n−1}-algebras in BMod_{A,A}(S). An equivalence of objects of T gives an equivalence in Mor_{n−1}(T), the target read as a bimodule over the source. So the zigzags are invertible cells of Hom(A, A).

For n = 1 this is the classical statement. For all n it is part (1) of Gwilliam–Scheimbauer, *Duals and adjoints in higher Morita categories*, arXiv:1804.10924, Theorem 5.1, which uses a model by factorization algebras.

**k-cells below the top.** A cell f has a left (or right) adjoint when there are a cell g and unit and counit cells, one dimension up, with invertible triangle cells. All of these are cells of the hom between the source and target of f, composed there. So whether f has an adjoint is decided in that hom, and an equivalence of homs that keeps composition keeps it.

> **Proposition H (reduction).** Let n be a numeral and S in 𝒜_n. Suppose (H₁): for every m with 2 ≤ m ≤ n and every T in 𝒜_m, every 1-cell of Mor_m(T) has a left and a right adjoint. Then every k-cell of Mor_n(S) with 1 ≤ k < n has a left and a right adjoint.

*Proof by induction on k.* For k = 1 this is (H₁) with m = n. For k ≥ 2, a k-cell f lies in some Hom(A, B), which is Mor_{n−1}(BMod_{A,B}(S)) by Theorem M, with composition kept. There f is a (k−1)-cell, with k − 1 < n − 1, and BMod_{A,B}(S) is in 𝒜_{n−1} (§4). By the remark above and the induction hypothesis, at n − 1 and k − 1, f has both adjoints. ∎

So the question is the 1-cells of Mor_m(T), for m ≥ 2. By Theorem M, a 1-cell A : R → S is an E_{m−1}-algebra in BMod_{R,S}(T): a bimodule in the first direction, and an algebra in the other m − 1.

> **Proposition H₁.** Let m ≥ 2 and T in 𝒜_m. Every 1-cell A : R → S of Mor_m(T) has a right adjoint and a left adjoint. The right adjoint is B := K(A), the cell A with the second direction reversed and carried back to T by a half turn ρ^*T ≃ T in the first two directions. The unit and the counit are A again, with its R-action through l and its S-action through r. The left adjoint is also A with the second direction reversed, but carried back by the half turn taken the other way. (Its proof is that of the right adjoint, for T with the first direction reversed.) The two need not agree.

*Proof.* (Argument level.) The three steps that were sketched here are now the answer to the prompt `conjectures/answered/rotation-in-iterated-segal-en-prompt-2026-12-23.md`: the files `-analysis.md`, `-braids.md` and `-adjoints.md` beside it, with the finite checks in `-check.py` (which pass). The file `-adjoints.md` is **read, holds**, and so does this proposition as far as it rests on it (`reviews/rotation-adjoints-reading-2026-12-23.md`). The half turn is being read (see §6). For m > 2 replace T by the algebras of T in the directions 3 to m, which again have realisations, formed on underlying objects. An equivalence of such algebras gives an invertible bimodule, so the triangles hold in Mor_m(T). Here is how the files enter, and what the kernel needs for each.
1. *The half turn* (analysis §§1–3). Write an E_1^{⊗m}-algebra as a product representation of the **order operad** P: its operations on a finite set I are lists of m strict partial orders on I that separate every pair, ordered by inclusion, and the space of operations is the nerve of this finite poset, made a groupoid. The comparison (1) there identifies product representations of P with reduced m-fold Segal objects, by grid ranks and an interval resolution. A change of the list of tests, from (x, y) through (x+y, y) and (x+y, −x) to (y, −x), gives a quarter turn r with r^*X ≃ X, natural in X and in the ambient category. The comparisons are equivalences because certain finite posets of sign records are contractible (the sign lemma) and by Quillen's Theorem A. Two quarter turns give ρ. Only one equivalence is used here, so §4 of the analysis (the coherent action of SO(m), by piecewise rational matrices and descent on parameter simplices) is not needed. Lemma Δ below is the first step of this, with one multiplication.
2. *The adjoint and the duality* (adjoints §§1–3). Work in the monoidal bicategory D of algebras in the second direction and their bimodules, with the first-direction tensor. This is Mor_1 of T read in the second direction, monoidal by Lemma P. K reverses the second direction and transports by the half turn with the negative tensor comparison, whose sign is fixed in braids §3. Then A and B are a dual pair in D, with evaluation and coevaluation A itself (formula (3) there), and K(S) ≃ S as a horizontal algebra (from (5) and (6), mates of associativity). This gives the R- and S-actions on B, formula (7). *Shorter* (A-5 of the reading): duality alone gives B R → B and B → S B with all coherences, and one check on each shows that they are given by algebra maps. So (5), (6) for S, and K(S) ≃ S are not needed for the existence of adjoints.
3. *Unit and counit* (adjoints §5). For X : L → R and Y : L → S there is an equivalence, natural in X, Y and L,
   Hom(X ⊙_R A, Y) ≃ Hom(X, Y ⊙_S B).
   It is proved termwise on the bar and cobar expansions: maps out of a horizontal bar are a limit (restriction), and linearity is equivalent to colinearity by mates (adjoints §4). The images of the identities give η : R → A ⊙_S B and ε : B ⊙_R A → S, which are A with the actions through l and r.
4. *Triangles* (adjoints, the last subsection). They are the two composites of the equivalence above with its inverse, applied to the identities. The contraction of the four copies of A along a path, from §5.2 step 4 of the earlier sketch, is what happens on each entry: three uses of the split bar law A ⊗_A M ≃ M. The answer does this without replacing a tensor over a quotient by one over its source, which in isolation could change the answer.

*What the kernel needs for this* (checked here against the notes, at argument level):
- *Finite posets, decidable.* The orders, sign records and rank choices are finite sets of pairs of positions, with decidable predicates (feasibility of rational linear tests, by elimination). The rationals as a set are enough.
- *Nerves of finite posets as groupoids.* The space of operations is the localisation of the poset at all its arrows (`localisation-of-families.md`, read), or equally the realisation of its nerve as a coded simplicial set (`opetopic-types-without-truncation.md` §3a, read). Both are formed by the present rules.
- *Contractible categories of choices.* The sign lemma is an induction on the number of tests. Each step glues two contractible nerves along a contractible one, which is a pushout of groupoids, and retracts a side by a monotone map above the identity, which is a cell after localisation. Quillen's Theorem A is derived (row A17; `literature-rows-written-out.md` §5, read). Rank choices are a Grothendieck construction with contractible fibres, which is localisation of fibres again.
- *The interval resolution.* A degreewise equivalence of simplicial groupoids, and a map defined on the resolution. Precomposition with an equivalence of families over Δ^op is fully faithful, so this needs nothing new.
- *Evaluation.* Only restrictions of X along ordinal and slice functors (Δ^op_{/[1]} for the intervals), finite products, and pullbacks along units. All are present.
- *The braid supplement* is used for the sign of the half turn, and to have the evaluation and coevaluation as modules with all coherences: in the free example on one vertical algebra the operations are discrete, so this is a finite calculation with braids. Asphericity there goes by a fibre sequence of local systems over finite posets, which is Lemma 6.1 of `opetopic-types-without-truncation.md` in this form.
- *The free example is a monoidal envelope.* (An earlier version cited `last-literature-rows.md`, which has the Karoubi envelope and not this one.) For a category of operators O over a base B it is the pullback O ×_B Act(B) along the source of the active arrows of B, projected to B by their targets, so a limit (Lurie, *Higher Algebra*, Construction 2.2.4.1). Its fibre over an output q is the operations of O mapping actively to q, as the braid supplement uses it. A strong functor out of it is the same as an algebra: this is Lemma K for O → Env(O), whose active slices have last objects.
- *Modules over a realisation of algebras* (adjoints §4, "Restriction"). For a simplicial algebra P_• with realisation P, formed on underlying objects, modules over P are the limit of the modules over the P_i. An action on M is a system of maps P^{⊗k} ⊗ M → M. As ⊗ keeps realisations and Δ^op is sifted, P^{⊗k} ⊗ M is the realisation of the P_i^{⊗k} ⊗ M, so such systems are the limit of those for the P_i. The same for maps of modules.
- *Algebra maps as bimodules.* A pointed bimodule C → Q that is regular over Q is an algebra map C → Q. This is the free module adjunction, Map_Q(Q, M) ≃ Map(I, M), used on every P^{⊗k} ⊗ M → M as in the last item.
- *Adjoints.* Companions, conjoints and mates are D9 (`filtered-colimits-finality-lax-adjoints.md` §§3.2, 3.3, read). They hold for diagrams of any shape A, which gives the pasting of mates for all strings at once. Bars and their exchange in two directions use geometric realisations in 𝒜_m and the finality of diagonals in Δ^op.
- *Not needed:* the coherent SO(m)-action of analysis §4 (real piecewise rational matrices, hypersheaves on simplices). Stating it would need the reals with their topology and hyperdescent, and nothing here uses it.

So nothing new is needed in the kernel. Earlier versions of this proposition said A^∨ was both adjoints, and that steps 1, 3 and 4 were sketched. The first was imprecise: the left adjoint uses the opposite path.

*History of step 1.* Lemma Δ below was found here first. It is the case of one multiplication, and it is kept because it is short.

   - > **Lemma Δ (quarter turn of one multiplication).** For an E_1^{⊗2}-algebra X in an (∞,1)-category with finite products, there are equivalences of E_1-algebras (X, μ₁) ≃ (X, μ₂) ≃ (X, μ₁^rev), natural in X.

     *Proof.* Let Y_n be the fibre product of X([n],[n]) with the point, over the product of the off-diagonal cells, each mapped to its unit. So Y_n is the n × n grids with units off the diagonal, the identifications with the units included. The maps X(θ, θ) keep these: a block off the diagonal contains only off-diagonal cells, and a composite of units is a unit by the simplicial identities. So Y is a simplicial object, and Y_n ≃ X([1],[1])^n by the Segal conditions. Composing all rows is natural only for maps θ that keep the end points. So let Y′ be the same with a further row of units at each end: Y′_n lies in X([n], [0] ⋆ [n] ⋆ [0]), with the maps X(θ, 1 ⋆ θ ⋆ 1). A block in an added row contains only off-diagonal cells, so these maps keep the units too. Forgetting the added rows is an equivalence Y′ → Y. As 1 ⋆ θ ⋆ 1 keeps the end points, composing in the second variable is a natural map Y′ → X(–, [1]). In the same way, with added columns, there are Y ← Y″ → X([1], –). At level 1 these maps are the identity, by the unit laws. A map of Segal objects that is invertible at level 1 is invertible. So (X, μ₁) ≃ Y ≃ (X, μ₂). The anti-diagonal, with X(θ, rev θ), gives (X, μ₁) ≃ (X, μ₂^rev) in the same way. Composing the first with the second for the pair (μ₂, μ₁) gives (X, μ₁) ≃ (X, μ₁^rev). ∎

     This is the braiding, as an equivalence of E_1-algebras, with all its coherences. It is natural in X, so it also works with further variables kept as parameters.
   - *Where it stopped.* Lemma Δ uses up the second variable, and shearing 2-dimensional grids does not commute with the faces. The answer gets round this by reading grids through partial orders instead of a fixed grid, and changing the list of orders. A route by half twists was also proposed here; the braid supplement of the answer proves the asphericity it needed, but the answer's construction does not use it.

This is Gwilliam–Scheimbauer, Theorem 5.1 (2), for symmetric monoidal T, whose proof is the same pictures in factorization algebras. Here T is only E_m-monoidal.

*Consequence.* Propositions H and H₁ make every E_n-algebra in a symmetric monoidal S *fully n-dualizable* in Mor_n(S): objects have duals and k-cells for 1 ≤ k < n have adjoints. No finiteness condition is used. An earlier version of this note said otherwise; that was wrong.

**The top level, k = n.** By the recursion of Proposition H, an n-cell of Mor_n(S) is a 1-cell of Mor_1(T) for some T in 𝒜_1, that is, a bimodule M : A → B in T. Its right adjoint is a bimodule N : B → A with a unit A → M ⊗_B N and a counit N ⊗_A M → B satisfying the triangle identities. This is a condition on M, and it can fail. *Example:* T the vector spaces over a field k, A = B = k, and M an infinite-dimensional space, which has no dual. Here there is no rotation, because there is no direction left. Which E_n-algebras give (n+1)-dualizable objects, which is where this condition matters, is the conjecture of Lurie proved in P. Bustillo Vazquez, *Fully-dualizable and invertible E_n-algebras*, arXiv:2603.05688, and in C. Scheimbauer, P. Steffens and W. Stewart, *On dualizability and invertibility in the higher Morita category*, arXiv:2607.16953. Nothing here uses it. It is not a row of the literature table.

### 5.3 Units and cuts in the half turn (G-1)

The order construction (`conjectures/answered/rotation-in-iterated-segal-en-analysis-2026-12-23.md` §2) evaluates an E_1^{⊗m}-algebra X on *supported strings*. It puts units in the unoccupied cells and cuts a string into its components. The answer describes the coherence of these two steps as a strict diagram, but only sketches it (G-1 of `reviews/rotation-answer-check-2026-12-23.md`). This section writes it out.

*History.* A first version (Lemma U, PR 4065) used root rectangles and compression maps. The reading (`reviews/rotation-units-and-cuts-check-2026-12-23.md`) found that its part (1) holds and its part (2) does not, for three reasons:
- (a) for coarsenings and cuts the index functors cannot commute with Φ;
- (b) a coarsening arrow exists only for saturated rectangles;
- (c) coarsening changes root rectangles by spare cells. Example: m = 2, letters at (1,1) and (2,2), and the first two ranks of axis 1 tied.

The repair below avoids all three. It replaces root rectangles by a region that avoids the other letters, and replaces compression by a canonical counting map in the other direction. It then checks the identities between these maps by counting. Every comparison is X applied to a vertex map, so nothing is chosen.

**Data.** A *grid* G = ([r_1], …, [r_m]) is an object of Δ^m. Ranks are its edges and cells are tuples of ranks. A *rectangle* is a product of vertex intervals [a_i, b_i] ⊆ [r_i], so an empty side has a position (U-2 of the reading). A *supported grid* (G, S) has a set S of cells, the letters, using every rank. A *supported string* is (G_0, S_0), …, (G_n, S_n) with arrows α_t : G_{t−1} → G_t of (Δ^op)^m given on ranks by weakly monotone maps d_t with d_t(S_{t−1}) ⊆ S_t. Its vertex map is α_t^v(j) = #{r : d_t(r) ≤ j}. For a vertex map f and a rectangle Q, the *hull* f⟨Q⟩ is the rectangle of the images of the end points. Hulls compose: f⟨g⟨Q⟩⟩ = (fg)⟨Q⟩. The square of the inclusion of Q, f, the inclusion of f⟨Q⟩ and the restriction of f commutes in Δ^m on the nose.

**The value.** For (G, S) let 𝒰(G, S) be the poset of rectangles with no letter, empty-sided ones included, under inclusion. Put

  E(G, S) := X(G) ×_{lim_{Q ∈ 𝒰} X(Q)} ⊤,

with the limit taken over restrictions, and ⊤ → lim given by the units X([0]^m) → X(Q). This is a finite limit.

> **Lemma U1.** E(G, S) ≃ ∏_{c ∈ S} X([1]^m), by restriction to the letter cells.

*Proof* (U-1 of the reading). By the Segal conditions X(Q) ≃ ∏_{cells of Q} X([1]^m), with restrictions as projections, and X(Q) ≃ ⊤ for an empty-sided Q. So Q ↦ X(Q) on 𝒰 is right Kan extended from the cells in 𝒰. Every cell of a rectangle in 𝒰 is in 𝒰, so its limit is ∏ over the letter-free cells. By the Segal conditions on G, E(G, S) is X(G) with the letter-free cells set to units, which is the product over the letters. ∎

**Maps.** A *letter map* f : (G′, S′) → (G, S) is a vertex map f : G′ → G of Δ^m, an arrow G → G′ of (Δ^op)^m, such that f⟨Q′⟩ is letter-free for every letter-free Q′. It gives E(f) : E(G, S) → E(G′, S′): X(f) on X(G), and Q′ ↦ f⟨Q′⟩ on 𝒰, with the restricted maps X(f⟨Q′⟩) → X(Q′). Since hulls compose and the squares commute on the nose, E is a strict functor on supported grids and letter maps. Three kinds of letter maps occur.
1. *Steps.* α_t^v : (G_t, S_t) → (G_{t−1}, S_{t−1}). The hull of a letter-free Q is its inverse rectangle, which is letter-free because d_t takes letters to letters. So t ↦ E(G_t, S_t) is a functor [n] → 𝒞, the value of the string, with E(G_t, S_t) ≃ ∏_{S_t} X([1]^m) by Lemma U1. Composing steps is composing vertex maps, so inner faces and degeneracies of strings are strict.
2. *Coarsenings.* A coarsening ties adjacent ranks at each level, compatibly with the d_t, and is a bijection on letters. Its vertex map γ^v from the coarse grid to the fine one is a letter map. Coarsenings compose as vertex maps. By Lemma U1, E(γ) is an equivalence, the identity on the letters.
3. *Counting maps, for cuts.* Cutting at a later level k splits the letters of level t into components c: the letters below one letter of level k. Two things replace the root rectangle and the compression:
   - the poset 𝒱_c(G, S) of rectangles that contain no letter outside c. It contains 𝒰. Put E_c(G, S) := lim_{𝒱_c} X(Q) ×_{lim_𝒰 X(Q)} ⊤. Restriction from X(G) gives E(G, S) → E_c(G, S). By Lemma U1's argument, E_c(G, S) ≃ ∏_{c} X([1]^m).
   - the *counting map* w_c : G → Ḡ_c, w_c(j) = #{ranks ≤ j used by c} in each axis, where Ḡ_c is the grid on the ranks used by c. It is canonical, a degeneracy in each axis. It takes rectangles of 𝒱_c to rectangles of Ḡ_c and letter-free ones to letter-free or empty-sided ones. So it gives E(Ḡ_c, c) → E_c(G, S), an equivalence by Lemma U1 on both sides, the identity on the letters of c.

   The face that cuts is then the strictly natural span
   E(G_t, S_t) → ∏_c E_c(G_t, S_t) ← ∏_c E(Ḡ_{c,t}, c),
   whose second leg is an equivalence.

> **Lemma U2 (the identities).** In Δ^m, on the nose:
> 1. w_{c,t−1} ∘ α_t^v = ᾱ_t^v ∘ w_{c,t}, where ᾱ_t is the step of the compressed component;
> 2. w_c^{fine} ∘ γ^v = γ̄^v ∘ w_c^{coarse}, where γ̄ is the induced coarsening of the compressed grids, which is the identity unless γ ties two ranks used by c;
> 3. for nested cuts the counting maps compose. The grid on the ranks used by c′ inside Ḡ_c is the grid on the ranks used by c′ inside G, so cutting a cut gives literally the same compressed grids.

*Proof.* (1) For a vertex j, the left side counts the ranks r used by c at level t − 1 with d_t(r) ≤ j. The right side counts those with d̄_t(r) ≤ w_{c,t}(j). Here d_t takes ranks used by c to ranks used by c, because a component is closed under the steps. For such r, d_t(r) ≤ j exactly when the index of d_t(r) among the ranks used by c is at most the number of those ranks ≤ j. (2) The same count, with the tie map in place of d_t. A tie maps used ranks to used ranks, and is monotone. (3) Counting used ranks is transitive. ∎

So all comparisons (steps, coarsenings, cuts, and their composites in any order) are X of vertex maps, and the identities between them hold in Δ^m. This answers the three failures of the first version:
- (a) no index functor has to commute with Φ: E is a functor of the supported grid, and maps are vertex maps;
- (b) hulls always exist;
- (c) in the example, 𝒱_c for the letter at (1,1) contains the rectangle of the cells (1,1) and (2,1) in both the fine and the coarse grid. The counting maps give the same 1 × 1 grid on both routes, as Lemma U2 (2) says.

*Finite check.* `tools/check_units_and_cuts.py` tests, on random supported strings with m = 2 and up to three ranks per axis:
- that hulls of letter-free rectangles under steps are letter-free;
- Lemma U2 (1) for every component;
- Lemma U2 (2) for every admissible tie, including ties that merge two ranks of a component.

56,805 checks pass.

**From strict spans to a map of simplicial spaces.** For a string x, the cuts at the later levels give one span as above for each level k. Their comparison maps compose literally by Lemma U2 (3), and each wrong-way leg is an equivalence. So x ↦ (the value of x, with all these spans) is a strict functor on the category of strings, coarsenings and simplicial operators, with values in finite diagrams whose wrong-way legs are equivalences. This is a map of simplicial spaces once the equivalences are inverted. Inverting the wrong-way legs of a natural diagram is functorial, since the space of inverses of an equivalence is contractible (descent along an equivalence, as in the analysis §3). This is the sense of the analysis's "flags give compatible diagrams of equivalences".

*In the kernel.* Supported grids, hulls and counting maps are finite data with decidable equalities, and Lemma U2 is an identity of finite maps. E is a finite limit (finite products and pullbacks). The inversion uses only that an equivalence has a contractible space of inverses. Nothing beyond the present rules is used.

**Status.** Written out by this thread, **read twice, holds** (`reviews/rotation-units-and-cuts-second-reading-2026-12-23.md`).

## 6. Items

| Item | Owner |
|---|---|
| A reading of the repairs: Lemma P, Lemma K and the Segal condition of §4, Proposition I for a sequence of classes, Sp(x, y), Span_n(×) | read (see the header) |
| The researchers' answer to the rotation prompt: `-analysis.md` and `-braids.md` | "Check kernel derivations and decidability" |
| The same: `-adjoints.md` | done, holds: `reviews/rotation-adjoints-reading-2026-12-23.md` |
| A reading of the new proof of Proposition H₁ and of "what the kernel needs" in §5.2: done (`reviews/rotation-adjoints-reading-2026-12-23.md` §6); the reader's three additions are checked by this thread and hold, with the envelope stated as in HA Construction 2.2.4.1 | done |
| A reading of §5.3 (G-1, units and cuts in the half turn) | done: `reviews/rotation-units-and-cuts-check-2026-12-23.md` and `reviews/rotation-units-and-cuts-second-reading-2026-12-23.md`; holds |
| Close D33, add its row to `tools/row_dependencies.py` | done |
