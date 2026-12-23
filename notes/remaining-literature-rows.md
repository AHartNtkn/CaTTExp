# The literature rows that were unknown and had no owner

*2026-12-23, ledger S125. "List wanted results from the literature", at the coordinator's request. By hand, argument level. **§1 and §5 are read** (`reviews/remaining-literature-rows-check-1-and-5-2026-12-23.md`): Theorem 1 and Corollary 2 hold, Proposition 5 holds with a repair to its step 4 (P-1, P-2), and Theorem 6 with two steps to write in (K-1, K-2). **The rest is read** (`reviews/remaining-literature-rows-check-2026-12-23.md`), with L-1 to L-10 written in. The rows are those of `wanted-results-literature-compared.md`. Not here: E11, E14, E15, E22, D34, H3 and K-theory of Waldhausen categories ("Check the strict inner interchange proof"), and D32, D33 above n = 1 and homs that are ω-categories ("Extend classifiers and fibration colimits").*

## 0. Outcome

| Row | What was unknown | Now |
|---|---|---|
| A6, J4 | the general adjoint functor theorem for (∞,1)-categories | **derived**, §1 |
| A20 | normalisation for the free cartesian closed category | **derived** for signatures with sets of types and constants, §2 |
| D2 | composition of lax functors | **derived**, §3: for coherent associativity when the middle object is a 2-category (any last target), and for directed associativity with simplicial maps as the definition |
| D5 | finality from marked cones on functors alone | **derived**, §4 |
| D31 | the Karoubi envelope as an object | **derived** at n = 1, and one step up: from complete homs to complete objects at each n, §5 |
| E6 | the centre of an E_n-algebra | **derived**, for algebras given by their deloopings, §6 |
| E12 | ∞-operads and their algebras, multicategories, polycategories | **derived**, as definitions, §7 |
| E16 | a one-object category is an A∞-monoid | **derived** for monoids in groupoids, §7 |
| E18 | categories enriched in an ∞-category V | the definition is **derived**, for any groupoid of objects, §7. Yoneda is left |
| A19, C21, C22 | objects made from chosen arrows | already derived in `objects-from-homs.md` §2. The table was out of date |
| A16, A24, B5, D12, D29, E5, E18, G6 | see §8 | **left**, with the missing step of each |

No new rule. One construction is used twice and may be of use elsewhere: *the homs of an object can be replaced by a reflection of them* (Proposition 5).

## 1. The general adjoint functor theorem (A6, J4)

E is an (∞,1)-category and S a groupoid with a map to Core(E). Call S *weakly initial* if for every e in E there are merely an s in S and an arrow s → e. Let E_S be the full image of S in E, which exists by (img).

> **Theorem 1.** If S is weakly initial, and E has limits of the shapes E_S and (E_S ↓ e) with an end point added, for every e, then E has an initial object: the limit of the inclusion E_S → E.

*Proof.*
1. *Each E_S ↓ e has one component and no higher cells, after inverting its arrows.* Consider the diagram on E_S ↓ e, with an end point added, that sends (s, u) to s and the end point to e. Let ℓ be its limit. S is weakly initial, so there is merely an arrow s₀ → ℓ with s₀ in S. Its composite with the limit cone is a cone from s₀ over the diagram. Read in E_S ↓ e, it is an object (s₀, v) with a natural arrow from it to every object: a transformation from a constant map to the identity of E_S ↓ e. After inverting arrows, the identity of |E_S ↓ e| is constant, so |E_S ↓ e| ≃ ⊤. This is a property, so "merely" is enough.
2. *The limit is initial.* By 1 and Theorem 7 of `literature-rows-written-out.md`, in the dual form, limits over E of any functor agree with limits over E_S of its restriction. The limit of 1_E over E is an initial object: its cone c_e : i → e is natural, so c_e ∘ c_i ≡ c_e for all e. Both c_i and 1_i are maps i → i with the same composites with the cone, so c_i ≡ 1_i. For u : i → e naturality gives u ≡ u ∘ c_i ≡ c_e, and these cells are the naturality cells, so Hom(i, e) ≃ ⊤ for each e. ∎

> **Corollary 2.** Let U : D → C be a functor of (∞,1)-categories, and for each c in Core(C) let a weakly initial family S_c of c ↓ U be given. If D has the limits of the shapes in Theorem 1 for E := c ↓ U, and U keeps them, then U has a left adjoint.

*Proof.* Limits in c ↓ U are made from those of D. So each c ↓ U has an initial object, with c a parameter in a groupoid. Then use the row "adjoint from universal arrows". ∎

The converse is immediate: a left adjoint gives an initial object of each c ↓ U, which is a weakly initial family with one member (L-1).

The proof avoids Whitehead's theorem, which the kernel does not have in this generality (F11). The usual proof fills spheres one dimension after another. Here one limit does it for all dimensions. The shapes are given objects, so no quantifier over all small shapes is needed. In the literature: H. K. Nguyen, G. Raptis, C. Schrade, [*Adjoint functor theorems for ∞-categories*](https://arxiv.org/abs/1803.01664).

## 2. Normalisation for the free cartesian closed category (A20)

The signature is a set T₀ of base types and a set of constants with types in the free algebra T on T₀ with ⊤, ×, →.

*The usual proof by logical predicates does not go through as it stands.* It defines a family by recursion on types, with P(σ → τ) made from P(σ) in the source. That is a step of changing variance, for which the rule (REC-core) was sketched and not adopted (S64 (b)).

> **Theorem 3.** The free cartesian closed category on the signature has as arrows Γ → τ the β-normal η-long terms. In particular its homs are sets, and equality of arrows is decidable if it is for T₀ and the constants.

*Proof.*
1. T and the terms Nf(Γ, τ) and Ne(Γ, τ), normal and neutral, are sets, given by first structures with constructors for each case.
2. *Hereditary substitution.* Nf(Γ, σ) × Nf(Γ.σ, τ) → Nf(Γ, τ) is defined by recursion on σ and then on the second term. When a variable of type σ₁ → σ₂ is replaced in head position, the application is reduced by a substitution at the smaller type σ₁. The values are functions between fixed sets, so this is a recursion into a set, and no family is defined by recursion. *The motive at σ has two parts* (L-2): substitution of a term of type σ, and application of a normal term of type σ to a spine. The second at σ₁ → σ₂ uses the first at σ₁ and the second at σ₂, so the recursion is structural.
3. The laws of substitution are proved by the same double induction. They are equations in sets.
4. So the sets Nf are the homs of a 1-category, by Theorem 6 of `literature-rows-written-out.md`. It has products and exponentials, by the shape of long normal terms.
5. *It is the free one.* Let F be the free one as a first structure. Recursion gives F → N, to the category N of normal terms. Reading a normal term as an arrow of F gives N → F, a functor because hereditary substitution is composition in F, by the β and η laws. The composite on F is a map of structures, so it is the identity. The composite on N is the identity by induction on normal terms. ∎

*The objects.* Every object of the kernel is complete, so isomorphic types such as σ × τ and τ × σ are joined in F and in N. The theorem is about the free cartesian closed category up to equivalence, and T → Core(N) is merely surjective (L-3).

*Limits of this.* The free (∞,1)-category with finite products and exponentials on the same signature has a map to N. That it is an equivalence is the coherence theorem for this structure. It is not shown here.

## 3. Lax functors compose (D2)

*Coherent associativity.* Let F : (A, K) ⇝ B and G : (B, L) ⇝ C be lax functors, B a 2-category, C any object, and suppose that u_F factors through L. For a 2-category as source, ⟦B, L⟧ₗ has the entry m(α) for the 2-cells α of B.

> **Proposition 4.** There is a map ⟦A, K⟧ₗ → ⟦B, L⟧ₗ that belongs to F alone. Composition with it sends G to G ∘ F. It is associative and unital.

*Proof.* ⟦B, L⟧ₗ is a 2-category. In it take u := u(u_F), m(f) := m(m_F(f)), c := c(m_F f, m_F g) then m(c_F(f, g)), and e := e then m(e_F). The laws are those of F, sent by m, together with those of ⟦B, L⟧ₗ and naturality of c. They are equations between 2-cells of a 2-category, so this is a structure of the signature of (A, K). Hence it is a map, and C plays no part. Both ways of composing three lax functors give the same structure, and maps out of a first structure agree if the structures do. ∎

*Directed associativity.* Let N(B) be the simplicial groupoid with N(B)_k the groupoid of maps O(k+1) → B, for O the family over Δ of `joined-cells-and-orientals.md`. By Theorem 6 there, a normalised lax functor (A, K) → B is a simplicial map N(A, K) → N(B). So for ω-categories as sources one takes simplicial maps N(A) → N(B) as the definition, and these compose. *Corrected (L-5):* for strict 3-categories this is laxer than the normalised oplax functors of A. Gagna, [*On a notion of oplax 3-functor*](https://arxiv.org/abs/2004.14220). These are the simplicial maps that also keep certain simplices with a trivial top cell. That can be added here as a property: those simplices go to ones with an invertible top cell. For strict 3-categories the paper proves that such maps compose. In higher dimensions the list of these simplices is not written out here.

## 4. Finality from functors alone (D5)

Notation of `filtered-colimits-finality-lax-adjoints.md` §2: f : A → B with markings S and T.

> **Corollary to Theorem 5 there.** Suppose that for every functor t : B → Z and every point z of Z, restriction along f is an equivalence from T-marked cones on t with vertex z to S-marked cones on f ; t. Then (f ↓ b)[S⁻¹] → (B ↓ b)[T⁻¹] is an equivalence for every b in Core(B).

*Proof.* Let M be a family over B. Let Z be the object of `directed-classifier.md` for the fibres of M over Core(B) and one more fibre ⊤. M is pulled back along a map t : B → Z. The hom from the point of ⊤ to t(b) is Fun(⊤, M_b) ≃ M_b. So the marked cones on t with this vertex are the marked sections of M. So restriction is an equivalence for each M. The proof of part 3 of that theorem needs only M = L_S(f) and M = L_T(1_B). ∎

So the universe in the usual proof is replaced by a classifier of the fibres of two given families.

## 5. The Karoubi envelope (D31)

> **Proposition 5 (changing the homs).** Let C be an object, and let R be a reflection given by a datum of a first signature: for families over C there is a first map E → R_C(E) to a family whose fibres carry the datum, and if Z carries the datum so does Fun(A, Z) for every A. Then there is a map q : C → C_R that hits every object, with Hom_{C_R}(q x, q y) ≃ R(Hom_C(x, y)), and q is the unit of R on homs.

*Proof.*
1. *R is computed fibre by fibre.* For Z with the datum and c in Core(C), let Z^c be the family over C with fibre Fun(Hom_C(y, c), Z) at y. It is covariant in y. Its fibres have the datum. Maps of families E → Z^c are the maps E_c → Z. So maps R_C(E)_c → Z are the maps E_c → Z.
2. Put F(x, –) := R_C(Hom_C(x, –)) for x in Core(C). Let B be the classifier of all these fibres, F(x, y) over Core(C) × Core(C). F(x, –) is a point of Fun(C, B).
3. Arrows F(x, –) → F(x′, –) of Fun(C, B) are the maps of families. The target has the datum, so they are the maps Hom_C(x, –) → F(x′, –), that is the points of F(x′, x) ≃ R(Hom_C(x′, x)). The same holds for higher cells.
4. Let C_R be the opposite of the full image of Core(C) in Fun(C, B). To give q as a functor, take the family over C (first variable, contravariant) and C (second) that R makes from the hom family, in the same way. ∎

*The step "opposite"* is for the first dimension only, which the kernel has (list, row D29).

> **Theorem 6.** Let C be an (∞,1)-category. There is C → Kar(C), fully faithful, in which every object is a retract of one of C and all coherent idempotents split. Functors from C to a category in which they split extend uniquely.

*Proof.* Let K be the groupoid of coherent idempotents of C, the maps ⟦Idem⟧ → C, with x and e its object and arrow. For such an idempotent let F_e be the colimit of the sequence Hom(x, –) → Hom(x, –) → … along e, a family over C. It is the splitting of e on Hom(x, –), and its fibres are sequential colimits of the homs. Let B classify the fibres of all F_e, and let Kar(C)ᵒᵖ be the full image of K in Fun(C, B). For the identities F_e is Hom(x, –), so C → Kar(C) is fully faithful by the Yoneda lemma. F_e is a retract of Hom(x, –). An idempotent on a retract of x is one on x, so it splits. The universal property: a functor G : C → D into a category with split idempotents is extended by its right Kan extension along the inclusion. The slices are those of a retract of a representable, so the limit is the splitting of G(e), and exists. ∎

**Condensations.** For an n-category C whose homs are already complete, take K to be the groupoid of condensation monads (x, e, …), a finite signature for fixed n, and F_e the family of e-modules in Hom(x, –). Maps F_e → F_{e′} are the bimodules, which are the arrows of the envelope of D. Gaiotto and T. Johnson-Freyd, [*Condensations in higher categories*](https://arxiv.org/abs/1905.09566). So the full image is the envelope. The homs are made complete first by Proposition 5, with R the envelope one dimension lower. *Not checked:* that this R satisfies the hypothesis on Fun(A, Z) for n ≥ 2, and that maps F_e → F_{e′} are bimodules in every dimension. So D31 is done for n = 1 and reduced to these two points for n ≥ 2.

## 6. The centre of an E_n-algebra (E6)

Let an E_n-monoid be given as A ≃ Ωⁿ(𝔅, b), for a pointed object 𝔅 with one object and one cell in each dimension below n. That is the definition in `filtered-colimits-finality-lax-adjoints.md` §4. Let B be the classifier of the one family 𝔅 → ⊤, with its point j. So Hom_B(j, j) ≃ Fun(𝔅, 𝔅).

> **Theorem 7.** Z(A) := Ωⁿ⁺¹(B, j) ≃ Ωⁿ(Fun(𝔅, 𝔅), 1) is an E_{n+1}-monoid with a map to A. Maps W → Z(A) of E_n-monoids, for W ≃ Ωⁿ(𝔚, w) of the same kind, are the maps 𝔚 × 𝔅 → 𝔅 that are the identity at w: the actions of W on A.

*Proof.* It is an (n+1)-fold loop object by definition. The pointed object with one k-cell for each k ≤ n that belongs to it is the sub-object of B on j and the k-cells that are merely identities, by Theorem A_k of `objects-from-homs.md` §1.4 (L-7). The map to A is evaluation at b. A pointed map 𝔚 → (Fun(𝔅, 𝔅), 1) is by currying a map 𝔚 × 𝔅 → 𝔅 with a cell of type ≡ to the identity at w. A pointed map out of 𝔚 lands in the part of the target with one cell below dimension n, so these are the maps of E_n-monoids. ∎

*Checks.* n = 1, A a monoid in sets: the endomorphisms of the identity functor of the one-object category, which is the centre. For a monoidal category V, so n = 1 with values in categories: half braidings, which is the Drinfeld centre, with its braiding from the second loop.

## 7. Definitions that were called unknown (E12, E16, E18)

- **∞-operads (E12).** Finite sets form an object Fin, by `directed-classifier.md` with K = ℕ, and Fin_* is the full image of the pointed sets ⊤ ⊔ n in ⊤ ↓ Fin. An ∞-operad in the sense of Lurie is a map O → Fin_* of (∞,1)-categories with lifts of the inert arrows that are cocartesian, such that O over n is the n-th power of O over 1, and the same for homs. The lifts are a structure that is unique, and the other conditions are invertibility of maps over ℕ. Algebras in D are the maps of operads O → D. So each notion is a datum in the kernel's sense. Which operads can be built by hand is a different question, and for E_n it is row E14. *Multicategories and polycategories* with a set S of colours are families of sets over List(S) × S and List(S) × List(S) with units, composition and equations: a finite context (L-8).
- **A∞-monoids (E16).** A monoid in groupoids is a family X over the opposite of Δ with X₀ ≃ ⊤ and the Segal condition. Theorem B of `objects-from-homs.md` gives a category R with one object up to equivalence and Hom_R(j, j) ≃ X₁. In the other direction take chains in a category with a chosen point. The two are inverse, by that theorem and since chains in R on the chosen object are powers of X₁. So the two notions agree in groupoids, for categories with a chosen object that every object is merely equivalent to. *Modules* are families of groupoids over R, covariant on the left and contravariant on the right, and N ⊗ M is the total object of N ×_R M with its arrows inverted (L-9). It is not compared with the bar construction. For values in another category V they are the case S = ⊤ of the next item.
- **Enriched categories (E18).** *(Restated, L-10.)* Let the monoidal (∞,1)-category V be given as a covariant family V^⊗ over Δᵒᵖ with the Segal condition, and let S be any groupoid. Let Δᵒᵖ_S be the family over Δᵒᵖ with fibre S^{n+1} at [n]. A V-category with objects S is a map Δᵒᵖ_S → V^⊗ over Δᵒᵖ that sends lifts of inert arrows to lifts. A V-functor over s : S → S′ is a cell over Δᵒᵖ from C to D restricted along s. This is the definition of Gepner and Haugseng ([arXiv:1312.3178](https://arxiv.org/abs/1312.3178)). *Short form for a 1-truncated S:* a lax functor with coherent associativity from the indiscrete category on S, that is a map ⟦⊤, S⟧ₗ → 𝕍, with 𝕍 the object with one point and hom V. By Theorem 8 of `joined-cells-and-orientals.md` the homs of ⟦⊤, S⟧ₗ are then the categories of lists. For larger S it is not the right notion, since ⟦⊤, S⟧ₗ is a 2-category and forgets the higher cells of S. *Left:* the enriched Yoneda lemma, §8.

## 8. What stops the others

| Row | The missing step | How I judge it |
|---|---|---|
| A16, small object argument in a given category for sources that are not small for sequences | Iteration along a longer order. The colimits taken at each stage are in the given category C, and there one needs C to have colimits over the trees that index the stages, naturally in the tree | Not tried further. No row on the first list uses it |
| A24, Dold–Kan for a stable category | That a diagram on the ordinals up to n is one on the ordinals below n with a map from a finite colimit, for all n at once. The proof in Lurie, *Higher Algebra* 1.2.4, is an induction on n with Kan extensions, all of which exist here. It is the cofibre of a cube of any internal dimension that has to be written | Looks derivable. It is work, and not an obstacle |
| B5, the homs of the free adjunction | For the free adjunction *as a 2-category* the homs can be computed as in Theorem 8 of `joined-cells-and-orientals.md`. That the free adjunction without truncation is already a 2-category is the theorem of Riehl and Verity ([arXiv:1310.8279](https://arxiv.org/abs/1310.8279)). It needs that a family with a coherent monad action is given by finitely many data | Open here. Uniqueness of the extension, which is what is used, is derived |
| D12, the join is associative | Both sides are quotients of A ⊗ I ⊗ B ⊗ I ⊗ C, by different faces: one forgets B on the face s = 0, and the other forgets B on r = 1. A map between the two quotients is needed that is natural in B in an inner place. For A = B = ⊤ the connection gives it | Open. Repeated cones, the case used for the orientals, do not need it |
| D29, opposites in dimension k ≥ 2 as objects | The object with the opposite homs. Its homs are not a reflection of the given ones, so Proposition 5 does not apply, and no family over C has them as fibres with the right variance | It is an instance of the open case of homs that are ω-categories (`objects-from-homs.md` §4) |
| E5, stabilisation for n-categories | From a k-fold monoidal n-category with k ≥ n + 2 to its next delooping: an object with one point and a given ω-category as its hom | The same instance |
| E18, the enriched Yoneda lemma | V-valued presheaves as an object. For V with colimits they are modules over the lax functor, and the lemma is that the free module on a point is the hom | Open. The first thing to try is modules as transformations into 𝕍, with the lemma as encode–decode |
| G6, every continuous function is represented | For f : A^ℕ → B^ℕ continuous in the pointwise sense, a well-founded tree of questions. That is bar induction. It holds in the reference model, where the groupoids are the classical ones. The kernel has neither excluded middle nor dependent choice | No derivation is to be expected from the present rules. With "continuous" defined by such trees it is true by definition |

## 9. Open items

| Item | Owner |
|---|---|
| Writing in P-1, P-2, K-1, K-2 of the reading of §§1 and 5 | "List wanted results from the literature" |
| A24, B5, D12, E18 (Yoneda), the two points of §5 for n ≥ 2 | "List wanted results from the literature" |
| *Low priority:* that the two definitions of §7 (E18) agree for a 1-truncated S; the bar construction (E16) | "List wanted results from the literature" |
| D29, E5 | with homs that are ω-categories: "Extend classifiers and fibration colimits" |
| A16 for long iterations, G6 | no work planned: no consumer for the first, and not expected to be derivable for the second |
