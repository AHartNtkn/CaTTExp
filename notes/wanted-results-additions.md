# Rows missing from the list of wanted results

*2026-12-23, ledger S106 and E28. Thread "Check the strict inner interchange proof", at the coordinator's request. A proposal to "Verify the repaired inner interchange proof", who owns `wanted-results.md`. Argument level. The question for each row was whether a user of higher category theory would look for it, and not whether the rules give it.*

"§n" without a file is `wanted-rows-derivations.md`. (U1) is universality for pseudo pushouts, `descent-and-what-it-gives.md` §5.

> **Read 2026-12-23 (`reviews/wanted-results-last-rows-check-2026-12-23.md`).** Units and counits have to be pseudo. The pointwise formula for Kan extensions into C is false when the homs of B are not groupoids, and `pointwise-kan-extension.md` has the statement for every B. The statements on limits and on localisations are restated in the form a user applies.

## Adjunctions

| Result | Example | Answer |
|---|---|---|
| Adjoints are unique; adjunctions compose | | **Yes**, for pseudo unit and counit, `standard-results-written-out.md` §2 |
| Mates: pseudo cells L′ f ⇒ g L ↔ pseudo cells f U ⇒ U′ g, compatible with pasting. The mate of an invertible cell need not be invertible: that it is, is the Beck–Chevalley condition | base change maps | **Yes**, coherence: both ways are pastings with unit and counit, and the round trips contract by the triangle laws. For lax cells there is only a comparison: a round trip meets the naturality square of the cell at the unit, which need not be invertible |
| An adjunction is an equivalence L ↓ D ≃ C ↓ U | | **Yes**, `standard-results-written-out.md` §1 |
| Right adjoints preserve limits, left adjoints preserve colimits | U(A × B) ≃ UA × UB | **Yes**, for each limit cone that exists, §A |
| Limits in an object C of shape J, from a limit cone for each diagram | products in the category of finite sets | **Yes**, §B |
| Pointwise formula for Kan extensions | (Lan_f d)(b) is the colimit of d over f ↓ b | **Yes** when the homs of B are groupoids and C has these colimits, §B. With the ordinary colimit **false** in general; with a marked colimit argued for every B, `pointwise-kan-extension.md`. The Kan extension of *families* is in `yoneda-kan-and-quotients.md` |
| A right adjoint is fully faithful iff the counit is invertible | reflective subcategories | **Yes**, `standard-results-written-out.md` §3 |
| An adjunction with all higher coherence | | **Yes**, as one equivalence of families, `monads-and-fractions.md` §6 |

## Monads

| Result | Example | Answer |
|---|---|---|
| The object of algebras, and its free–forgetful adjunction | monoids | the object: on the list. The adjunction: **Yes** for a monad given with the coherence that its definition states |
| The Kleisli object as the free algebras | free monoids and their maps | **Yes**: it is the full image of the free-algebra map, by (img) |
| A monad with all higher coherence, and its algebras | | **Yes**, given by its Kleisli object, `monads-and-fractions.md` §§1, 3 |
| Monadicity (Beck) | groups over sets | **Yes**, with the colimits indexed by algebras, `monads-and-fractions.md` §4. Not done: the form with split simplicial objects |

## Lax limits and colimits

| Result | Example | Answer |
|---|---|---|
| Lax, oplax and marked limits and colimits, with their universal property | commas, collages, inserters | **Yes**, by the rule for limits and the initial models |
| Homs of a collage, or of a lax pushout | the join of two categories | **Yes**: encode–decode with (DESC) at → |
| The total object of a family is the lax colimit of its fibres | the Grothendieck construction | over an arrow and over a groupoid: **Yes**. Over a cellular base (a finite index context Γ, any marking): **yes, as a localisation**, by (U-lax) of `universality-new-kernel.md` §5. The total object is the Gray lax colimit with the mixed cells N inverted, which are the cells that (C2) names; this uses (C2). Plain invertibility is false at partial marking (F₀ ⊗ I versus F₀ × I). Over a variable base, without a universe, the statement is the universal property of B × Z, a tautology |
| The object of sections of a family is the lax limit of its fibres | natural transformations as an end | the object: **Yes**, a limit. The comparison with a cone: the same as the row above |

## Families of small things

| Result | Example | Answer |
|---|---|---|
| The category of finite sets; the category of the fibres of a given family | the simplex category | **Yes**, `directed-classifier.md`; for the simplex category take the (∞,1)-core |
| Functors C → (small sets) are families over C | representations of a group on finite sets | **Yes**, the same, §3 |
| Limits and colimits of such functors are computed at each object | | **Yes** for limits. For colimits: the family has to be closed under them, and then §3 of the first note applies |
| Every functor into small sets is a colimit of representables | | **Yes** in the form "a family with groupoid fibres is a localisation of a comma", `standard-results-written-out.md` §8 |

## Localisations

| Result | Example | Answer |
|---|---|---|
| Homs of C[W⁻¹] | zigzags | **Yes**: they are the free family over C on one element among the families whose transport along W is invertible, `standard-results-written-out.md` §7 |
| Homs when W has a reflection L | sheafification, localisation at a prime | **Yes**: Hom(c, U L c′), with the conditions of §C |
| Calculus of fractions | the derived category | **Yes**, if W acts on fractions by equivalences, `monads-and-fractions.md` §5. For 1-categories the Ore conditions give this |
| Localisation commutes with finite products | | **Yes**, if both families contain the identities, §C |

## Statements and proofs

*Corrected after `reviews/wanted-results-last-rows-check-2026-12-23.md`, where the proofs are in full.*

### A. Adjunctions

> **Definition.** An adjunction is L : C → D, U : D → C, **pseudo** cells η : 1 → U L and ε : L U → 1, and cells of type ≡ for the two triangle laws.

*Why pseudo.* An arrow between maps is a lax transformation. That adjoints are unique, and that adjunctions compose, exchanges ε with η, and this uses the square of ε at an arrow of η. For a lax ε that square has only a direction.

> **Limits.** Let L ⊣ U and let λ : Δ l → X be a limit cone in D. Then U λ is a limit cone in C. No other limits need to exist.

*Proof.* C ↓ U l ≃ L ↓ l ≃ (Δ L) ↓ X = (L_J Δ) ↓ X ≃ Δ ↓ (U_J X) over C. The second step is that λ is a limit cone, pulled back along L, and the last is the adjunction L_J ⊣ U_J on Fun(J, –). The composite is composition with U λ. ∎

### B. Limits and Kan extensions in an object

> **Limits.** Let l : Core(Fun(J, C)) → C and let λ : Δ l → ι be a limit cone over Core(Fun(J, C)). Then there is lim : Fun(J, C) → C, right adjoint to Δ, with these values.

*Proof.* The dual of `wanted-rows-derivations.md` §3 at Δ; `standard-results-written-out.md` §5. ∎ So a user gives one construction, for a variable diagram.

> **Kan extension.** Let the homs of B be groupoids, f : A → B, d : A → C. Let L₀ : Core(B) → C, with a cocone over Core(B) that makes L₀(b) the colimit of d over f ↓ b. Then there are L : B → C with these values and a pseudo cell d → L f, such that pseudo transformations L → e are pseudo transformations d → e f, for every e : B → C.

*Proof.* In the review, §4. The object K of all triples (b, c, cocone under d on f ↓ b) is a last structure, since f ↓ B → B is a fibration. L₀ gives Core(B) → K, and P is its full image. Theorem 1 of `wanted-rows-derivations.md` extends the universal property from Core(P) to P, and Corollary 2 there gives P ≃ B. ∎

*Read again by "Verify the repaired inner interchange proof":* the five steps hold.

*For general B the formula is false.* Let B be the free 2-cell with objects x and y, A = ⊤, f = x and d = c. Then f ↓ y is ⟦D¹⟧, and the colimit of the constant diagram is c. So the formula gives the constant functor c, and transformations from it to e are only those arrows c → e(x) whose two composites to e(y) agree. The right value at y is the tensor of c with ⟦D¹⟧.

*General form, for every B: `pointwise-kan-extension.md`* (read; its input, that the family of cocones is a fibration over B and over C, is `fibrations-from-cells.md` §4). Mark the arrows of f ↓ b that are cartesian over A, that is, whose 2-cell is invertible. L₀(b) is the marked colimit of d over f ↓ b, lax along the other arrows. In the example this is the tensor. When the homs of B are groupoids every arrow is marked, and it is the statement above. In place of step 1, the family of marked cocones is a last structure over B × C, because the cartesian arrows of f ↓ B form a fibration over B, and a family that is representable at each object of B is represented by a functor.

### C. Localisations

> **At a reflective subcategory.** Let L ⊣ U with U : D → C fully faithful. Let W be a family of arrows of C such that L inverts W, and every unit η_c is inverted in C[W⁻¹], for example because it is in W. Then C[W⁻¹] ≃ D and Hom_{C[W⁻¹]}(c, c′) ≃ Hom_C(c, U L c′).

*Proof.* Let γ : C → C[W⁻¹], and L ≡ L̄ γ. Then L̄ γ U ≡ L U ≡ 1. The pseudo cell γ η : γ → γ U L̄ γ is invertible, so 1 ≡ γ U L̄ by the universal property. ∎ If the units are inverted object by object, that γ η is invertible is Proposition 2 of `wanted-results.md`, which uses (gen).

> **Products.** If W and W′ contain the identities, then C[W⁻¹] × C′[W′⁻¹] ≃ (C × C′)[(W × W′)⁻¹].

*Proof.* – × A has a right adjoint, so C[W⁻¹] × A ≃ (C × A)[(W × A)⁻¹]. Use this twice. ∎ Without the identities it is false: for W empty, W × W′ is empty.

## Not proposed

Presentable or compactly generated ω-categories, accessibility, and the adjoint functor theorem with a solution set. They are statements about size, and there are no universes.

## Gaps and owners

| Gap | Owner |
|---|---|
| Pointwise Kan extension along f : A → B when B has directed 2-cells, §B | "Find unbiased rules for the kernel", S114: done, `pointwise-kan-extension.md` with `fibrations-from-cells.md` §4, both read |
