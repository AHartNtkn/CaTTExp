# Rows missing from the list of wanted results

*2026-12-23, ledger S106 and E28. Thread "Check the strict inner interchange proof", at the coordinator's request. A proposal to "Verify the repaired inner interchange proof", who owns `wanted-results.md`. Argument level, **unchecked**. The question for each row was whether a user of higher category theory would look for it, and not whether the rules give it.*

"§n" without a file is `wanted-rows-derivations.md`. (U1) is universality for pseudo pushouts, `descent-and-what-it-gives.md` §5.

## Adjunctions

| Result | Example | Answer |
|---|---|---|
| Adjoints are unique; adjunctions compose | | **Yes**, coherence and two triangle laws |
| Mates: pseudo cells L′ f ⇒ g L ↔ pseudo cells f U ⇒ U′ g, compatible with pasting | base change maps | **Yes**, coherence: both ways are pastings with unit and counit, and the round trips contract by the triangle laws. For lax cells there is only a comparison: a round trip meets the naturality square of the cell at the unit, which need not be invertible |
| An adjunction is an equivalence L ↓ D ≃ C ↓ U | | **Yes**, from Yoneda with parameters |
| Right adjoints preserve limits, left adjoints preserve colimits | U(A × B) ≃ UA × UB | **Yes**: Fun(J, –) keeps adjunctions, and the square of constant maps has the mate that compares the limits |
| Limits in an object C of shape J, from a limit cone for each diagram | products in the category of finite sets | **Yes**, §3 at the constant map C → Fun(J, C) |
| Pointwise formula for Kan extensions | (Lan_f d)(b) is the colimit of d over f ↓ b | **Yes** when C has these colimits, §3 with a universal arrow at each b. The Kan extension of *families* is in `yoneda-kan-and-quotients.md` |
| A right adjoint is fully faithful iff the counit is invertible | reflective subcategories | **Yes**, Yoneda |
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
| The total object of a family is the lax colimit of its fibres | the Grothendieck construction | over an arrow and over a groupoid: **Yes**. Over a cellular base (a finite index context Γ): this is (DESC-univ) at *partial* marking. At full marking it is iterated (U1) (U-4). At partial marking the cocone datum of K §7 becomes a lax path on P_v = (B_v ⊗ I) ×_B E, and (C2) enters there, since c_v : E_v ⊗ I → P_v is a localisation. **Missing:** K §7 written at partial marking, owned by "Extend classifiers and fibration colimits". Over a variable base there is no diagram of fibres without a universe. The only reading takes lax cocones to be maps E → B × Z over B that need not preserve transport, and then the statement is the universal property of ×, so a tautology (`gen-from-cells.md` §3 has the same obstruction to presenting a variable base) |
| The object of sections of a family is the lax limit of its fibres | natural transformations as an end | the object: **Yes**, a limit. The comparison with a cone: the same as the row above |

## Families of small things

| Result | Example | Answer |
|---|---|---|
| The category of finite sets; the category of the fibres of a given family | the simplex category | **Yes**, `directed-classifier.md` |
| Functors C → (small sets) are families over C | representations of a group on finite sets | **Yes**, the same, §3 |
| Limits and colimits of such functors are computed at each object | | **Yes** for limits. For colimits: the family has to be closed under them, and then §3 of the first note applies |
| Every functor into small sets is a colimit of representables | | **Yes** in the form "a family with groupoid fibres is a localisation of a comma", `universe-classifiers.md` (d), whose proof must be redone with the present fibrations |

## Localisations

| Result | Example | Answer |
|---|---|---|
| Homs of C[W⁻¹] | zigzags | **Yes**, as an initial model: the free family over C on one element whose transport along W is invertible. Encode–decode with (DESC) at ≡ |
| Homs when W has a reflection L | sheafification, localisation at a prime | **Yes**: Hom(c, U L c′), because C[W⁻¹] ≃ the reflective subcategory, by the two universal properties |
| Calculus of fractions | the derived category | **Yes**, if W acts on fractions by equivalences, `monads-and-fractions.md` §5. Not done: that the Ore conditions give this |
| Localisation commutes with finite products | | **Yes**: – × A has a right adjoint |

## Not proposed

Presentable or compactly generated ω-categories, accessibility, and the adjoint functor theorem with a solution set. They are statements about size, and there are no universes.

## Gaps and owners

| Gap | Owner |
|---|---|
| From T, η, μ with finitely many laws to the Kleisli object; Beck with split simplicial objects | this thread |
| Ore conditions give the hypothesis of Theorem 3 of `monads-and-fractions.md` | this thread |
| Total object as a lax colimit over a general base | "Extend classifiers and fibration colimits", as part of (U) |
