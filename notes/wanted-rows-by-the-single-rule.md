# The wanted results that use descent, against the single rule

*2026-12-23, ledger S115. "Verify the repaired inner interchange proof", at the coordinator's request. By hand, from the proofs cited in `wanted-results.md` and their lemmas. Argument level, **read, holds** (`reviews/wanted-rows-by-the-single-rule-check-2026-12-23.md`; its points S-1 to S-3 are written in). The rule is (effective) for cocartesian families, at ≡ and at → (`descent-is-effectivity.md`, read).*

## 0. Outcome

1. **No row needs more than the rule gives,** together with the other rules of the sheet.
2. **The rows with D≡ and without D→ need only the case ≡** of the rule. This has to be checked, because the general rule for maps at ≡ uses the case → in its proof. In these rows the bases are groupoids or coproducts, and there it is not used (§2).
3. **Three rows and part of a fourth need rules that their entry did not name:** (cells), (img), (prod) and lift→. They come from the derivation of the rule for maps at → (§3). The entries are corrected.
4. **One claim about (prod) has to be weakened** (§4). It was said that functors into an n-category, and the rows that use (prod) as a short way, have proofs by descent without it. With the single rule, in the form the sheet now has, those proofs use (prod) too.

## 1. The derived statements

| Name | Statement | Uses, besides last structures and (eqv) |
|---|---|---|
| E≡, E→ | **the rule** | |
| U≡ | (universal) at ≡, both signs | nothing |
| U→ | E is ((A ⊗ I) ×_A E₀) ⊔_{E₀} E₁, both signs | lift→, U≡ |
| M≡, over a groupoid or a coproduct | maps of families over S are maps on the pieces | U≡ (§2) |
| M≡, in general | the same over any pushout | E≡, E→ over ⊤ |
| M→ | maps of families over A ⊗ I are h₀, h₁ and a cell | E→, E≡, (cells), (img), (prod), lift→ |
| C2 | (A ⊗ I) ×_A G is G ⊗ I with its vertical squares inverted, both signs | M→. (With the glued object of the earlier sheet, L(h), the sign + needed only E→ and U→.) |
| E⁻, M⁻ | the rule and the rule for maps, for cartesian families | E≡, E→, M≡, M→ |
| encode–decode | arrows out of a family of points form the free family | nothing. To use it one needs M for the base |

## 2. The case ≡ alone

*The point.* M≡ in general is `what-could-still-go.md` §2. Its step 2 shows that a map which preserves transport on the pieces preserves it, and it uses the mapping cylinder over I, which is E→ over ⊤.

- **Over a groupoid S** nothing has to be shown. Every map E → S is a fibration and every map over S is a map of fibrations (Lemma G, `wanted-results.md` §3.2a). So M≡ is U≡.
- **Over a coproduct A ⊔ B,** with A, B any objects, the arrows are those of A and those of B. *Proof.* 2 := ⊤ ⊔ ⊤ is a groupoid, and this needs no descent: the inclusion of groupoids has the right adjoint Core, so it sends the coproduct of groupoids |⊤ ⊔ ⊤| to a coproduct of objects. (The same argument covers ℕ and the circle.) A map X ⊗ I → A ⊔ B gives a map X ⊗ I → 2, which is constant along I, so X is X₀ ⊔ X₁ by U≡, and X_j ⊗ I lands in (A ⊔ B)_j. That is A or B, by E≡ over 2. So [I, A ⊔ B] ≃ [I, A] ⊔ [I, B]. ∎ So preserving transport is tested on the pieces, and disjointness of coproducts follows directly.

| Row | Base | Derived statements |
|---|---|---|
| Fully faithful and surjective; a transformation with invertible components; full subcategories | ℕ, for (gen) | E≡, U≡ |
| An adjoint from universal arrows; an object is an n-category if its homs are; limits, colimits and Kan extension into C | ℕ, for the test on objects and homs | E≡, U≡ |
| ℕ, ℤ, Bool are sets; 0 ≠ 1 | 2, ℕ | E≡, U≡ |
| Coproducts are disjoint and stable | 2, then A ⊔ B | E≡, U≡, the coproduct case above |
| Lists and trees, coproducts of n-categories | 2, ℕ, A ⊔ B | the same |
| ΩS¹ ≃ ℤ, free groups; van Kampen for groupoids | the circle, graphs of invertible edges | E≡, M≡ over a groupoid, encode–decode |
| Quotients of sets | the stages X_n and the quotient, all groupoids | the same |
| Families by recursion on ℕ | ℕ | E≡ |
| Finite sets, BAut(F) | the stages, all groupoids | E≡, M≡ over a groupoid, encode–decode |
| Coverings; Freudenthal, πₙ(Sⁿ) | groupoids | E≡, U≡, M≡ over a groupoid |

So these rows hold in every model of the other rules with E≡, also where → fails, such as ∞-groupoids.

## 3. The rows with the case →

| Row | Derived statements | Correction to the entry |
|---|---|---|
| Pasting diagrams; free categories | E→ over the edges P, E≡ at its ends, M→, M≡, encode–decode | none |
| A family over a colimit, piece by piece | E→, E≡, M→, M≡; for cells of dimension ≥ 2 also ⟦D²⟧ from lift→ | **cells, img, C1′ added**, for the part about maps |
| Paths in a graph; homs of a suspension, a collage, a lax pushout | as in the first row. Van Kampen for groupoids needs E≡ only | **cells, img, C1′ added** |
| Localisation of a family at a family of arrows | U≡, C2 at the sign −. The one valid route to it is Corollary 3 of `second-variance-from-the-first.md`, which uses M→. The squares at every arrow of the family of parameters are inverted too (`reviews/localisation-of-families-check-2026-12-23.md`, L-1, L-2) | **cells, img, D≡, C1′** in the general case |
| The total object as a lax colimit | U→, U≡, C2, and (COLL′), which uses E⁻ and M⁻ | none |
| Homs of a localisation; fractions | E≡, M≡ in general, and M→ to glue along G ⊗ I → G | **cells, img, C1′ added** |
| The category of the fibres of a family | E→, E≡, M→, M≡, encode–decode. Transport of families along the inverted arrows is E≡ | none |
| Monads, algebras, monadicity | the previous row, (COLL′), and E⁻, M⁻ for contravariant families over D | none |
| BM; the opposite category; families over a truncation | through the category of the fibres; reading C × I as C ⊗ I with inverted squares is (prod) | none |

*A general span at →* is a cylinder glued at its ends, so E→ and then E≡ twice. No row uses more of it.

*No row uses E⁻ directly* but the one on monads. (COLL′) uses it inside the row on total objects. Both signs of U≡ are used, and they are free.

## 4. What this says about (prod)

- M→ uses (prod) through the test of a cell on objects and homs (`descent-is-effectivity.md` Lemma 5, `smallest-type-theory-comparison.md` §3.1 step 2). The older proof avoided it by using descent at both signs.
- *Functors into an n-category.* `wanted-results.md` §3.1, Lemma 3, is a proof without (prod). It uses C2 at the projection X × K → K. The sheet states (effective) with the plain pushout P(h) since PR 3389, and then the proof we have of C2 goes through M→, so through (prod). With L(h), C2 at the sign + came without it.
- *Which form.* What `smallest-type-theory-comparison.md` §3.1 step 2 uses is W × Z ≃ W ⊗ Z with W a groupoid, which is (prod-K) of `one-comparison-principle.md` §3, and not (C1′) for two arbitrary factors. Whether (prod-K) is weaker in a model, such as 𝒬, is not known.
- *The other rows* that use (prod) as a short way can no longer be said to do without it by using descent.
- **For the sheet nothing changes.** (prod) is there for functions of two arguments, and the model 𝒬 shows that it is needed for that. What changes is only how many rows would suffer without it.
- *Not claimed:* that M→ cannot be had without (prod). This is a question about independence only, so I leave it.

## 5. Items

| Item | Owner |
|---|---|
| A reading: §2, the two special cases of M≡, and §3, the added rules | done, `reviews/wanted-rows-by-the-single-rule-check-2026-12-23.md` |
