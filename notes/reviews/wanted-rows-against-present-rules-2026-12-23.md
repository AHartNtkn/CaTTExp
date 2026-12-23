# The 20 rows that waited for the lax square, read against the present rules

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request (S113). By hand, argument level. The rows are those of `../wanted-results.md` §3.2a. Present rules: the sheet with (lift) and (unit) at an arrow into a limit, called lift→ here; descent as (DESC) and (DESC-maps), or as (universal) and (effective), which is the same strength (`../descent-forms-translation.md`). I = ⟦D¹⟧, and f ; g is f first.*

## 0. Outcome

1. **All 20 rows stand.** Each proof goes through with rules that are on the sheet now. No row needs a further assumption.
2. **No proof has to be rewritten for the new Fib(X).** The proofs use two definitions of a fibration: (α, o, a, t, Inv(α · ρ)), which is still the one on the sheet, and the lifts (α, o, ℓ, c, Inv(P)) of `../fibrations-by-lifts.md`. §1 shows that each gives the other, with the same maps of fibrations. This needs lift→.
3. **One step was missing in several rows at once:** a family over an object with an *inverted* 2-cell. It is Lemma 2 of `../universal-from-descent.md`. I read that lemma and Lemma 1 there, and both hold (§2).
4. Three places give a reason that is not enough. The statements are right, and the right reason is lift→ (§4).

## 1. The two definitions of a fibration agree

> **Proposition.** Let p : E → X. The data (α, o, a, t, i : Inv(α · ρ)) can be built from (α, o, ℓ, c, j : Inv(P)), and conversely, with the same α and o. A map h over X is a map of fibrations for one iff it is for the other.

Both kinds of data are a property of (E, p). So this makes them equivalent. For t = (e, f) write w_t : (e, 1) → (e, f) for the arrow of T E with components 1_e and f and with a unit as 2-cell. It is a term by lift→.

*From lifts to the sheet's form.*
1. ℓ at (e, 1) is an arrow e → α(e, 1) over 1. The arrow 1_e has the property P too, so ℓ_{(e,1)} is invertible. Let a be its inverse. c at (e, 1) is t.
2. Lemma 1 of `../fibrations-from-cells.md` at w_t gives ℓ_{(e,1)} ; α(w_t) ≡ ℓ_t. So the E-component of ρ_t, which is a⁻¹ ; α(w_t), is ℓ_t, and ρ_t is the arrow (ℓ_t, 1) : t → (α t, 1).
3. The same lemma at ρ_t gives ℓ_t ; α(ρ_t) ≡ ℓ_t ; ℓ_{(αt, 1)}. By Inv(P), α(ρ_t) ≡ ℓ_{(αt,1)}, which is invertible by 1. This is i.

*From the sheet's form to lifts.*
1. ℓ_t := a⁻¹ ; α(w_t). Over X it is f, by o and t. This is c.
2. *A map back.* Let (h : e → e″, b, θ : p h ≡ f ; b) be a point of the target of P. Then (h, b) is an arrow t → (e″, 1) of T E with 2-cell θ. Put R(h, b, θ) := α(h, b) ; a.
3. *P R ≡ 1.* ℓ_t ; R(h, b, θ) is a⁻¹ ; α(w_t ; (h, b)) ; a. The arrows w_t ; (h, b) and η(h) of T E have the components h and p h ≡ f ; b, and 2-cells made of units and θ. So they are joined, by (unit) at an arrow, and a⁻¹ ; α(η h) ; a ≡ h. The part over X is b by o, with θ by t.
4. *R P is invertible.* For v : α t → e″, the arrow (ℓ_t ; v, p v) is ρ_t ; η(v). So R(P v) ≡ κ ; v with κ := α(ρ_t) ; a, which is invertible by i.
5. P has the right inverse R, and R P is invertible. So P is invertible. This is j. ∎

*Maps.* On the sheet the comparison is α′(T h(ρ_t)) up to a, and for lifts it is the arrow c_h with ℓ′ ; c_h ≡ ℓ_t ▹ h. T h(ρ_t) is the arrow (h ℓ_t, 1). By Lemma 1, ℓ′ ; α′(T h(ρ_t)) ≡ h(ℓ_t) ; ℓ′_{(hαt,1)}, and a′ cancels the last arrow. So the two comparisons are joined. ∎

Everything is at a generic parameter, so these are terms. The cartesian case is the image under the duality.

*Signatures with transport data.* `../directed-classifier.md` §1 and `../monads-and-fractions.md` §5 put the data of a fibration into a first signature. Either form is legal there: the targets of all entries are E or limits of sorts, which are `lim`. By the proposition the two signatures have the same models and the same morphisms, so the same first structure.

## 2. A family over an inverted 2-cell

*The step.* Where a colimit inverts a family of 2-cells, along V ⊗ ⟦D²⟧ → V ⊗ I, one needs: a fibration over V ⊗ ⟦D²⟧ whose cell between its two transports is invertible is pulled back from V ⊗ I. The older proofs call this "a gluing at ≡", or cite H5 of the homs check, which is about maps only. That (DESC) does not say it directly was found in `c2-present-kernel-check-2026-12-23.md` §2.

*Which rows use it.*
- Theorem 1 of `../product-comparison.md` (P(A, I) ≃ A × I), step 2. So: pseudo squares as two arrows with a cell of type ≡, the adjoint from universal arrows, Fun(C, B) and its arrows, n-categories through P(A, Dⁿ).
- `../directed-classifier.md` §1, step 2, where the law for g inverts 2-cells. So: the classifier, algebras of a monad, BM, the opposite category, families over a truncation.
- The total object as a lax colimit, through (C2).

*Reading of `../universal-from-descent.md` §§1, 2.*
- **Lemma 1 holds.** A map of fibrations out of the glued C is a point f, a map g and a cell g ≡ s ∘ (–)_! f. The last two contract. Lemma 1 of `../descent-and-what-it-gives.md` then applies. It uses that commas and free fibrations are fibrations, which has lift→ behind it, and no inverted 2-cell.
- **Lemma 2 holds.** ⟦D²⟧ is I ⊗ I with the ends of the second I collapsed (`cells-of-structures-second-reading-2026-12-23.md` §4), so G is a pair H₀, H₁ over V ⊗ I with a map h that is invertible at the two ends. On crossing arrows h is composition with the given cell, over the same crossing. So it is an equivalence on homs over pairs of objects, and Corollary 2 of `../wanted-rows-derivations.md` applies to h : H₀ → H₁, since both sides of that test are commas. Every object of H₁ lies over an end, so the core lifts, and (E′) finishes.
- *No circle:* neither lemma uses `product-comparison.md`, (C2) or (COLL′). (Ends) uses (img) and universality over ⊤ ⊔ ⊤.

I read §§1 and 2 only. The rest of that note still needs its reader.

## 3. The rows

"lift→ for" names what the clause is used for. In all rows with "fibr." the use is that comma projections, free fibrations or T of a sort are fibrations.

| Row | lift→ for | Other point checked | Verdict |
|---|---|---|---|
| Yoneda | fibr. | the proof in `yoneda-kan-and-quotients.md` §2 gives "the coherence rule" as the reason that μ η and μ · ρ are invertible. It is lift→ (§4). Newer proof: `fibrations-from-cells.md` §5 | stands |
| Kan extension of families | fibr. | L is given the sheet's data (α, a, Inv(α · ρ)); §1 | stands |
| Colimits of families in the fibres; pointwise Lan | fibr. | Lemma 1 there: R ζ is α(ℓ_u, 1), invertible by §1. (U1)⁻ is (universal)⁻ at ≡ | stands |
| An adjoint from universal arrows | fibr.; squares in K | step 3 uses P(W, I) ≃ W × I for a groupoid W; §2 | stands |
| n-category if the homs are | a k-cell of a hom is a (k+1)-cell, direction kept; fibr. | n = 0 is the definition | stands |
| Pasting diagrams; free categories | homs of a suspension (§4.4 there); fibr. | paths in a graph form a set without lift→ beyond the homs | stands |
| Total object as a lax colimit | (C2), commas of ⟦D²⟧ ⊗ I | (C2) read in `c2-present-kernel-check-2026-12-23.md`; its lemma is §2 | stands |
| The category of the fibres of a family | fibr. | inverted 2-cells, §2; signature with transport data, §1 | stands |
| Monads, algebras, monadicity | through the classifier | *Theorem 3:* H is an initial model with transport data, §1 | stands |
| Limits, colimits, Kan extensions in C | through adjoints and commas | the general pointwise formula has its input now: M is a fibration over B and over C (`fibrations-from-cells.md` §4) | stands, and for every B |
| BM | through the classifier; "lax squares commute" in B′ reads an arrow of Fun(I, B′) as a square | an arrow of Act: (DESC-maps) needs maps that preserve lifts. The fibres are sets, so every map over W ⊗ I does. One sentence to add | stands |
| The opposite category | classifier; Yoneda | arrows of Fun(C, B) are maps C × I → B, §2 | stands |
| Families over a truncation | classifier | Core(Fun(–, –)) is an n-type through "functors into an n-category", homs by lift→ | stands |
| *in part:* equivalence on cells of every dimension | the disks of (cells) are the ⟦Dⁿ⟧ | second reading §4 | stands |
| *in part:* colimits of (∞,k)-categories | ⟦Dʲ⟧ as a collapsed cylinder in P(A, Dʲ) ≃ A × Dʲ | §2 for the case j = 1 | stands |
| *in part:* limits of n-categories; homs lower the level | homs, n ≥ 1 | the rest without it | stands |
| *in part:* lists, trees, coproducts | the last step tests homs | Core of a product is the product of the cores ✓ | stands |
| *in part:* a family over a colimit, piece by piece | an index with cells of dimension ≥ 2 | Lemma S of `descent-finite-colimits.md` cites INIT-lax, an old rule. It is lift→ (§4) | stands |
| *in part:* homs of glued objects | fibr. | encode–decode is unchanged by §1 | stands |
| *in part:* localisations | through the homs and the classifier | products and reflective subcategories do not use it | stands |

## 4. Reasons to correct

| Where | Text | Right reason |
|---|---|---|
| `yoneda-kan-and-quotients.md` §2 | μ η ≅ 1 and Inv(μ · ρ) are "composites of arrows and connection squares, so the coherence rule gives them" | The squares, and that two of them with the same components are joined, are (lift) and (unit) at an arrow |
| `descent-finite-colimits.md` §1, Lemma S | a lax cell between maps A ⊗ ⟦Γ⟧ → Z is one cell for each variable of Γ, by INIT-lax | ⟦Dᵏ⟧ ⊗ I is one cell of dimension k + 1 attached along its boundary, by lift→ |
| `wanted-rows-second-batch.md` §1 | an arrow of Act is an equivariant map "by (DESC) at →" | add: a map over W ⊗ I between families of sets preserves lifts, since the comparison is an arrow of a set |

These are written into the notes with this review.

## 5. Items

| Item | Owner |
|---|---|
| A reading of `universal-from-descent.md` §§3–5 | its author has asked the coordinator for a reader |
| Which form of Fib(X) stands on the sheet | "Settle the kernel mark judgment". By §1 the wanted results do not depend on the choice |
| A reading of §1 of this note | requested from the coordinator |
