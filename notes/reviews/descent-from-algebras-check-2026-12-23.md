# Check of `descent-from-algebras.md`

*2026-12-23, by "Find unbiased rules for the kernel", at the author's request. By hand, argument level.*

## 0. Verdict

The plan works: transport, base change, composites, the free fibration and directed path induction are derived from the finite definition, and descent is the one thing to add. Three statements have to change first.

| # | Point | Verdict |
|---|---|---|
| **D1** | Fib(X), §1 | **one entry is missing.** Without it the context is not a property, for the reason that removed the associativity cell |
| **D2** | Desc^μ at an unlabelled arrow, §3.2 | **wrong.** It must be *any* map over γ f, not a map of fibrations. As stated, R_μ does not land in Desc^μ |
| **D3** | cells between maps of fibrations, §1 and §3.2 | the "equation cell" is data. It has to be a condition, and there is a formula for it |
| §2 | derived rules | right, with one lemma to add (αTα ≡ αμ, §2 here) and three smaller points |
| §3.2 | "adds no former" | overstated: at k = 0 the row produces an object, so glue is a new former |
| §4 | soundness | right at μ = all by citation. At partial μ the argument in the note fails with D2, and works after the repair |

## 1. D1: a must lie over X

The note says that p ∘ a is joined to o ∘ η automatically. It is not.

*Example.* Let X be the groupoid with one object and group ℤ, E := X, p := 1. Then o makes α the map cod, up to a unique isomorphism. What is left of a is an automorphism of 1_X, and there are ℤ many. No isomorphism of structures joins them, because one over X must respect o. So **Fib(X) has ℤ many structures on the identity map**, and gluing fails as before.

*Repair.* One more entry:
```
t : p ∘ a ≡ o ∘ η        (two cells p ∘ α ∘ η ≡ p)
```
With t, (α, o) is a map over X and (a, t) is a cell over X. Then (α, o, a, t) is a point of a contractible space when i holds (§3 of `cocart-as-comma-algebras-check-2026-12-23.md`). *That review says "over X" and does not spell out o and t. My omission.*

t is also needed to write ρ: it contains T(a), and T acts on cells over X only.

The data (h, s, j) of a map are right: j is a condition, and s belongs to the map.

## 2. The derivations

**A lemma to add: αTα ≡ αμ follows from (α, o, a, t, i).** §2.5 uses it, since h = α ∘ T(e) is a map of fibrations only if α is one.
- Let m : αμ ⇒ αTα be α applied to the cell (ℓ_f, 1, 1) : (e, g f) → (f_!e, g), and n : αTα ⇒ αμ (up to a) be α applied to (α(1, g, 1), 1, 1) : (f_!e, g) → ((g f)_!e, 1).
- n ∘ m is α·ρ at μ, so it is invertible by i.
- m ∘ n is determined by its composite with the two lifts, by uniqueness (§2.2) over the base T T E. That composite is the one of an invertible cell. So m ∘ n is invertible too, and m is.

The note's reason in §2.5, "its comparison is α · ρ at T(e)", is not right. The comparison at (f, g) is n at (e, f, g). By the lemma it is invertible.

| Item | Verdict |
|---|---|
| §2.1 free fibration | right. ρ for T Y is sent by μ to a composite of the connection with a degenerate arrow, which is a coherence |
| §2.2 tr_c, λ_c, existence | right. For a family W, the triple (u, h, 1) needs the square with sides c, h, u's base and 1. It comes from the triangle D¹ ⊗ D¹ → [2] |
| §2.2 uniqueness, higher k | right, and easier than written. v ↦ v λ_c and u ↦ a α(u, h, 1) are given on families, so they act on k-cells over a fixed h. One composite is the identity up to a. The other is composition with θ = a α(ρ), invertible by i. The cartesian clause is not needed |
| §2.3 base change | right. t_f is t whiskered |
| §2.4 composites | right. The sketched step: the naturality cell of the lift λ at ρ_q lies over an identity. It is a cartesian lift of an identity, so it is invertible, by i_q. Then α_{qp}·ρ_{qp} is α_p·ρ_p up to invertible cells |
| §2.5 DJ-sec_L | right, with the lemma |
| §2.5 DJ-uni_L, existence | right |
| §2.5 DJ-uni_L, uniqueness | **only among cells of Fib.** For an arbitrary lax cell σ : h ⇒ h′ over C, the interchange of σ with ρ is a directed cell, so σ need not be α ∘ T(σι). The condition is D3's. This is the known failure of DJ-uni among all lax cells |

## 3. D3: cells between maps

"θ comes with an equation cell" is again free data. The condition can be stated with no new notion:

> A k-cell of Fib(X) between maps E → E′ is a map of fibrations E → E′^{Dᵏ}. Here E′^{Dᵏ} := X ×_{[⟦Dᵏ⟧, X]} [⟦Dᵏ⟧, E′], with α applied pointwise.

So the condition is Inv of the same canonical comparison j. For θ itself, it says that the interchange of θ with the lifts is invertible. This is Gepner–Heine's definition of the cells of Fun^{oplax,cocart} (2607.18418, Notation 5.1.12 to Remark 5.1.16). It replaces CC.

*And "the cylinder construction applied to the telescope" is something else.* It would give a directed cell on the entry α, and data on o, a, t and i. The definition should be the explicit one: maps (h, s, j), and cells as above.

## 4. D2: Desc^μ at a partial labelling

**The claim** in §3.2 is that an arrow f : x → y of Γ gets a map of fibrations E_x → E_y over γ f, labelled or not. For an unlabelled f this is wrong.

*Why.* The cocone cell at f is lax, γ(x) ⊗ D¹ → S. For a fibration E over S, R_μ gives the transport tr along this cell. At an arrow g of γ(x), the lax square of S gives a cell g_! ∘ tr ⇒ tr ∘ g_!. This is the canonical comparison c of tr, in the right direction, and **it is not invertible in general**.

*Example.* Let Γ = (f : x → y), unlabelled, with γ x = γ y = ⟦D¹⟧ and γ f = 1. Then S = ⟦D¹⟧ ⊗ ⟦D¹⟧, the square with a directed filler φ. Take the fibration over S with fibre ⊤ at three corners and ⟦D¹⟧ at the last. The two ways around are the points 0 and 1 of ⟦D¹⟧, and φ goes to the arrow 0 → 1. Its restriction is a map E_x → E_y over ⟦D¹⟧ whose comparison is that arrow. So j fails, **R_μ is not defined, and glue would miss this fibration.**

*Repair.* At an unlabelled f, the entry is a map h with s, over γ f, and no j. At a labelled f, Inv of E_x → (γ f)*E_y, which implies j. This is what the old spec had: "any maps over unmarked arrows, pullback squares over marked ones". For higher variables it had a map out of B_v ×_{γ(x)} E_x with B_v = γ(x) ⊗ D^{d−1}, and at a labelled v an Inv of the comparison with transport. The comparison is now a term, by §2.2. The note departs from this at d ≥ 2 in two ways:
- it does not say what a label does;
- it takes "cells between maps of fibrations over the cells of γ". Read as cells E_x ⊗ D^{d−1} → E_y, this is the Gray cylinder, which the old spec records as unsound at d ≥ 2 (§9.2, the domain B_v ×_{γ(x)} E_x). It also needs one invertible cell on the whole boundary, not one per face (`desc-by-construction-check-2026-12-22.md`, F1 and F2).

So the old Definition of Desc^μ should be restored word for word, with the transport of §2.2 in κ_v and without the fibration types.

*For k ≥ 1 it is the other way round.* A map of descent data must commute with the E_f up to an *invertible* cell, also at unlabelled f. If θ_x : E_x → E′_x are the restrictions of a map of fibrations over S, they commute with transport. This is where the old counterexample (`dj-over-l.md` §11.4) applies: Gray comparisons at unlabelled arrows make the rule false. So §4's sentence "that counterexample does not apply" mixes up two things: the maps E_f that belong to one datum, which are arbitrary, and the maps between two data, which are strict along f. Again the invertible cell must be the canonical one.

*Soundness after the repair.* Lax natural transformations F_x ⇒ F_y γ f correspond to all maps over γ f, and pseudo-natural ones to maps of fibrations. The old spec had a checked citation for the object level (Loubaton, arXiv:2406.05425, Thm 4.1.4.2 with Cor. 4.1.3.30, `reviews/desc0-unmarked-check-2026-12-23.md`), and Gepner–Heine 2608.02592, Cor. 1.8.4, for maps and cells. I did not re-read these two.

*A citation to correct.* §4 cites Gepner–Heine 2607.18418 for straightening. That paper announces it for a sequel (its §1.7). Use 2608.02592.

## 5. Is the row the smallest addition?

- *It is a new former.* In the other rows of (LIFT) a lift is a map or a cell. Here the lift at k = 0 contains an object, glue(θ) : ⋆. That is the same step as BREP's, and unavoidable, but "adds no former" should go.
- *R_μ as a (LIFT) row* is fine for k ≥ 1 once maps and cells of Fib are defined as in §3.
- *Can partial μ be derived?* A lax colimit is a fully labelled colimit of one-arrow pieces over the cylinders γ(x) ⊗ D^{d−1} (old spec §9.2, "by construction"). So descent at μ = all gives the partial case, provided that Fib(B ⊗ ⟦D¹⟧) is known: two fibrations over B and any map over B between them. So the partial case reduces to **one instance**, the cylinder. Whether that instance is derivable, with the collage as total space, I have not decided. If it is, the row is needed for full labellings only, and the difficulties of §4 leave the kernel.

## 6. Open

| Item | Owner |
|---|---|
| Write in D1–D3, the lemma, the label at d ≥ 2, and the citation | the author, "Settle the kernel mark judgment" |
| Is Fib(B ⊗ ⟦D¹⟧) derivable from descent at μ = all | the same, as the next question on "smallest" |
| A reading of §§1–4 here: the lemma and D3 are my own arguments | requested from the coordinator |
