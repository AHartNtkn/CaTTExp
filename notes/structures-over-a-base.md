# Structures over a base: the rules for ⋆, unified

*2026-12-28, ledger S139. Thread "Design a universe of ω-categories". Argument level, **read** (`reviews/structures-over-a-base-check-2026-12-28.md`): it holds, and the citations that the reading asks for are written in. Anthony accepted the typing rules of `structures-over-the-sort-sheet-text.md` and asked for an effort to unify and simplify them. This is one attempt. "Check kernel derivations and decidability" made another, independently: `reviews/universe-rules-simplification-attempt-2026-12-28.md`. They are compared in §10. It is on the sheet (§§6 to 8). f ; g is f first.*

## 0. Result

> **A base is an object over Γ, or ⋆.** With this one definition, the separate section on ⋆ goes. ⋆ gets no carrier rule, no fullness entries, no form of total and no clause of (nat) of its own. Descent stops being an assumption of its own and becomes (lift) into ⋆.

| Accepted text | Now | Where |
|---|---|---|
| carriers over ⋆, beside carriers over an object | one paragraph, over a base B | §1 |
| full in ⋆: d, d′, two equations, "not declared over a family" | full over B: two ordinary entries d and e, shared with Img | §2 |
| the sources K\X with K := El_t, and N ↓ X, X ↓ N over ⋆ | the clause X.N of the sheet, with a base for P. The first is the case N := ⊤ | §3 |
| three forms of a fixed family | two: a leaf, or a structure over a core. A total is a structure | §4 |
| a core is Core(Z), ⊤ or a fibre product of cores | Core(Z) | §4 |
| (nat) also at a cell ≡ between fixed families | (nat) at a covariant expression or a base | §5 |
| cells into ⋆ after the source or before it | after it | §6 |
| (effective), with the table of glued objects | (lift) for cocones, tested on ⋆ | §7 |

## 1. The text

> **Bases.** A *base* B is an object over Γ, or ⋆. A map S⃗ → ⋆ is a *family*, written F : (S⃗ ▸ ⋆), and is notation for F : Fib(S₁ ⊗ … ⊗ Sₙ) (§7). f ; F is the pullback. A cell F → G stands after the source. It is a map of the total objects over S⃗, which need not preserve lifts, and F ≡ G is an equivalence over S⃗.
>
> **Carriers over a base.** In a first signature a carrier may be declared as X : ⋆ over B. This gives p : X → B, and an entry that ends in X is declared *over* a term of B:
> ```
> d : S⃗ → X  over w        w : (S⃗ ▸ B)           stands for  d  and  o_d : d ; p ≡ w
> r : u → v   over ω        ω : w_u → w_v          stands for  r  and  o_r : r ▹ p ≡ ω, moved along the cells o of u and v
> ```
> and the same with ≡. For B = ⋆ the family p is written El, and El_t is t ; El.
>
> **Terms of ⋆.** Over the entries of a signature these are
> ```
> t ; G                  t a term,  G a family over Γ, or the El of a carrier
> U_Y(Ψ) → Core(Z)       Ψ first or last, over Core(Z). In its places stand objects over Γ, and terms of ⋆
> ```
> *Reason:* a morphism preserves El, and so everything built from it. It does not preserve X, so "constantly X" is not a term of ⋆.
>
> **Full.** X is *full over B* if it has the entries
> ```
> d : a → b  over g            for a, b : X  and  g : a ; p → b ; p
> e : d(r ▹ p) ≡ r  over 1     for r : a → b in X
> ```
> In words: every arrow of B between images has a chosen arrow over it, and every arrow of X is the chosen one over its image.
> ```
> Img(g)  :=  μ( X full over L;   j : G → X over g )                       for g : G → L
> U       :=  μ( X full over ⋆;   nat : ⊤ → X over ℕ;   fun : Core(X × X) → X over (a, b) ↦ Hom_⋆(El_a, El_b);
>                                 sum : Core{a : X, c : El_a → X} → X over (a, c) ↦ ⊤ ↓ (c ; El) )
> ```

In X.N the middle object P is a base. In a cone, a cell between terms of a base B is an entry. (lift) for a first signature that is a cocone, that is, with all sources over Γ, may be tested on ⋆ (§7).

## 2. Full

**Generic arrows.** "for a, b : X and g : a ; p → b ; p" is the source X ↓ X := ∀(W; a, b : W → X; g : a ; p → b ; p), a covariant expression. "for r : a → b in X" is the source [⟦D¹⟧, X]. So both entries are entries of the grammar, a cell → and a cell ≡, and both are declared over a cell of B like every other entry. The exception goes.

> **Claim.** For any base, the data (d, o_d, e, o_e) are equivalent to the data (d, d′, c ∘ d ≡ 1, d′ ∘ c ≡ 1) of the sheet.

*Proof.* Let c : [⟦D¹⟧, X] → X ↓ X send r to (ends, r ▹ p). A cell d : a → b on X ↓ X is a map D : X ↓ X → [⟦D¹⟧, X] over X × X. The cell o_d : d ▹ p ≡ g is D ; c ≡ 1 over X × X. The entry e is c ; D ≡ 1 over X × X. The cell o_e says that e ▹ p, moved along o_d, is the identity, that is, e ▹ c is the cell o_d at c. So (D, o_d, e, o_e) is a half adjoint inverse of c. Such data form a proposition: they are unique if c is invertible, and they exist iff it is. (This is the standard argument for half adjoint equivalences, in the hom-groupoids of cells of type ≡.) The same is true of a section with a retraction. ∎

*The free loop.* `structures-over-the-sort.md` §2 warns that "d over g" may not be added to the old entries. That is right: it would repeat c ∘ d ≡ 1. Here it is that equation. Without o_e there would be a free loop, and it is the "over 1" of e that removes it.

So one map d takes the place of d and d′, and Img and U use the same two lines.

## 3. Sources

For P := ⋆, N := ⊤ and n := ⊤, a point of N ↓ X is a point x of X and a map ⊤ → El_x. So ⊤ ↓ X is the total object of El, and a map "c : El_a → Y for a in W" is an entry with source ⊤ ↓ W, over a ; El. So the place El_t beside a carrier is an instance of X.N.

*Sound.* In a last entry one needs that X ↦ N ↓ X preserves colimits over P. For P := ⋆ and x : X → ⋆ the projection N ↓ X → X is a cocartesian fibration: an arrow x → x′ sends n_z → El_x to its composite with transport. X ↓ N → X is a cartesian one. So the total over a colimit is the colimit of the totals, by (universal) and (universal)⁻, both derived. The variance of n plays no part, since N is fixed. Note that x := a ; El is an earlier entry a followed by El. It is not an entry that ends in ⋆. In a first signature these are covariant sources, as already read.

## 4. Terms of ⋆

**The total is a structure.** For F over S := Core(Z) and G over the total of F,
```
∫_F G  =  U( ∀( W over S;  a : W → F over S;  b : ⊤ → a ; G ) )
```
since a cell from the constant family ⊤ to a ; G is a section of G along a. Hom_⋆(A, B) is ∀(W; r : A → B), with A and B constant on W: this is the Hom of the sheet at C := ⋆. So the value of `fun` is a Hom and the value of `sum` is a comma object, both in ⋆.

**A cell of ⋆ in a cone is no new kind of entry.** For F over A and G over A′, with a : W → A and b : W → A′ earlier, a cell r : a ; F → b ; G is a map out of W ×_A F into the total of G over W → A′. Its source is a pullback of W along a fibration, which is (ext) of sheet §11.

**What it costs.** The old form ∫_F G was allowed over a source with arrows. Now `sum` starts from Core{a, c}.
- *For X full over ⋆ nothing is lost.* Let w be a family over any S whose fibres over Core(S) are in X by a map s : Core(S) → X over w. Let P := {s in S, x in X, El_x ≡ w_s}, made of invertible cells. P → S is fully faithful since X is full, and s gives a section over Core(S). By (E′) it is invertible, so w is classified by a map S → X.
- *For X not full* an entry like `sum` is not functorial in c. Every example of `structures-over-the-sort.md` other than U has core sources already. If a result wants the other form, it is one more line in the list of terms of ⋆.

**One head.** ⊤ → Core(⊤) and Core(X) × Core(Y) ← Core(X × Y) are invertible, and so is the map for a fibre product, since Core is a last structure. For a fibre product over a directed K this uses that ι : Core(K) → K is monic. A family over ⊤ whose value is an object over Γ is a leaf. So the check reads one head, Core.

**One grammar.** The places of Ψ hold objects over Γ and terms of ⋆. This is the condition "fixed" of the sheet, with terms of ⋆ allowed. The check is the check of a signature.

## 5. (nat)

The sheet asks that the target of C is a covariant expression. Now: *a covariant expression, or a base.* For an object over Γ this is the present text. For ⋆ the ends of C are terms of ⋆, so C is a cell between two of them, and the restriction "of type ≡" has to stay: w[σ] → w[τ] with other ends would carry a map h covariantly into a contravariant place of w. So the clause reads "or it is ≡ between terms of ⋆". This is not shorter than the accepted text. It only stands in one sentence with the condition on objects.

## 6. One gap

A cell F → G of families was allowed after the whole source or before it. For families at the side ◁ a map of total objects over A is a cell after A. Over a core the two gaps agree, and all values that are not leaves lie over cores. So one gap is enough, and the other is the mirror, with families at ▷.

## 7. Descent is (lift)

Let Δ be a first signature all of whose sources are over Γ. Then a structure of Δ on ⋆ makes sense: a family for each operation and a cell of families for each cell. The rule is
```
(lift)     Δ first,  σ : Δ[A],  A an object, or ⋆ if all sources of Δ are over Γ       ⟹   [σ] : υ → σ
```
For A := ⋆ it gives a family [σ] over μΔ with cells υ_e ; [σ] ≡ σ_e, and for a cell entry the cell that compares transport along υ_r with σ_r.

> **Proposition.** Over the other rules, this and (effective) are equivalent.

*From (lift) to (effective).* At →: Δ is the cylinder A ⊗ I, and σ is F₀, F₁ and any h : E₀ → E₁ over A. Let E be the total object of [σ], with γ₀, γ₁ the two cells at the ends and t its transport along c.
1. By the cell at c, t ≡ γ₀ ; h ; γ₁⁻¹.
2. By (universal) at →, the canonical map P(t) → E over S is invertible. (universal) is derived from last structures and does not use (effective) (`descent-is-effectivity.md` §2).
3. By 1, γ₀ and γ₁ induce an equivalence P(t) ≡ G_→(h) over S. So G_→(h) → S is a fibration, since Fib moves along an equivalence over S.
4. At the ends, E₀ → ι₀\*G_→(h) is the composite of γ₀⁻¹, the restriction of E → P(t), and that of 3. So it is invertible, and the same at 1.

At ≡ the same, with (universal) at ≡ (`universality-from-last-structures.md`).

*From (effective) to (lift).* The two bases are (DESC), with the cell at c from (glue-tr). A general cocone is a finite colimit, which is glued by (DESC) at most twice for each entry (`descent-finite-colimits.md`). ∎

**Is it better?** Judged by the total.
- *Shorter.* The rule on the sheet is one phrase in (lift). The table of G_∼(h), the maps ⟨m₀, p₀, β₀⟩ and so on become a derived statement in §11: *the total object of [σ] is the glued one.*
- *One idea less.* Assumption 11 becomes a sentence of assumption 4: "it also has a morphism to ⋆, if its entries start from fixed objects". It is still an assumption with two independent cases, and it is as strong as before. Only the number of ideas goes down.
- *What it costs.* The total object of [σ] is a new expression of type ⋆, where (effective) speaks about an object that is already there. For canonicity and soundness nothing is new: read [σ] as G_∼ with the structure of (effective). This is a translation into the present kernel, term by term, since no rule here has a definitional equality.
- An earlier draft kept (effective), because "its text says which object the glued family is, and that has to stand somewhere". It does not have to: (universal) proves it.

## 8. What does not go

| | Why |
|---|---|
| (img) | independent (`img-is-independent.md`). For a universe the statement follows from (unit), but Img over an object is needed for the locus of a property |
| (fill), (prod), (arrow) | their separating models have nothing to do with ⋆ |
| Fib as a definition | without it, F : (S ▸ ⋆) would be a judgment with rules for pullback and total. That adds a rule and gives nothing (`structures-over-the-sort-canonicity.md`) |
| ⋆ as a base at all | replaced by objects over Γ, U could not be full: the list-base construction needs a T that is full over ⋆ |
| the condition on terms of ⋆ | "constantly X" is not preserved. Without the condition a first structure need not exist |
| Core in `fun` | El_a stands in a contravariant place |

## 9. Open

| | Owner |
|---|---|
| Rocq: the present form of descent and of "full", and carriers over ⋆ | "Check the researchers' universe formalization" |

## 10. The two attempts compared

Neither was read before the other was finished. They agree on the main points: one clause for both kinds of base, one definition of full, two forms of a term of ⋆, totals as structures, and descent as (lift) into ⋆, with the same proof through (universal). Both find that (img), the condition on terms of ⋆ and directed leaves have to stay, and that a judgment (B ▸ ⋆) gives nothing.

| | This note | The other attempt | Taken |
|---|---|---|---|
| Full | two entries, d over g and e over 1 | the four of the sheet, not declared over a value | the two, if §2 holds. They need no exception |
| Sources | X.N with a base for P. El_t is N := ⊤ | "El, and every fixed family, is fixed" | X.N, since that clause is on the sheet |
| Core | one head, Core(Z) | "a core" | one head |
| Cells into ⋆ | in the gap of the side of the families | in either end gap | the first. The conditions of (lift) at ⋆ are M-1: no carrier in a source, targets are carriers, cells in an end gap |
| (unit) at ⋆ | not discussed | derived, M-2 | derived |
