# Moving fibration structures along a cell of type ≡

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet". Argument level, unchecked. Table of all rules: `why-primitive.md`.*

## 0. Result

The rule (ind) has two clauses about the five fibration types: such a type may be the motive, and the moved entry b may carry a list Q(b) of them.

1. **The first clause is not needed.** A certificate of (fib) moves an element of Cocart(q) along q ≡ q′, and the same for the other four types. The certificate uses (ind) at cell types and multimap types only.
2. **Dist does not depend on the chosen structure:** if e and e′ are two elements of Cocart(q), then Dist_{q,e}(χ) gives Dist_{q,e′}(χ). This is a term.
3. **The second clause stays open.** By 2 it is enough to show, former by former, that a term which takes e as an argument is joined to the same term at e′ (§3).

If 1 holds, (ind) has motives that are cell types and multimap types only, and "At a fibration type there is no comp" goes away. A recipe of (fib) may then not move a member by (ind). In its place it uses the templates below, with the cell of type ≡ in the context.

## 1. The template for Cocart and Cart

**(M)** Context: objects F, Y, Y′ over T; q : F → Y; v : Y → Y′ with an element of Inv(v); q′ : F → Y′; c : v ∘ q ≡ q′; e : Cocart_T(q). Conclusion: Cocart_T(q′). The dual template (M°) has Cart.

*The cells of (CF-1).* They form a telescope of maps and cells whose types depend on Y′, v, q′ and c. By (ind), first along Y ≡ Y′, then along |·| ≡ v, then along c, it is enough to give it at Y′ := Y, v := 1, q′ := q. There it is π(e). The motives are multimap types and cell types.

*(CF-hom).* The clause asks for Cart(Hom_F(x, y) → Hom_{Y′}(q′x, q′y)) at the generic pair. Let v_{x,y} : Hom_Y(qx, qy) → Hom_{Y′}(q′x, q′y) be the map that v and c induce. It is invertible, by (ind) to the identity. The map asked for is ≡ to v_{x,y} after q_{x,y}. So the member is the instance of (M°) at q_{x,y}, v_{x,y} and π_h(e). Its arguments are complete.

*(CF-wh).* This is at the last stage, where the elements for (CF-1), (CF-hom) and Dist are complete. Let χ be distinguished for the new structure. By (D) below it is distinguished for the old one. Whiskering preserves it, by π_w(e). By (D) again the result is distinguished for the new one. ∎

The type that is wanted, Cocart(q′) from q ≡ q′ and Cocart(q), is the case Y′ := Y, v := 1.

## 2. The template for Dist, and the other types

**(D)** Context: q, v, q′, c as in (M); e : Cocart(q) and e′ : Cocart(q′), **two arbitrary elements**; a family χ of cells of F indexed by W; d : Dist_{q,e}(χ). Conclusion: Dist_{q′,e′}(χ). There is also the dual (D°).

*Components.* At a point w, the comparison of χ_w with the lift by e is invertible, by d. The lifts by e and by e′ of the image of χ_w are joined by an invertible cell, since both are values of a left adjoint, with invertible unit, of the same r^♮ up to the equivalence that v and c give. This cell is built from η, ε, τ of e and of e′. It carries the one comparison to the other, up to the triangles. By (S-conj) the comparison for e′ is invertible.

*Naturality.* The naturality cell of χ at a generic arrow of W is distinguished for π_h(e). So the member is the instance of (D°) at q_{x,y}, v_{x,y}, q′_{x,y}, π_h(e), π_h(e′) and that cell. Here it matters that e′ is arbitrary: π_h of a certificate instance is a new term, and is not the instance of (M°) that the recipe gave. ∎

**Along χ ≡ χ′.** The same template with c′ : χ ≡ χ′ in its context. The component is moved by (S-conj). The naturality cells of χ and χ′ are joined by a cell of type ≡, by (ind), so the member is an instance of the same template.

**DistPres.** From h ≡ h′ and DistPres(h): for χ and d, inst gives Dist(h ∘ χ), and h ∘ χ ≡ h′ ∘ χ. Use the template before. A change of e or of e′ is handled by (D). There is no recursion.

**CC.** From θ ≡ θ′ and CC(θ): the mixed cells of θ and θ′ at χ are joined by a cell of type ≡. Use (S-conj).

## 3. The list Q(b)

Let q carry e and e′. To replace the clause one has to show, for each former that takes e as an argument, that its values at e and e′ are joined:

| Former | Why the values are joined |
|---|---|
| πᵢ at (CF-1) | uniqueness of the adjoint with its triangle. The cells form a contractible telescope |
| Dist, DistPres, CC | (D) |
| tr_c, λ_c | λ_c for e is distinguished for e′, by (D). So the fillers of (tr-lift) for e′ compare the two, and (tr-cc) makes the comparison invertible |
| fillers of (tr-lift) | uniqueness of lifts, (LIFT) one level up |
| glue(e), gp(e), the fillers of (DESC_{k+1}) | the identities of the total objects are an invertible map of descent data, by (D). (DESC₁) lifts it |
| fib_j(𝒞; σ) with e in σ | by induction on the clauses, through the rows above |

So each single motive can be treated, by recursion on the motive. This gives admissibility and not one term, since the kernel cannot form ≡ between elements of a fibration type. Two ways are left: accept the clause, or make a sharper statement, that a motive is allowed only if e occurs in it through this list. **Open**, this thread.

## 4. What to check

1. (M), (CF-1): that the telescope is a legal motive at each step, the object Y′ being moved first.
2. (D), components: the cell between the two lifts, and that the comparison is carried to the comparison.
3. The stages: (D) is at the stage of Dist and takes complete elements e, e′; (M) uses it at the last stage only.
4. That every certificate in `former-certificates.md` that moves a member by (ind) can use (M) or (D) in its place.
