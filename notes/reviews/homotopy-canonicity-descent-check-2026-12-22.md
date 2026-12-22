# Check of the homotopy canonicity response: descent

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11 and C5. Subject: `homotopy-canonicity-free-objects-analysis.md` §§5 and 7, and all of `homotopy-canonicity-free-objects-fibrations.md` (the companion). §§1–4 and 6 of the analysis were read only as far as §5 uses them. This is a check by reading and re-deriving, at argument level. Nothing was run.*

## 0. Verdict

**Pass. I tried to break the two coinductions and the descent datum and found no gap. The base-change counterexample is right, and no kernel rule is affected.**

| Point | Verdict |
|---|---|
| Companion §1, the marked data (equation (2)) | **Holds** for the kernel's CF-L |
| Companion §§2–3, first coinduction | **Holds.** Not circular |
| Companion §4, second coinduction | **Holds.** Not circular |
| Companion §5, base change (1) | **Holds**, and never turns a tower into a mark |
| Analysis §5.1, fibrations over a triple; strongness of d | **Holds** |
| Analysis §5.2, (11) as a descent datum; maps and higher cells | **Holds.** The text is short on coherence; a cleaner form is in §3 |
| Analysis §5.3, universality | **Holds** for pseudo colimits |
| Analysis §7, base change fails for lax colimits | **True** (§4) |
| Does a kernel rule assume it? | **No.** DESC-univ is stated only for the full marking (§4) |
| Coverage of the kernel | DESC₀, DESC_{k+1} and DESC-univ. **Not** DESC-tr, (LOC-fib) or BREP-β (§5) |

## 1. The data (companion §1)

(2) says that precomposition with the lift f_u is an equivalence of *represented marked fibres*, H_v(b_u, z) ≃ H_{vu}(a, z), inside the theory. I checked that this follows from CF-1 with marks only where the rules supply them.
- The hom of (p ↓ X)^♮ from (a, u) to the image of 1_z has objects (k, v, pk ≅ v u), with the filler marked. The hom of [⟦D¹⟧, E]^♮ from f_u to 1_z has objects (k, l, k ≅ l f_u), again marked.
- At higher cells the comparison is the Gray tile of the marked generator, so it is marked at every level. So the second object contracts to E(b_u, z) as a whole, non-invertible cells included.
- The adjunction ℓ^♮ ⊣ r^♮ has an invertible unit and a counit marked `inv`, so it gives an equivalence of these homs in the theory. Fixing v gives (2).

Applying G to (2) is harmless, because (2) is an equivalence between two objects. The companion says explicitly that neither side is claimed to be the semantic fibre, and nothing later uses that it is.

## 2. The two coinductions

**The principle (§2).** The family is closed under functors, whiskering, composition and replacement by known equivalences, and each member needs left and right inverses with cancellation cells in the closure. The closure is again such a family: a composite cancels by whiskered cancellations in reverse order, and a functor preserves the data. So this is coinduction up to a sound closure.

**First coinduction (§3).** For α : u → v an equivalence in the base, c_α : b_u → b_v is the vertical arrow with c_α f_u ≅ t_α, where t_α → f_v is the hom lift of α. The points where circularity could enter:
- *The construction of c_α.* It uses the hom lift over α and (2) at the comparison of q t_α with u. That comparison is the lift's own, so it is marked. Nothing is required of α beyond being a cell.
- *Composition.* c_β t_α → c_β f_v ≅ t_β is still distinguished, by CF-wh. Two distinguished lifts of one cell are compared inside the represented fibre. So c_{βα} ≃ c_β c_α. This does not use that any c is an equivalence.
- *Cancellation.* For δ : α⁻¹α → 1_u one needs a cell c_{α⁻¹α} → c_1 that is a functor image of a member. I recomputed it. Lift δ from the hom lift χ over α⁻¹α, in the hom of the cartesian fibration q, which is cocartesian. Factor the result through the cartesian lift over 1_u. This gives a vertical cell d_δ : t_{α⁻¹α} → t_1, and it is the member attached to δ one hom deeper, with the dual variance. The inverse of (2) sends it to c_{α⁻¹α} → c_1. The same works for αα⁻¹.

So each member's cancellation is an image of a member one dimension up, and the coinduction is guarded. **It uses neither (1) nor that G p is a fibration.** Inverses and cancellations of α are chosen representatives, and they are used only as cells to be lifted.

**Second coinduction (§4).** The family is all distinguished lifts over equivalences.
- *Over an endomorphism w ≃ 1.* With f_w = r and f_1 = 1_a, §3 gives hom lifts kr → 1_a and l → r, with k and l vertical equivalences and kl ≃ 1. Whiskering the second by k gives 1_a → kr. Conjugating by k gives both directions for rk. These cells are hom lifts over equivalences, so they are members one level up. They are not assumed invertible. Only k and l are, and those come from the first coinduction, which is complete by then.
- *In general.* From kgf → 1_a and the cells between mhg and 1_b in both directions, the paste f k g → (mhg) f k g → mhg → 1_b is well typed. Its middle step is mh applied to g f k → 1_{a′}, whiskered by g. So kg is a left and a right inverse of f, with cancellations in the closure.

**Towers and marks.** I looked at each use of (2), of a lift, and of the marked pullback rule. In every case the marked slot receives a comparison supplied by a lift, by a factorisation or by a declared input. The only place where a tower enters as input is §5: a point (a, e, ξ) of the semantic pullback. There ξ is *lifted*, not used as a mark, and the new point (a, e′) carries the lift's own comparison. This is the contraction that `reviews/c5plus-gluing-third-reading-2026-12-22.md` §1.2 item 3 and the fourth reading §1 sketched for one level. The companion proves it at every level. What those notes lacked was exactly §4: that a lift over a tower-invertible cell is an equivalence, without assuming that G p is a fibration.

**§5.** Essential surjectivity at objects is the step just described. For given ends the hom comparison is (1) again for the next hom map, by §1, with the base map conjugated by marked cells. This iterates. Applying (1) to q turns (2) into the universal square in 𝒱, so G p is a cocartesian fibration. The order is right: (1) is proved first and does not use this conclusion.

*One reading to fix.* CF-hom in the kernel is stated for generalised elements x, y : T → E, with fibred homs over T. The companion works at closed points. This is enough: the map Hom_E(x, y) → Hom_X(px, py) is itself a cartesian fibration between objects, so the companion applies to it directly for every T.

## 3. Descent over a triple (analysis §5)

**Strongness of d.** A fibration over (S, X, s) has lifts in U and in E′, and a lift in the glued object needs an identification of their two images in GE′. Such an identification exists exactly when d sends distinguished lifts to distinguished lifts, and it is then unique up to contractible choice. The hom clauses are the same statement one level up. So "d strong at every depth" is necessary and sufficient. When descent data are glued, d is a cell of 𝒞(S), whose maps are strong by definition, so the glued d is strong with nothing more to prove.

*Marked arrow objects.* CF-1 for the glued map is about the kernel's marked cotensor in the gluing, which by (3) is [D¹, U]^♮ ×_{[D¹, GE′]^♮} G([⟦D¹⟧, E′]^♮). The left adjoint is defined on the corresponding comma object by the lift in U and the image of the syntactic lift. The two agree in GE′ by strongness. So G need not preserve marked arrow objects, and the text is right not to claim it.

**(11) as a full descent datum.** The text proves this by "pasting base changes and composing lifts", with contractibility of the comparison over a fixed input. That is right. It is clearer as one statement:

> G induces a transformation 𝒞_𝓕(X) → 𝒞(GX), natural for base change along maps, with transport along cells X′ ⊗ Dᵏ → X going to transport.

Naturality for maps is (10). Naturality for cells holds because transport is defined by distinguished lifts, and G preserves them at every depth. The comparison between two transports over one input is unique up to contractible choice, so all coherences hold. Then R_S(s*Gp) and the image of R_X(p) are two values of this transformation on the same cocone, since the glued cocone in GX is G of the syntactic one precomposed with the s_i. Their agreement is (11), at vertices, along marked and unmarked index cells, and at all higher ones.

**Maps and higher cells.** Over a fixed syntactic p the glued data form the slice 𝒞(S)/s*Gp, and restriction to data is an equivalence of slices because R_S is one. Over a syntactic map f or a higher cell, the glued ones form the fibre of postcomposition with d′, and restriction is an equivalence on these fibres relative to faces. This matches the kernel's DESC_{k+1}, in both of its cases:
- *partially lax μ*: only cocartesian θ occur, and 𝒞 contains exactly those;
- *μ = all*: every map over S is allowed. The text deals with this in one sentence, by mapping out of the total space as a colimit. That is right, by universality in 𝒱. The comparison with G is along s*Gp, which is a base change by (10).

**Universality.** For a pullback along a fibration, (3) has the extra factor G(A ×_B E), and by (10) it equals the semantic pullback, so it cancels. The rest is universality of pseudo colimits in 𝒱.

## 4. Base change of lax colimits

**The counterexample is right.** The lax colimit of the constant point over I is I. The projection I × I → I is a cocartesian fibration with constant fibre I. The pulled-back diagram is the constant I, whose lax colimit in the oriented category is I ⊗ I. In I ⊗ I the hom from (0,0) to (1,1) is the walking arrow, and in I × I it is a point. So the comparison is not an equivalence.

**No kernel rule assumes the contrary.** The spec has the same counterexample already (§9.2, *Semantics*: "Universality fails at the oriented colimit"; also `notes/dj-over-l.md` §11.4). I went through every mention of base change and universality in the spec:

| Rule or derived statement | Colimit concerned | Safe because |
|---|---|---|
| DESC-univ | colim_Γ with **every** positive-dimensional variable marked | pseudo colimit, and base change is along a cocartesian fibration |
| DESC₀, DESC_{k+1} at partially lax μ | partially lax | restriction and gluing only. No base change of the colimit, and only cocartesian θ |
| DESC-tr | none | base change along Y → ‖Y‖ is an equivalence of families |
| (LOC-fib) | Loc_w(G), a pushout | pseudo. The clause holds only for vertical, transport-stable markings, and it has its own two proofs |
| U-⊔, U-∅, disjointness | coproducts | discrete index, so lax and pseudo agree |
| Theorem G (total space of a glued family) | a lax colimit | already restated with the **cartesian** collage (γ_x × ⟦D¹⟧), not the Gray one |
| Sequential colimits, localisations | finite pushouts | pseudo |

So there is no soundness bug. The defect was in our prompt: its former 5 says "colimits are stable under base change" without "pseudo". The analysis reads it correctly. The filed prompt should be corrected.

## 5. What the response does not cover

- **DESC-tr** is not among the prompt's formers. The argument in `reviews/c5plus-gluing-check-2026-12-22.md` §2 still applies, and it now rests on (10) as proved in the companion: s*Gp is an n-truncated family over the groupoid S, and the map clause of DESC-tr extends d over the truncation.
- **(LOC-fib)** is not covered. `kernel-soundness.md` §31 needs the glued comparison for Loc. The companion gives the base changes that it uses.
- **BREP-β at an arbitrary body** is excluded by the analysis itself ("4 does not postulate an extra abstraction operator on arbitrary terms"). The kernel's BREP is that operator. So the response proves canonicity for a kernel with limits, colimits and INIT as formers, and for our kernel the β rule still needs route (B) or a replacement for it.
- **Coherence of the slot laws** is assumed there. It remains input (i).

For the descent row, the response replaces what `kernel-soundness.md` §26.1 needed. Route (B)'s translation t^J of DESC is then not needed for the glued DESC row. It is still needed inside BREP-β, when a body contains a DESC former.

## 6. Open items

| Item | Owner |
|---|---|
| File the response; add "pseudo" to former 5 of the prompt; use the companion in §26.1 | "Prove the whole kernel sound" (E11) |
| BREP-β for bodies, DESC-tr and (LOC-fib) in the gluing (§5) | same thread |
| Slot-law coherence | unchanged: S40 owner |
