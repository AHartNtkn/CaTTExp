# Check of kernel-soundness §36.2 (replacement proof), §32.4 items 1–2, §35.6, and a consequence for §35.7

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger E11. By argument; nothing was run. Two literature points were looked up (§3.2). The researcher response on the marked gluing that arrived today was not reviewed. I used one example from it, after checking it (§3.2).*

## 0. Verdict

| Part | Verdict |
|---|---|
| §36.2, replacement proof (`brep-matching-and-nested-gluing-check-2026-12-22.md` §1) | **Holds.** One comparison cell for Φ ≠ X should be named (§1) |
| §32.4 (1), β ∈ D | **Conclusion holds. Ingredient (b) is wrong as argued:** it uses that ε^♮ is inv, which is false. A direct argument replaces it (§2.1) |
| §32.4 (2), conjugators at higher faces | **Conclusion holds. The reason covers only half of the conjugators.** The other half are lifts into pullbacks (§2.2) |
| §35.6, where the gluing breaks | **Wrong in both directions.** The failure already occurs at closed points, SUB-uni and (LAM-inv) are not affected, and the tensor is (§3.1) |
| §35.6, "any repair is the marked gluing" | **Not shown.** "No displayed data repairs this input" is right (§3.1) |
| §35.6, the table | **Wrong ambient.** Without saturation, inv-intro is unsound. In the right ambient the DESC row is already known (§3.2) |
| §35.7, marks on cores only | **Fails as stated** (§4). The displayed objects may not be coinductively complete |

Spec corrected: §9.2 and the kernel summary said in passing that ε^♮ is `inv`.

## 1. §36.2

I rechecked each cell's boundary.
- κ : π_X ∘ f ⇒ c, so Λκ : Λ(π_X ∘ f) ⇒ Λc. With η_f : Λ(π_X ∘ f) ⇒ f this gives θ_c = η_f ∘ (Λκ)⁻¹ : Λc ⇒ f, over Γ.
- β on the body κ: β_X(c) ∘ (π_X · Λκ) ≅ κ ∘ β_X(π_X ∘ f). Precomposing with π_X · (Λκ)⁻¹ and using the triangle gives β_X(c) ≅ κ ∘ (π_X · θ_c). Only the cancellation Λκ ∘ (Λκ)⁻¹ ≅ 1 is used, so one-sided evidence is enough.
- *κ[σ] = ν_σ(c).* This needs only associativity of substitution. ν(c) at the variable model is c^Λ with Gr(π_X) substituted. Substituting σ gives c^Λ with Gr(π_X)[σ] = Gr(π_σ). κ_W and κ_γ are over Γ.
- *Without the triangle.* α′ = t_f⁻¹ ∘ α ∘ t_g runs from π_X ∘ g to π_X ∘ f, so Λα′ and η′ = η_f ∘ Λα′ ∘ η_g⁻¹ : g ⇒ f are typed. β on cells gives π_X · Λα′ ≅ β_X(π_X ∘ f)⁻¹ ∘ α′ ∘ β_X(π_X ∘ g). Hence π_X · η′ ≅ t_f ∘ α′ ∘ t_g⁻¹ ≅ α. No interchange is used, since all composites are along one direction. η′ is over Γ although α′ is not.
- *Circularity.* κ uses (B2) for c. For inner binders (B2) uses their translation (Prop. B.4) and not this matching. So there is no circle.
- *Φ ≠ X.* The proposition does not need q to be an equivalence; only the identification of the glued object does. *To add:* c^Λ lands in Φ^Λ(Gr(π_X)). Reading it as a cell Φ(π_X) ∘ c[μΔ] ⇒ c uses the comparison of Φ^Λ(Gr(π_X)) with the graph of Φ(π_X). This is a limit comparison over Γ, Δ, in D by (LAM-inv), and it commutes with σ.
- *Higher bodies.* Take W ⊗ Dᵏ for W. Agreement with the boundary's θ is a cell built from (C1)'s naturality in W and its compatibility with β and η. These are the cells that spec §9.3 now marks.

The two marks used beyond β, η and cone are sound: the cells of (C1)–(C4) are part of a universal property's coherence. None is a Gray interchange of two directed cells.

## 2. §32.4

### 2.1 Item (1)

The correction after the mark thread's reading found the right shape: β on a piece compares pullbacks along two maps that agree up to the cocone cell. Its ingredient (b) says that transport along an inv α is in D because its cancellation cells are composites of functoriality cells, the unit and ε^♮, "all derivably inv". **ε^♮ is not inv** (spec §9.2, clarified today): it is invertible only at cocartesian arrows. Even with that repaired, the cancellation α ; α⁻¹ ≅ 1 is one dimension up, and its transport would need the same argument again, at every level. That is a tower, not finite evidence.

*Direct argument.* No cocartesian transport is needed for inv α : f ≅ g : C → S. The pullback f*E is a pseudo limit, with legs p, q and an inv cell φ : f ∘ p ⇒ π ∘ q.
1. T_α : f*E → g*E is the map induced by the cone (p, q, φ ∘ (α⁻¹ · p)). T′ : g*E → f*E is the map induced by (p′, q′, φ′ ∘ (α · p′)).
2. T′ ∘ T_α restricts to the cone (p, q, φ ∘ (α⁻¹ · p) ∘ (α · p)), up to β cells. The cancellation cell of α joins this to (p, q, φ), with identity components on p and q. All of this is inv, by mark or evidence.
3. Limits are derived through BREP, so the induced cell T′ ∘ T_α ≅ 1 is Λ on an inv cell of cones. It is inv by (LAM-inv). The other side is the same. If the evidence for α has different left and right inverses, first join them by a cell of D.

So T_α is in D by finite evidence.

*Fibration structure.* T_α is a k-cell over C between total spaces, with evidence. By (INV-fac), as spec §9.2 uses it, its components on ℓ^♮, the unit, ε^♮ and the CF-hom data are inv at each level.

*Naturality at an unmarked arrow of Γ.* Here the cocone cell is directed, and the transition of Desc really is a cocartesian transport. The two sides are ℓ^♮ at two points of (p ↓ X)^♮ that are joined by an inv cell, made of α and γ's transition cylinder. ℓ^♮ is a map, so it sends this cell to an inv cell by (OP-inv). ε^♮ is not used.

With these, β and its naturality cells are in D.

### 2.2 Item (2)

The text says that every conjugator is a DESC filler and that its image under R_μ is a coherence over inv cells. Two problems:
- The conjugators listed in `marks-soundness.md` §11.3 (β against composition of transitions, the coherence of the ρ's, the coherence of R_μ's composition comparisons) are cells of **Desc**, not of Fib(S_r). They are not DESC fillers.
- The pastings on the two sides contain β cells of the limit former. They are not CaTT composites of the same cells, so (COH-inv) alone does not join them.

*Replacement,* by induction on j ≤ dim J, so it is finite:
1. **Conjugators in Desc.** β, its composition cells and R_μ's composition comparisons are maps and cells into pullbacks. Both sides of a j-face restrict along the legs to cones that agree up to level-(j−1) comparisons and S^J's square cells, all inv by induction. The induced cell is Λ on an inv cell of cones, so it is inv by (LAM-inv). S^J's square cells are induced cells out of a colimit, inv for the same reason.
2. **The ρ's.** Their coherence at a j-face is the restriction cell of DESC_{k+1+j}, inv by the head-mark clause.
3. **The filler.** The j-face of θ^J, conjugated by 1 and 2, is in D. Its DESC_{k+1+j} filler is inv by (LIFT-inv).

The order matters: at each j the cells in Desc come first, then the filler. All heads are named, so strict stability is unaffected. The same three steps give the "one level up" step for glue and gp.

## 3. §35.6

### 3.1 Where the gluing breaks

**Closed points are enough.** The section says that the defect is confined to introduction at a *variable* point and that introduction at closed points glues. The counterexample (`homotopy-canonicity-response-sections-1-3-6-2026-12-22.md` §2) takes W = ⊤. FULL-uni at the closed point x₁ gives a glued ⟨x₁⟩. The path ⟨x₁⟩ ≃ ⟨x₀⟩ makes it a glued point over ⟨x₀⟩. FULL-mark there is false. So the conflict is between FULL-uni and FULL-mark at two representatives. Testing at some representative loses FULL-mark; testing at all of them loses FULL-uni.

**SUB-uni and (LAM-inv) are not affected by themselves.** SUB's test is invertibility of a cell of S. It has no body, so it does not depend on a representative. The premise of (LAM-inv) is a derivation about a term, which is interpreted at the glued generic model. Both can meet the defect only through a Full inside a term.

**The tensor is affected.** The pairing GX ⊗ GY → G(X ⊗ Y) needs 𝓔 to be monoidal along all its equivalences, and the kernel gives naturality in the slots along D only. This is §34.9 item 3, and the outbox prompt lists it. Arbitrary bodies of BREP are the third case.

**"No choice of displayed data repairs this" is right** for the given input: the counterexample derives a contradiction from any glued F over the syntactic one. **"Any repair is the marked gluing" does not follow.** The same review lists two other ways: restrict the bodies, or prove canonicity at all closed objects together, which would exclude the glued v that the example uses.

### 3.2 The ambient

The table uses Verity's non-saturated complicial sets with inv read as thin. **The evidence rule inv-intro is false there.** Take the nerve of the walking isomorphism, with only the degenerate 1-simplices thin and all higher simplices thin. It is a complicial set: a composite of identities is an identity (compare Riehl, *Complicial sets, an overture*, arXiv:1610.06801, §1.5 and Example 3.2.11, where marking all equivalences is the *saturated* choice). Its arrow has an inverse with thin cancellation cells and is not thin. So D, which contains cells marked by evidence, is not sound in that ambient. §35.3's corrections say that saturation is harmless; in fact it is required.

**The right ambient is C,** the inductive (∞,ω)-categories: saturated, and not coinductively complete. By Loubaton's theorem (§35.3) saturated complicial sets present it. The rows change:

| Former | In C |
|---|---|
| Free shapes, core | Street nerves of pasting shapes. They have no non-identity equivalences, so saturation adds nothing |
| Gray tensor | Ozornova–Rovelli–Verity, arXiv:2007.01235, is about saturated N-complicial sets. Campion, Cor. 3.15 (§35.3) |
| Limits, colimits, INIT, Full, Sub | as in the table |
| DESC | **Known.** The verified sources (Loubaton, Gepner–Heine) are stated in C (§22.2). The transfer in §22 is what D ⊂ C needed, and it is not needed here |
| (LOC-fib) | Its proof goes through C and then transfers (row 23). Expected directly |
| (INV-clock) | **Fails in C,** with or without saturation |

*The clock fails in C.* The response's Part II §1 gives an example, which I checked at the strict level. Objects are the bits 0 and 1. For each parallel pair of cells there is one cell for each label below both faces' labels. Composites take the meet, and the monoidal product is the join, with unit 0. Take s = 0, t = 1, u and v the 0-labelled arrows between the bits, and f the 0-labelled 2-cell on 1₁. Then u ; v = 1₀, and all the t-tests are identities, because 1 ∨ 0 = 1. The clock would make f invertible. But only identities are invertible in this category, and f is not one.

*One more thing to redo in C.* Steps in `marks-soundness.md` that turn coinductive invertibility into invertibility (F1) are not available there: Prop. 11.1 (a), inv-intro's proof in §5 and Lemma T. For the first two a direct argument works. An equivalence of homs reflects invertible cells, and a cell with two inverses and invertible cancellation cells is invertible by completeness. Lemma T, and any scheme read through towers, needs coinductive completeness.

## 4. §35.7 fails as stated

§35.7 keeps displayed objects S in 𝒱, which is coinductively complete, and adds σ : S^≃ → P_D X. **No such data exist on a cotensor of the object Z.**

*Argument.* Let g : p → q be a cell of the closed object Z with derivable inverses and cancellation cells at every level and g ∉ D. Let A = [⟦D¹⟧, Z], x₁ = ⌜g⌝, x₀ = ⌜1_p⌝.
1. The gluing interprets every closed term. So g has a displayed cell ĝ in S_Z, and each inverse and cancellation cell in the tower of g has one too, with the right boundaries.
2. So ĝ is coinductively invertible in S_Z. Since S_Z ∈ 𝒱 is coinductively complete, ĝ is invertible.
3. So the displayed points x̂₁ and x̂₀ of S_A are joined by a path in S_A^≃.
4. σ_A sends it to a path of P_D A. The interpretations of x₁ and x₀ are glued maps, so σ_A(x̂ᵢ) is joined to xᵢ in P_D A. Hence x₁ and x₀ are joined by a cell of D.
5. Then g is conjugate to 1_p by cells of D, so g ∈ D by evidence. Contradiction. ∎

So the remark "the clock rule needs nothing, since 𝒱 stays complete" names the problem: completeness of the S's forces every tower to be a path upstairs. The argument uses nothing about Full. It applies to **any** gluing with coinductively complete displayed objects whose paths must map to D-paths.

*What survives.* The rows on limits and Full are statements about P_D alone, and they do not use that S is complete. They can be reused with S in C. There σ is not extra data: G_D X, the closed syntax with the cells of D as its equivalences, is an object of C, and S → G_D X already sends paths to D-paths. That is the marked gluing with ambient C. It needs the presentation theorem (a), and a treatment of the clock over its syntactic instance, since the clock fails in C.

The researcher response takes this route: C as ambient, a presentation theorem (Part I) and a relative completion for the clock (Part II). It has to be checked.

## 5. Open items

| Item | Owner |
|---|---|
| §35.7: move the displayed objects to C, or drop it in favour of the response's route | "Prove the whole kernel sound" |
| §35.6's table and (b), in C; the F1 steps listed in §3.2 | same, with "Settle the kernel mark judgment" for `marks-soundness.md` |
| Name the Φ^Λ comparison in the matching proof | same |
| Independent check of the marked-gluing response (five files in `conjectures/outbox/`) | coordinator to assign |

## 6. Addendum: §32.4 and the descent data at marked index cells of dimension ≥ 2

*Thread "Verify coherence for homwise Steiner diagrams", 2026-12-22. By hand, not checked by anyone else. §§1–5 were not re-read for this.*

Spec §9.2's Desc^μ marks the comparison E_x → γ(x) ×_{γ(y)} E_y at a marked 1-cell variable. It marks nothing for the cell E_α of the family over a marked variable α : f ⇒ g. Write Ē_f for the comparison at f, α_! for cocartesian transport along γ(α), and K_α : α_! ∘ Ē_f ⇒ Ē_g. The proposed repair marks K_α `inv` when α is marked, and the same one dimension up for higher variables. The rule's final form is with "Settle the kernel mark judgment".

**The hole is in DESC₀ and in DESC_{k+1}.** Take S the pseudo colimit of ⊤ over the walking 2-cell, so S ≃ ⊤, with everything marked.
- *DESC₀.* Fibres BN, E_f = E_g = 1, E_α : 1 ⇒ 1 the generating loop. Gluing makes the loop `inv`.
- *DESC₁.* Let u : S → S and u′ : S × B²N → S be the families, with B²N the free object on one 2-cell z : 1 ⇒ 1 of one point, commutative. Take θ with θ_x = θ_y the point, θ_f = θ_g = 1, and θ_α = z. No stated mark restricts θ_α. A map v over S has invertible restriction data at α, so R_μ v ≅ θ makes z `inv`.

With the repair, K_α is a marked variable, so the component of a k-cell at it is `inv`. That is the rule already used for the comparisons at marked 1-cells. Both examples are then excluded.

**Effect on §32.4, given the repair.**
- *(1), β ∈ D: holds, with one more component.* β now has a component at K_α. K_α is built from pullback maps and α_!. The pullback part is §2.1 steps 1–3. For α_!, transport before and after base change along σ is ℓ^♮ at two points of (p ↓ X)^♮ joined by an inv cell, made of the cocone comparison and γ's transition cylinder at α. So the comparison is `inv` by (OP-inv). This is §2.1's argument at an unmarked arrow, and it does not need γ(α) to be `inv`. The mark on K_α^J is a (B2) obligation: its value at each vertex is marked and the transitions are the β component just described.
- *(2), higher faces: holds.* The new conjugators, at K_α, are maps and cells into pullbacks or values of ℓ^♮. §2.2 step 1 covers the first kind and (OP-inv) the second. ϑ_τ is `inv`, so its component at K_α is too, and DESC_{k+2}'s new condition is met.
- *Without the repair* the statements that v_τ ∈ D are about a rule that is unsound, so they have no use. The uses of R_μ as an equivalence in (LIFT-inv) (`marks-soundness.md` §11.2) also need the repaired Desc^μ.

So §32.4 does not have to be rewritten when the rule changes, apart from naming the component of β at K_α.
