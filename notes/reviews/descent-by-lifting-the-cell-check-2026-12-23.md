# Check of the researcher note "Descent by lifting the gluing cell"

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request. Read in full: [the note](../conjectures/answered/descent-by-lifting-2026-12-23.md) and [its derivation notes](../conjectures/answered/descent-by-lifting-notes-2026-12-23.md) as of commit e1dbd7a5, against `spec/kernel-summary.md` §7 of today. "The note" is the pair of files. Argument level. A second check, independent of the owner's. f · g, as on the sheet, is g first; T = p ↓ X.*

## Verdict

**All of it holds.** The definition of a family is equivalent to Fib(X), with lax cells and all dimensions. The proposed (effective) and the one on the sheet prove each other, with the same glued object. I found no error. Five remarks are below. N-3 matters if the text goes on the sheet.

| Claim | Verdict |
|---|---|
| Section of Arr(E) → T with a cocartesian arrow = Fib(X) | **holds**, as an equivalence of contexts over (E, p) |
| Naturality cells and directed 2-cells included | **holds**, since the square is one of whole objects |
| A map takes lifts to lifts iff χ(H ℓ) is invertible | **holds** |
| Proposed rule from the present one (its §4) | **holds**, at ≡ and → and for general spans |
| Present rule from the proposed one (its §5) | **holds**, and does not use (effective) |
| The checks of its §6 | right. The count was run again with a new program: 7,435 maps, 43,298 candidates, no disagreement |

## 1. The definition

**The section.** T is a last structure, so β : d_p ∘ s ≡ 1_T is a list of cells, one for each entry (sheet §11, "Cells of cones"): i : u ≡ g, o : p v ≡ x, and |o| · p a ≡ f · p|i|. These are the types in the note. (u, i) is a pair that contracts. What is left is α, o, ℓ : pr → α and c : |o| · (p ▹ ℓ) ≡ uni, which are the sheet's entries, in the sheet's orientation. ✓

**The square.** At W its corner v ↓ E has the points (t, z, w : v t → z), which is L. A point of the pullback is (t, z, m) and (t′, y, k) with t ≡ t′, p z ≡ y, and a cell. The first two contract, and R(a) is left. ✓

**From R to Q.** The one difference is that k starts at p α t and not at cod t. The move is k′ := k · |t ◃ o|⁻¹, and r moves by c. Then χ(w) = (w · (t ◃ ℓ), p ▹ w, coherence) goes to ((w · (t ◃ ℓ)), (p ▹ w) · |t ◃ o|⁻¹, σ). This is P, with the σ of the sheet: a coherence, then t ◃ c. So Inv(χ) and Inv(P) are the same condition by two out of three. ✓ *This is the step that could have gone wrong,* since an equivalence of objects that carried χ to some other map would not do.

**Laxness.** χ is a map of objects. Its value at W = V ⊗ I says what it does to directed cells between arrows, with varying t, and so in every dimension. Nothing is asked at single points. Two tests:
- *p = 1_X with directed 2-cells in X.* Both vertical maps of the square are identities, so it is a pullback, and ℓ = uni is accepted. No naturality cell has to be invertible. ✓
- *The endo-cell over ⊤* of `fibrations-by-lifts.md` §3 (b). The lower corners are T, so the test says that prepending ℓ is invertible. Prepending composes the fillers with γ, and at γ_x = z idempotent it is not injective. Refused. ✓

**Restriction.** Along b : U → T the comparison is pulled back, since a W-point of the new corners is a W-point of the old with t := b t′. So a lift stays a lift under restriction. The sheet's form has the same property for the same reason (P is over T E × E). ✓

**What the type no longer mentions.** Inv(χ) is stated from p and a alone. In the sheet's form P mentions o and c, through |t ◃ o|⁻¹ and σ. This is a real gain: "cocartesian" becomes a property of an arrow of E, and "lift of f" is "cocartesian, and over f".

## 2. From the present rule to the proposed one

- *At ≡.* The colimit of the two rows contracts to E_B ⊔_D E_C over B ⊔_A C, which is G_≡(h). The pushout cell runs from b(e) to d(h e) over |c|. It is invertible, and an invertible arrow passes the test, as both horizontal maps are invertible. ✓
- *At →, the cylinder.* K is G_→(h) with E₀ := D and E₁ := F. Its crossing arrows are lifts by (glue-tr), `descent-one-rule.md` §2. ✓
- *Attaching B and C.* First B ⊔_A (A ⊗ I) along ι₀, with the equivalence D → ι₀*K. Then C along ι₁, with the inverse of F → ι₁*K, moved into the restriction of the first result. Both are legal inputs at ≡, as they have Inv. The restriction to the cylinder is K, by pasting of pullback squares. ✓
- *The lift in G.* The equivalence between K and the restriction of G preserves lifts (Lemma E). A lift of a base change projects to a lift. Its ends are b(e) and d(e_C(h e)). ✓
- *The formula.* K ⊔_F E_C absorbs F, so h is composed with e_C. This is the top row. ✓

## 3. From the proposed rule to the present one

- *At ≡.* (universal) at ≡, which comes from last structures, gives G ≃ i_B*G ⊔ i_C*G over the overlap. A cocartesian arrow over the invertible |c| is invertible, so the overlap is glued along transport, and c_! · j*B′ ≡ k*C′ · h turns this into G_≡(h) with the legs b and d. ✓
- *At →.* With j = k = 1_A the lax pushout is A ⊗ I. Proposition 2 of `descent-is-effectivity.md` gives P(t) ≃ G. It rests on Lemma 1 there, (universal) at ≡, Inv(P) and (lift→), and on no descent. The square t · B′ ≡ C′ · h gives G_→(h) ≃ P(t). ✓
- *The restriction maps.* The equivalence e : G_∼(h) → G is over S and sends the legs to b and d. At the end 0 the leg is transport along an identity. So the canonical map E_B → i_B*G_∼(h) followed by i_B*(e) is B′, and it is invertible by two out of three. ✓ The note says that this is needed and not only an equivalence of fibres. That is right.
- The family structure moves along e.

This is Proposition E of `descent-single-rule-soundness.md` in the kernel itself. The G of the proposed rule is thereby unique: it is G_∼(h), compatibly with b and d.

*The clause on the lift cannot be left out when G is not given by its formula.* Over A ⊗ I the two restrictions alone allow every transport E₀ → E₁. With G := G_∼(h) it follows from the restrictions, by (glue-tr). The note says both.

## 4. Remarks

- **N-1.** In the main text, "cocartesian" is defined for "an arrow a : u → v", and the parameter comes two paragraphs later. For an arrow at one point the square is weaker than for the generic one. The sentence on W and t should stand with the definition.
- **N-2.** "Transport along c is h" has to be read with the parameter D and with the cell of h over A, as the note's §3 says. It is c_! · j*B′ ≡ k*C′ · h, a cell over A.
- **N-3. The operation should keep G displayed.** As a rule that says "there is a family G", (effective) would introduce a new object with its maps b, d, their cells, the family, two Inv and the lift. A map out of G would then need the derivation of §3, with (universal) and (lift→). With G := G_∼(h) maps out of G are given by (lift), and the lift clause is derived. So the proposed statement is the better *explanation*, and the present type the better *symbol*. The note recommends the same.
- **N-4.** The context (E, p, s, β, Inv χ) is a real option for the definition of Fib(X): five entries for seven, and no term σ to write out. It needs Arr(E), T and four commas, all last structures. The cost is a translation in `rocq/Core/FibData.v` and in proofs that name α, o, ℓ and c. These names can stay as projections. To judge it by standard 14: no strength is added or lost, and one condition replaces a composite that a reader has to decode.
- **N-5.** The one statement for both kinds of cell does not merge the two assumptions. They remain independent (`descent-is-effectivity.md` §8), as the note says.

## 5. The finite check

All orders contained in the usual order on 1 to 4 elements (E) and 1 to 3 (X), and all monotone maps. A candidate is u ≤ v in E, over p u ≤ p v. I compared the square, the factorisation test, and "v is the least z ≥ u with p z ≥ p v". They agree on all 43,298 candidates across 7,435 maps. These are the numbers of the note. It tests orientation only, as the note says.

## 6. Owners

| Item | Owner |
|---|---|
| Whether §7 takes the new text, and whether Fib(X) takes the shorter context (N-1 to N-4) | "Make the kernel uniform in CaTT style" |
