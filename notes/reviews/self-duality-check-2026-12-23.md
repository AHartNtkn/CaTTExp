# Check of the self-duality theorem (`kernel-soundness.md` S.3)

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. Independent reading, rule by rule, against `spec/kernel-summary.md` as it stands today, with §6 read in the final first-or-last form (`reviews/sheet-section-6-draft-check-2026-12-23.md` §4). Argument level.*

## Verdict

**The theorem holds in the form "the D-image of every derivation is a derivation".** First structures stay first and last stay last, and descent goes to its co-form, as claimed. Three points need writing out, and one name needs updating. None of them is a counterexample.

| Claim | Verdict |
|---|---|
| (A ⊗ B)° ≅ A° ⊗ B° with the order kept, in C | **holds.** The strict statement is pinned: Ara–Maltsiniotis Prop. A.20, quoted as eq. (1.2.2.3) in Loubaton arXiv:2307.11931. The step to C is a density argument (D1) |
| Each rule's D-image is an instance or a derived term | **holds** (D2–D6) |
| "D is an involution" on the syntax | **only up to a cell of type ≡** (D2). Nothing uses more |
| The D-image of a named object (×_C, ⊔_C, Img, \|W\|, Core, ⟦Θ⟧) is the object of the same name | **only up to a canonical equivalence** (D4) |
| Pasting contexts are closed under D | **as sets of entries.** The order of the list has to be chosen again (D3) |
| The hand check on ⟦D¹⟧ ⊗ ⟦D¹⟧ | right, and it does tell the two orders apart (D1) |

## D1. The semantic input

- *Strict.* Loubaton (arXiv:2307.11931, §1.2.1.24) gives λ(C°) ≅ (λC)° for the Steiner functor, naturally in C. Eq. (1.2.2.3) there quotes Ara–Maltsiniotis (AM20, Prop. A.20): (K ⊗ L)° ≅ K° ⊗ L° for augmented directed complexes. That is the total dual with the order kept. So the derivation through op and co in S.3 can be replaced by this one citation. The op/co formulas (each with a swap) are right, but I did not find them stated in Loubaton.
- *In C.* Both (A ⊗ B)° and A° ⊗ B° preserve colimits in each variable, since ° is an automorphism of C and ⊗ is separately cocontinuous (C is Gray-biclosed). The Gray tensor of C is the cocontinuous extension of the strict tensor of Steiner shapes, which are dense. ° preserves the shapes, and on them the two functors agree by the strict isomorphism, which is natural in maps of shapes. The shapes are gaunt, so their mapping spaces are sets, and a natural isomorphism of functors on that 1-category extends to one of the cocontinuous extensions. So (A ⊗ B)° ≅ A° ⊗ B° in C. **To pin as a citation:** that Campion's tensor (arXiv:2311.00205) is this extension. That is how it is constructed, but the sentence should cite his statement of it. The argument is otherwise complete.
- *The hand check.* On ⟦D¹⟧ ⊗ ⟦D¹⟧ with α : (00→10→11) ⇒ (00→01→11), the total dual has α° : (11→01→00) ⇒ (11→10→00). φ(i, j) = (1 − i, 1 − j) sends it to α, so the order is kept. For op, the same φ sends α^op to the reverse of α, which is not a cell, and the coordinate swap is needed. So the check does distinguish the orders. ✓

## D2. Cells of type ≡ are reversed, so inverses enter

D(t ≡ u) := D(u) ≡ D(t). A variable c keeps its name and gets the reversed type. A *term* argument of type ≡, however, must often be used the other way round in the image, so the image uses the derived inverse (DES-inv).
- *(eqv).* For t : a → b a map, l : s ; t ≡ 1 goes to 1 ≡ Ds ; Dt. So the image is eqv(Dt; Ds, Ds′; (Dl)⁻¹, (Dr)⁻¹). For t a cell, composition reverses as well, and the image is eqv(Dt; Ds′, Ds; (Dr)⁻¹, (Dl)⁻¹). S.3 says that the "two separate inverses are symmetric" in the cell case. That is right about s and s′, but the two ≡-cells still need inverting. eqv° is the same, one level up.
- *(coh-β), Inv-data, entries of form (i)–(iii), the comparison cells d°, r°, the cells h_d of morphisms, ε of the object data.* The same: the image is an instance with a derived inverse applied.
- **Consequence.** D on terms is an involution only up to a coherence of type ≡: DD(eqv(…; l, r)) has ((l)⁻¹)⁻¹ in place of l. The theorem's conclusion, that images of derivations are derivations, does not need more. **Repair:** state "D is an involution up to a cell of type ≡", or define D on derivations and drop the claim for terms.

## D3. Pasting contexts and their order

A pasting context is a list in CaTT's order. Reversing the types of (x, y, f : x → y) gives (x, y, f : y → x), which is not ⊢ps in that order. The dual pasting context is (y, x, f : y → x). So D must also reorder each pasting context into the canonical order of the mirrored tree. That order is unique, since a pasting context is determined with its order by its entries (`reviews/decidability-new-kernel-check-2026-12-23.md`, Proposition 1). It must also re-display the order of Γ₀ and Θ₀ in (coh′). Contexts that are not pasting contexts keep their order: a dependency is kept, because a type mentions the same variables before and after D. SC does not read the order, since 𝔉 depends only on the entries. ✓ **Repair:** one sentence in S.3.

## D4. Named objects go to variants

D(μΣ) = μ(DΣ) and D(∀Σ) = ∀(DΣ) hold literally. But DΣ reverses the ≡-entries and swaps the ends of → entries, so a named object goes to a variant of itself:
- f ×_C g := ∀().(a, b, r : a ; f ≡ b ; g) goes to ∀().(a, b, r : b ; Dg ≡ a ; Df), that is, Dg ×_C Df with the factors swapped;
- A ⊔_C B the same;
- Img(g) goes to the μ whose cells read 1 ≡ c ∘ d, |W| and the core to those with ε reversed, and ⟦Θ⟧ to ⟦Θ°⟧.

Each variant is equivalent to the named object by a canonical comparison: a signature with r : u ≡ v and one with r : v ≡ u have equivalent first (or last) structures, via c ↦ c⁻¹. So "Core, |W|, Img with d, d′, and (full) are all closed" holds **up to these comparisons**. For example, the D-image of a (full) instance is an instance at Img(Dg), composed with μ(DΣ_Img) ≃ Img(Dg). This is a derived term, so the theorem stands. **Repair:** say so in the §6 item.

## D5. The rules, one by one, against the sheet

| Sheet | Rule | D-image | |
|---|---|---|---|
| §1 | structural, (op) | the same rule. Operation symbols go to their D-forms, which exist for (full), (img), (cells) and the descent operation (below) | ✓ |
| §2 | (coh), both cases | after D3. The operation case exchanges ∂⁻ and ∂⁺ with the ends of the type. The coherence case and Var are symmetric. The interchanger computation in S.3 is right (I redid it), and the reverse interchanger stays refused | ✓ |
| §4 | contraction, patterns, (coh′), (coh-β) | contraction at either end is closed under reversing c. The display of the removed end and of the order is re-chosen (D3). (coh-β) uses D2 | ✓ |
| §4 | (eqv), eqv°, the entry forms (i)–(iii) | D2. Form (iii) needs monicity, which D keeps since maps are kept | ✓ |
| §5 | opaque definitions | an opaque o goes to a new opaque o° of type D(B_o). No rule reads a body, so this is sound. The image of a derivation using o uses o° | ✓, **to state** |
| §6 (final) | covariant, `lim` and linear grammars; first/last | each production is closed: A\F ↦ DA\DF, F/A ↦ DF/DA, K × S and N ×_P S kept (the fibration N → P goes to one of the other variance, which is allowed), \|S\| and \|S\|_k kept, ⊗ in the same order by D1. "Exactly one linear source" and "every target `lim`" are kept. So first stays first and last stays last | ✓ |
| §6 | (form), (lift), (unit), (nat), (nat-β) | morphisms are maps plus ≡-cells, so h ↦ Dh with D2. (nat) is stated for cells of every dimension (by (shape)), so its image is an instance. (nat-β)'s identity is kept | ✓ |
| §6 | (shape) | Θ ↦ Θ°, a valid shape list, with the order re-chosen as in D3 | ✓ |
| §6 | core, Img, (full); set B (img), (cells) | D4. For (cells): Cell(X) = last(W; q, e : \|W\| ×_ℕ 𝔇 → X) goes to the same with 𝔇° ≅ 𝔇, since the dual of a globe is a globe with ends exchanged, a canonical equivalence | ✓ |
| §7 | Fib, (DESC) at → and ≡, with levels | Fib ↦ Fib⁻ via [⟦D¹⟧, X] with ends exchanged. The lax pushout along c goes to the lax pushout along Dc, with B and C exchanged. e stays a map, and at ≡ Inv(e) is kept. **Name:** the sheet has one (DESC) with T ∈ {→, ≡} and one image (DESC)ᶜᵒ. S.2 and S.3 still speak of (DESC-po), (DESC-lax) and two co-forms | ✓, rename |
| §8 | trees, gaps, shape inputs, (A1), (C1′) | input order and gaps are kept by D1. A lax cell (B, ⟦Dᵏ⟧ ▸ C) stays lax, with ⟦Dᵏ⟧° ≅ ⟦Dᵏ⟧. mix(A\|W) is Inv of a Gray cell, so it is kept. (C1′)'s A × W goes to DA × DW | ✓ |
| §9 | δ_n, `trunc n` | the datum's ε uses D2 | ✓ |

## D6. The mirror

Not in the scope of this check. I agree with the recommendation: the mirror is not added, because standard 14 asks for a wanted result and none is known. One remark: the claim that the mirror pair is sound in C ("op is an automorphism of C that reverses ⊗") uses the op formula, (A ⊗ B)^op ≅ B^op ⊗ A^op. That is the half of the strict input I did not find stated in Loubaton. It is in Ara–Maltsiniotis, and it would need the same density step as D1.

## Open items

| Item | Owner |
|---|---|
| Write D2 (involution up to ≡), D3 (reordering of pasting contexts), D4 (named objects up to comparisons), the opaque-definition row, and the (DESC) name into S.3 and S.2 | "Prove the whole kernel sound" (author of S.3) |
| Cite Campion's construction of ⊗ as the cocontinuous extension from Steiner shapes, and replace the op/co route by AM Prop. A.20 (D1) | same |
