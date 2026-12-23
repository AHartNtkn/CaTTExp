# Check: the model 𝒦ₙ (`tensor-rule-independence.md` §1a)

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. The author is "Find what was smuggled into the kernel". Read against the sheet, every rule. By hand, argument level, nothing machine-checked.*

## Verdict

**It holds. 𝒦ₙ satisfies every rule of the sheet except (tensor), and it satisfies (k, j), for k, j ≥ 1, iff k + j ≤ n.** So (tensor) does not follow from the other rules, descent at ≡ included, and no finite part of it is enough. One claim in the text is not literally true: other parts of the sheet do mention ⟦Dᵏ⟧ for k ≥ 2, namely the data `grpd_k` and `trunc n`. They cause no harm (§5). The proof that (tensor) fails for large k or j needed a better reason (§6).

| Point pressed | Verdict |
|---|---|
| Lemma A | right |
| its use in (eqv) | right, at every dimension |
| (coh′): composites, interchange, the diagonal | right. Shorter: a change of enrichment (M-1) |
| (lift), (unit), the shape clause and (nat) with cell entries of dimension ≥ 2 | right |
| (cells) | right, also if it is read with the new cells (M-2) |
| "the other rules do not see ⟦Dᵏ⟧, k ≥ 2" | true of (prod), (img), (cells), (effective) and Fib. `grpd_k` and `trunc n` do see them, and mean the same as in Cat_ω (M-3) |
| (tensor) fails for k + j > n | true, with the reason in M-4 |

## 1. Lemma A and (eqv)

**Lemma A.** K is connected and acyclic, so ΣK is simply connected with the homology of a point, and so ΣK ≃ ⊤. The space of maps K → Ω_f X splits as Ω_f X times the pointed maps, by translation in the group Ω_f X, and Map_*(K, Ω_f X) ≃ Map_*(ΣK, X) ≃ ⊤. ✓ X is any space. It only matters that the target is a space of *paths*.

**(eqv).** Composites of families are taken member by member, and units are constant. So the data (s, s′, l, r) for a family t say that each member t_x is invertible in Cat_ω.
- *k = n + 1.* The ends f, g are single n-cells with common ends. By completeness of Cat_ω the invertible cells f → g are the paths from f to g in the space X of n-cells with those ends. So t is a map K → Path_X(f, g), and Lemma A makes it constant. ✓
- *k > n + 1.* The ends f, g are families, that is points of a space Map(K, X) (relative to what is constant). A family of paths f_x ~ g_x is a path in that space, and t ≡ |c| means exactly this. Lemma A is not used. ✓
- *k ≤ n.* l and r are of type ≡, so they are paths and not families, although they stand in dimension k + 1. ✓

It is essential that ≡ is read as paths. If ≡ were read as an invertible family, Lemma A would say that this is the same.

## 2. The coherence rule

**M-1. The model as a change of enrichment.** For an ω-category X let M(X) be the ω-category with Map(Θ, M(X)) := Map(Φₙ(Θ), X). In words: keep the cells of dimension ≤ n, and put (–)^K on the homs between parallel n-cells.
- *Functor on Θ.* The n-skeleton of a free shape is its part of dimension ≤ n, so every map of shapes preserves it, degeneracies and composites included. ✓
- *Segal.* W ↦ skₙW and W ↦ W × K preserve the pushouts that glue a shape from its disks. ✓
- *Complete.* This is §1. ✓
- *Lax monoidal for ⊗.* Φₙ(W ⊗ W′) → Φₙ(W) ⊗ Φₙ(W′) comes from the diagonal of K. It is defined on W ⊗ W′ × K by (W × K) ⊗ (W′ × K) ≃ (W ⊗ W′) × K × K. On cells w ⊗ w′ of dimension ≤ n both factors have dimension ≤ n, so nothing depends on x there. Spaces are central for ⊗, coherently, since S ⊗ A ≃ colim_S A ≃ A ⊗ S. The diagonal is coassociative and counital in every degree. ✓

So the homs of 𝒦ₙ are M of the homs of Cat_ω, and 𝒦ₙ is again a category enriched in complete ω-categories over ⊗. The soundness of (coh′) and (coh-β) uses only that. It covers planar trees too: a cell in the gap between L and R is a cell of M(L\Z/R), and centrality moves K past the inputs beside it.

**Tests at n = 1.**
- *Two arrows.* The interchanger of α and β is the image under Φ₁(I ⊗ I) → I ⊗ I, so it is a constant family.
- *An arrow and a 2-cell t.* The 3-cell α ⊗ t is the family α ⊗ t_x. Its boundary contains t and interchangers of arrows, and the latter are constant, as they have to be.
- *Two 2-cells.* s ⊗ t is the family s_x ⊗ t_x, by the diagonal. Whiskering s and t together gives the same family by either route.

## 3. (lift), (unit), (nat) with cells of dimension ≥ 2

- *What an entry is.* An entry r : u → v of dimension k in (S⃗ ▸ T) is a map ⊗S⃗, with Φₙ(Dᵏ) in the gap, → T, with given boundary Φₙ(∂Dᵏ). The boundary terms are interpreted by §2.
- *First structures.* The target T is `lim`, so Map(S ⊗ Φₙ(Dᵏ), T(–)) has limits computed on carriers, and it is accessible. The category of structures is made by the same inserters and equifiers as in Cat_ω, so it has a first object. ✓
- *Last structures.* The linear source X or N ×_P X stands beside the fixed factor Φₙ(Dᵏ). Tensoring with it preserves colimits, so structures have colimits computed on carriers. ✓
- *(unit).* The space of morphisms out of a first structure, or into a last one, is contractible. Any type C over it is transported. ✓
- *The shape clause.* ⟦Dᵏ⟧ is Φₙ(Dᵏ), so a k-cell between multimaps is a multimap with the input ⟦Dᵏ⟧ by definition. The cells κ are one for each cell of Dᵏ, and at the top one κ is a path between two families. ✓
- *(nat), (nat-β).* C is a type of cells into F(B) with sources over Γ. Composition with F(h) sends K-families to K-families, so C is a functor on the coslice σ/Str_Δ, whose first object is 1_σ. ✓ The covariant expressions F may contain signatures with cells of dimension ≥ 2. They are functors in the same way.

## 4. (cells)

The family D of the sheet is built with c : p ; s → p ; t, a cell of dimension 1, so its fibres are iterated collapsed cylinders and are the globes Dᵏ of Cat_ω, not Φₙ(Dᵏ). Core and `grpd_1` use arrows only. So Cell(X) and the rule are those of Cat_ω. ✓

**M-2.** The rule stays true if "cells of every dimension" is read with the new cells. A point of K and the projection K → ⊤ make Dᵏ a retract of Φₙ(Dᵏ), naturally in shapes. So if Map(Φₙ(Dᵏ), f) is an equivalence for all k, then Map(Dᵏ, f) is one, as a retract, and f is an equivalence. So (cells) does not separate the two kinds of disks.

## 5. What else mentions the higher disks

*(prod).* mix(P|Q) is Inv of a Gray cell of two universal arrows. For n = 1 that is a constant family of dimension 2, and Inv of it is Inv of its value. So P(A₁, …, Aₙ) is the object of Cat_ω. ✓

*Fib(X) and (effective).* The entries of L and Q are arrows and cells of type ≡ between composites of arrows. T E, the bases, D, G_∼(h) and the three maps of the ends contain nothing else. Dimension ≤ 1 and ≡ are unchanged for every n ≥ 1. ✓ So descent at ≡ and at → are those of Cat_ω. This is where 𝒦ₙ improves on 𝒱ₙ.

**M-3. `grpd_k` and `trunc n`.** The note says that the remaining rules mention only maps, arrows and ≡. But C_kC = [⟦Dᵏ⟧, C] occurs in the datum `grpd_k` on a carrier of a last signature (§§4, 6) and in `trunc n` (§9), for k ≥ 2 as well.
- *`grpd_k`.* A family is invertible iff its members are, and every cell is the member of a constant family. So Inv(ev_k) says the same of C as in Cat_ω. The relative form speaks of cells whose image in B is an identity. For a family that is a family of paths in B, which is constant by Lemma A in dimension n + 1. So it also says the same. The objects with the datum are the same class, and it is closed under colimits. So last structures with this datum exist, and k-cores are those of Cat_ω.
- *`trunc n`.* By the retraction in M-2, δ of Cat_ω is a retract of δ of the model, so the new condition implies the old one. Conversely, if every cell above some dimension is an identity, families of them are families of paths, and Lemma A applies. So the data agree. No rule concludes `trunc n`.

So the sentence should be: *the other parts of the sheet that mention ⟦Dᵏ⟧ for k ≥ 2 are the shape clause, cell entries, and the two object data, and the data have their old meaning.*

## 6. (tensor)

- *k + j ≤ n.* Every cell of Dᵏ ⊗ Dʲ has dimension ≤ n, so nothing is changed. ✓
- *k + j > n.* The note compares the spaces of (n + 1)-cells with the boundary of a generator. For large k and j one has to know which other cells have that boundary.

**M-4. A shorter reason.** Choose a generator a ⊗ b with 1 ≤ dim a, dim b ≤ n and dim a + dim b = n + 1. It exists, since k, j ≥ 1 and k + j ≥ n + 1. The comparison map sends the family x ↦ (a ⊗ b, x) of the left side to x ↦ (a, x) ⊗ (b, x), which is constant, because a and b have dimension ≤ n. If the comparison were invertible, the family on the left would be constant. It is not:
- Let Z have one cell in each dimension ≤ n and, as its (n + 1)-cells, the free E_{n+1}-monoid on the space K. It is complete, since only the unit of that monoid is invertible.
- Attaching cells of dimension > n + 1 does not change the space of (n + 1)-cells, so the question is about the part of dimension ≤ n + 1 of the left side. That part maps to Z: send the family of a ⊗ b to K and the other generators to units.
- The family then becomes the inclusion of K as the words of length one. It is not constant, since K is not contractible.

At n = k = j = 1 this is the example of the note. ✓

## 7. The consequences

1. (tensor) is an assumption. ✓
2. No finite part is enough. ✓ With the chain (1, j + 1) ⟹ (1, j), any infinite set of j is.
3. "A 2-cell of Z is an arrow of a hom of Z" fails in 𝒦₁. An arrow of Hom_Z(x, y) is one 2-cell of Cat_ω, and the generic 2-cell of ⟦D²⟧ is the family over K, which is not constant by §6. ✓

*By standard 14.* The result says that (tensor) cannot be derived, and not that it is wanted. That it is wanted rests on its 21 rows, and consequence 3 shows one of them lost without it. The alternative, to define the higher disks with ⊗ from the arrow, would make (tensor) at disks a definition. Then (lift) at a k-cell would have to say that cells of the coherence rule are maps out of these disks, and that clause fails in 𝒦₁. So the assumption would only have moved.

## 8. Items

None left for this model. S113′ and S118 are answered.
