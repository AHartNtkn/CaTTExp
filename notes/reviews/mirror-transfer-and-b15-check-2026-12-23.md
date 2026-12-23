# Reading: the mirror transfer theorem (`kernel-soundness.md` S.6, PR 3715), and the general form of initial functors (G-1, G-2, row B15) (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. It reads S.6 of [`kernel-soundness.md`](../kernel-soundness.md), (a) to (c) with the list of global theorems, and §2 of [`initial-functors-and-quillen-check-2026-12-23.md`](initial-functors-and-quillen-check-2026-12-23.md). Argument level. The critical-pair script was rerun with both sides present.*

## 0. Verdict

| Point | Verdict |
|---|---|
| (a) M on the syntax, mixed derivations | **holds** |
| (b) C ≃ C^M by co, by density | **holds**, with X-1 (what co does to the disks) and X-2 (monoidal, and why no higher coherence is needed) |
| (b) D | **holds**, with one clause (X-2) |
| (b) Gl ≃ Gl^M | **the argument as written is wrong. The statement holds**, by X-3: co ∘ G ≃ G ∘ M as lax monoidal functors, not "G ∘ co ≃ G" |
| (b) 𝒱^J, Gl^J, 𝒮^(J) | **holds** |
| Theorem M | **holds for proofs that go rule by rule.** Canonicity has one part that goes pair by pair, the clash list of Lemma P_𝒞, which Theorem M does not cover. It is covered by a rerun of the script with every rule and its mirror present (X-4): **0 open pairs** |
| Does canonicity need a separate clause for gluing on the mirror side? | **No.** N ↓ X with r before W is the ∀Δ′ case of `canonicity-algorithm.md` §7.7, whose cell entries are moved by ≡-cells, which stand in no gap. (effective_▷) is, like (effective_◁), an Inv-typed operation whose transition cell is a coherence instance |
| G-1, any cocartesian fibration | **holds**, with B-1 (the statement for categories of sections, not only their groupoids) |
| G-2, the converse | **holds**. It uses the hypothesis at one family only, L(f) |

## 1. S.6

**(a).** M is the co duality on syntax (`descent-four-variances.md` §1). It reverses the order of ⊗ and moves cells from one gap to the other, and by the computation in `reviews/mirror-cells-img-check-2026-12-23.md` §2 it reverses the cells of even dimension. Each rule goes to a rule, and the step is local. ✓ The point that "both sides at once" enters only through the induction hypothesis, which ranges over the whole two-sided kernel, is right for proofs that go rule by rule. X-4 below is the one place where that is not the form of the proof.

**(b), C.**
- *co reverses ⊗.* Restricted to Θ, co is the strict duality, and on strict shapes the Ara–Maltsiniotis isomorphism (A ⊗ B)^co ≅ B^co ⊗ A^co is natural. I checked it on ⟦D¹⟧ ⊗ ⟦D¹⟧: co reverses the square's 2-cell, and the swap of factors exchanges its two paths. ✓ (op also reverses the order, and ° keeps it, as §1 of four-variances says.)
- **X-1: co does not fix the globes with their boundaries.** It fixes each ⟦Dⁿ⟧ as an object and exchanges s and t in even dimensions. That is what is needed, because M does the same on the syntax. The precise statement: co(Σ_R X) ≃ Σ_L(co X), since co reverses ⊗ and fixes ⟦D¹⟧ with its ends. So co sends the disk family D (D_{n+1} = Σ_R D_n, the sheet's signature) to the mirror family D^M (D^M_{n+1} = Σ_L D^M_n) with its boundaries. This agrees with the mirror-cells reading. There Σ_L D_n ≅ D_{n+1} reverses every level ≥ 1 of the input. Composed with co on the input, that reverses exactly the even levels of the output: level 2 yes, level 3 no, and so on. I checked levels 1 to 3. So in C the interpretation of M D is co of the interpretation of D. This is the model side of M-2 of that reading. As written, "it fixes ⊤ and each ⟦Dⁿ⟧" reads as fixing the boundaries. An equivalence that did that would be the identity on Θ, which keeps the order of ⊗.
- **X-2: the equivalence has to be monoidal, and density gives that with no higher data.** The interpretation uses input words, so it needs co(A₁ ⊗ … ⊗ Aₙ) ≃ co Aₙ ⊗ … ⊗ co A₁ coherently, not only one natural isomorphism. The argument of S.6 gives this once it is put on the right subcategory. Use the full subcategory of Steiner shapes, the Gray tensors of objects of Θ, which is dense and closed under ⊗. Its objects are gaunt, so its mapping spaces are discrete and it is a 1-category. On it, the Ara–Maltsiniotis isomorphism is a strict monoidal equivalence to the reversed structure, with no higher coherence to give. C's tensor is the colimit-preserving extension of this one (Campion, arXiv:2311.00205, at the level of the statement), and such an extension is determined by its restriction, as a monoidal structure. Both co ∘ ⊗ and ⊗ ∘ swap ∘ (co × co) preserve colimits in each variable. So co : C ≃ C^M is monoidal. Say "monoidal", and say why the dense subcategory is a 1-category. ✓
- **D.** The argument is the same in GHF's ambient. D's tensor is the completion of the ambient's (completion is a strong monoidal reflector, `marks-soundness.md`). co preserves complete objects, so it commutes with the reflector. That is the one clause to add. ✓

**(b), Gl: X-3.** The bullet says "G ∘ co ≃ G" and "the cartesian structure on the other side, which M does not change". Neither fits the gluing. Gl = C ↓ G with G = E_D(⊤, –) : E_D → C, where E_D is the term model. co does not act on E_D. The other side is the term model with its Gray tensor, and Gl's tensor uses Lemma L's lax comparison m : GX ⊗ GY → G(X ⊗ Y) (`canonicity-new-kernel-assembled.md` §17.3). The statement still holds, by this argument:
1. The two-sided kernel is closed under M, so M is an equivalence of the term model with its mirror, M_syn : E_D ≃ E_D^M.
2. **co ∘ G ≃ G ∘ M_syn.** A k-cell of G(X) is a closed map from the syntactic disk to X. Because ⊤ is the unit, ⊤ ⊗ Dᵏ = Dᵏ = Dᵏ ⊗ ⊤, so no gap is involved. M_syn sends it to a map from M Dᵏ = D^M_k, which is co of the semantic disk by X-1.
3. **The comparison matches.** On a pair of cells m is (x ⊗ y) ∘ c_{P,Q}. Its mirror is (My ⊗ Mx) ∘ c_{co Q, co P}, which is co of c_{P,Q} by the strict formula on the shapes (X-2). So the identification of step 2 is lax monoidal.
4. The right maps of the factorisation are defined by lifting against completeness, and co preserves both.
So (S, X, s) ↦ (co S, M X, co s), read through step 2, is an equivalence Gl ≃ Gl^M that carries the glued interpretation to itself. The bullet should be replaced by these four lines.

**(b), the diagram models.** ⊗ is pointwise, and co pointwise is an equivalence. ✓

**(c) Theorem M: X-4, the one pair-by-pair part.** Lemma P_𝒞 rests on a list of critical pairs between the reduction steps (`scripts/lemma-p/critical_pairs.py`). With both sides present, a step of one side can overlap with the mirror of a step of the other. Such a pair is not the M-image of any pair on one side, so Theorem M as stated does not reach it. I reran the script with a new flag, `--mirror`. It adds a copy of every rule with its side-specific symbols renamed, and computes all overlaps among the two copies. Those symbols are the arrow lift with its two projections, the residual's Λ and ev, the cells of cones, and the shape restriction and its lifts. The flag also carries the script's non-invertibility guard (pp, ur) to the copies.

| Run | Rules | Critical pairs | Open |
|---|---|---|---|
| `--coh-beta --assoc --mirror` | 116 | 940 | 0 |
| `--coh-beta --assoc --first-last --arrow-lift --mirror` | 146 | 1152 | 0 |
| `--coh-beta --assoc --first-last --cells --mirror` | 186 | 1356 | 0 |
| `--coh-beta --assoc --first-last --nat-contract --shape --mirror` | 160 | 1200 | 0 |

The outputs are next to the script, as `*.mirror.out`. Two things on the way:
- Without the guard on the copies, 8 pairs came out open, all of the form inv(pp_m).
- Without renaming restr and projall, 4 came out open, rlift(restr(rlift_m A)). Such a peak is ill-typed: the restriction of a mirror structure lands in a mirror object.

Both were artefacts of the renaming, not of the kernel. The new rules of S125-G add no steps to the list: (effective_▷) is an operation of Inv type, and N ↓ X is a cone. **Theorem M's hypothesis should read "rule by rule, except the clash list, which is checked for both sides at once by the `--mirror` runs".** I found no other pair-by-pair part. Decidability's checker and Theorem R's lemmas are per former.

**Canonicity on the mirror side.** No separate clause is needed.
- *N ↓ X with r before W:* §7.7 of `canonicity-algorithm.md` treats it as a cone. The clause tmap(∀Δ′, h) is [ρ′_h], whose cell entry r is moved along h's components by cells of type ≡. Those stand in no gap, and Core is the same object on both sides. So the same clause covers r after W and r before W.
- *(effective_▷):* in Gl its row is that of (effective_◁) through Gl ≃ Gl^M (X-3). In the algorithm it is an Inv-typed operation whose transition cell is a coherence instance (`canonicity-descent-and-image.md` §1.2), the same on both sides.

## 2. G-1 and G-2 (row B15)

**G-1.** The steps check:
- ĝ : f ↓ B → M is the map of fibrations that extends g, by (DJ).
- η(α) = (lift of fα) ; v_α. So g(α) is a lift iff ĝ(v_α) is. "If" holds because lifts compose. "Only if" holds because, when a composite and its first factor are lifts, so is the second, and a vertical lift is invertible.
- Every vertical arrow (α, φ ≡ fα ; φ′) is the transport of v_α along φ′, and ĝ commutes with transport.
- So g is cocartesian iff ĝ factors through L(f), and the factored map is a map of fibrations because the lifts of L(f) are images of those of f ↓ B.
- L(f) ≃ B, and maps of fibrations B → M over B are the cocartesian sections. ✓

**B-1.** The chain gives an equivalence of the *groupoids* of cocartesian sections and of cocartesian maps over f. W-2 of that reading allows only a groupoid parameter, so "initial functors preserve limits of categories" needs one more step. Apply G-1 also to the fibrewise arrow object M^{[1]}_B := [⟦D¹⟧, M] ×_{[⟦D¹⟧, B]} B, along the constants. It is cocartesian, with lifts computed pointwise, and its cocartesian sections are the arrows between cocartesian sections of M. A functor that is an equivalence on cores and on cores of arrow objects is an equivalence. Add this, or state G-1 for the groupoids. The identification of cocartesian sections with the limit of the classified diagram is straightening, at the level of the statement.

**G-2.** L(f) is a family of groupoids, and maps of fibrations L(f) → L(f) correspond to maps A → L(f) over f, by (DJ) and W-1. The section s with f ; s ≡ σ exists by hypothesis. s ∘ π is a map of fibrations, because every map over B into a family of groupoids is one (W-1), and it restricts to σ, as 1 does. So s ∘ π ≡ 1, and π ∘ s ≡ 1 holds because s is a section. So π is an equivalence and |f ↓ b| ≃ ⊤. ✓ The hypothesis is used at L(f) only, so the converse holds in the strong form: one family suffices.

## 3. What changes

- `kernel-soundness.md` S.6: the (b) bullets for C and Gl take X-1 to X-3, Theorem M's hypothesis takes X-4, and the table rows are marked read.
- `scripts/lemma-p/critical_pairs.py`: the `--mirror` flag, with outputs.
- `open-issues.md` S125-G: the reader for S.6 is done. `wanted-results-literature-compared.md` B15: G-1 and G-2 read.
- For "Prove the whole kernel sound", who owns S.6: write X-1 to X-4 into S.6. I made them as marked inserts in the same PR, so this item is done unless they want other wording.
