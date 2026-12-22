# Independent check: raw-parallel inner interchange over two-tier L

*Thread "Check the strict inner interchange proof" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbMFuk4urVUc8BpvVVM7aRoV`), ledger S65. Subject: `raw-inner-interchange-gray.md` §§2–3.4 as of PR 1207, and item 9 of `conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md`. Cited: R2.n and R3.n are Response n of `conjectures/answered/semistrict-surface-conservativity-r2-2026-11-25.md` and `-r3-2026-11-27.md`; AU is the A,U part of `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`.*

"Argument level" means each step was re-derived or followed on paper. "Construction level" means a construction was read or written with its compatibilities listed, but not every one was written out. Nothing here is formalized.

## 1. Verdict

**The argument as written does not hold: step (a) misses an equation.** With the repair of §2 and the changed rank step of §3 it does hold, and more simply than the note expects: step (b) is not needed.

| Part | Verdict |
|---|---|
| Lemma 2.1 (free algebra, hom by hom) | holds, argument level |
| §2.1, "the cut-0 unit law never applies at rank ≥ 2" | **false** (§2) |
| Proposition 2.2 (D^G suffices) | **false as stated**; holds with one more equation (§2) |
| "Whiskers are opaque heads, so R3.4–R3.5 carry over verbatim" | **false as stated**. Whiskers satisfy equations. The rank step works with two changed templates (§3), construction level |
| Step (b), targets G and Alexander–Whitney tags | correct, but **not needed** for conservativity (§4) |
| "G is homwise strong Steiner" | holds, argument level (§4) |
| Step (c), tree lifting at converted faces | **holds**, argument level (§5) |
| §3.4, the 25-variable context | conclusion **confirmed by a direct test** (§6) |

**Does this settle Q1?** With the repairs, yes: ≈ʳ_{A,U,I⁺} is conservative over CaTT_G in every finite context and dimension, for the variable form. Conservativity passes to smaller relations, so ≈ʳ_S is then conservative for every S ⊆ {A, U} ∪ {I_j : j ≥ 1}, which is the whole classification asked for in Q1. The repairs are this reviewer's own work, so **they need a check by someone else before Q1 is marked settled**. Q2 (the wide readings) is untouched. For Q3 the return gives the same total search as AU §8, with no better bound.

## 2. Step (a): the missing equation

**Counterexample to Proposition 2.2.** Over a row of two 2-discs a, b with 0-source x, take
  1ₓ ▷ (a ; b)  and  (1ₓ ▷ a) ; (1ₓ ▷ b).
- Both have type 1ₓ;u → 1ₓ;w, literally.
- By U both equal a ; b in the free {A, U}-algebra.

So they form a raw-parallel instance of (i). In D^G a cut-0 whisker preserves only identities, and the two sides have different normal forms. The note overlooks that clause (i) asks for equality in the free algebra between raw-parallel *end points*. The chain of laws joining them may pass through words of other types.

**Repair.** Let D̃^G be D^G with, at each rank r ≥ 2,
  1ₓ ▷ (a ; b) = (1ₓ ▷ a) ; (1ₓ ▷ b)  and its mirror,
for a, b composable r-cells. So a cut-0 whisker by an identity arrow is a functor on temporal categories, and any other cut-0 whisker only preserves identities.

**Proposition 2.2′ [argument level].** D̃^G_N and B^G_N inhabit the same old types.
1. *One occurrence.* Project a word over a pasting context to one column. The image is a cell of a strict tree, so two parallel variables never both occur, and none occurs twice. Hence each r-variable of a rank-r word moves a unique (r−1)-leaf of its source word.
2. *Literal intermediates.* A rank-r word changes its literal source only by replacing (r−1)-variables by parallel ones. So the literal source and the moves determine every later literal intermediate word. No two words that are only converted-parallel ever have to be compared.
3. *Histories.* Read a word with literal source s along the tree of s:
   - at a variable, a path of r-variables;
   - at a product of cut j ≥ 1, a pair of histories;
   - at a whisker by an arrow that is not an identity, a list of non-identity histories (blocks);
   - at a whisker by an identity arrow, one history;
   - for r = 2, at a composite u;v of 1-cells, a list of blocks, each moving one side.

   The grid equation, the two identity laws and the new equation reduce every word to the expression of its history.
4. *The value determines the history.* By Lemma 2.1 a block at a non-identity whisker is exactly one atom W_{f,g}(c). Given f, the block is recovered from the atom by cancellation in the free category on arrows. By 1 the atoms under different nodes are different, and those under one node are ordered along a directed string. Induct on the hom for c.
5. The rest of R2.230 (padding at cuts ≥ 1, the reading of heads, the mixed cylinder) is unchanged. Padding and conversion preserve variable sets, so accepted heads stay accepted.

**Finite test.** `tools/researcher-checks/raw-inner-interchange-2026-12-22/words_check.py` enumerates all literal words with at most 9 nodes over nine pasting contexts of dimension ≤ 3 (398,229 words). It compares normal forms with free {A, U, I⁺} equality, computed separately from chain tables on whisker atoms.
- D^G as written misses equalities in seven of the nine contexts. The first ones have 5 nodes.
- D̃^G misses none and identifies nothing it should not.

Run `python3 -B words_check.py 9` (about 15 s).

## 3. The rank step for D̃^G

Fix r ≥ 2, d = r − 1. Over fixed lower data, a rank-r algebra of D̃^G consists of temporal categories, functors F_j for 1 ≤ j < d, functors L₁, R₁ (whiskering by identity arrows), operations W_f (arrow f not an identity) with W_f(1ₓ) = 1_{f▷x}, and free opaque heads. Two points are new compared with R3.4.

**The free algebra.** L₁ and R₁ add one-component boxes to the reduced rows. They split and merge as F_j does, one component at a time. W_f(a) is one event if a is not an identity, and is empty otherwise. The ideal and flag statements of R3.2 and the depth filtration of R3.4 hold with these additions. No equation relates two different functors or operations, so the free algebra is still an iterated coproduct of discrete pieces.

**Why "opaque" is not enough.** R3.4 gives an opaque head an operation on arrow spaces whose vertex value is the raw application. For W_f this fails: f ▷ 1ₓ is not the identity edge in D̃^G_{r−1}. Also, a substitution can send f to an identity arrow, and then the label of an opaque instance must come from the label of a functor.

**Templates [construction level].** Notation of R3.4: U^• resolves the d-fold suspended ordinals A^•, J_n is Δⁿ × Δ¹ with its ends collapsed, V^n = U[J_n]. H is the free raw algebra, F the strict one. D_k is the k-disc and D₁ ∨ D_k the arity of f ▷ (−).
1. *Identity arrows.* The strict map a ↦ 1 ▷ a on A^• is the identity. Lift it to δ : U^• → U^•, with δ⁰ the raw term 1ₓ ▷ x_d. This uses that U^• → A^• is a Reedy trivial fibration. The output label of L₁ is its input label precomposed with δ. So L₁ is a simplicial functor and needs no extra template.
2. *A replacement.* Factor V^• → F_{D_r} ×_{F_{D_d}} H_{D_d} as a Reedy trivial cofibration V^• → R^• followed by a Reedy trivial fibration.
3. *Other arrows.* Let K^• be H_{D₁∨D_r} with its r-disc replaced by V^•. It maps to
     M^• = F_{D₁∨D_r} ×_{F_{D_r} ×_{F_{D_d}} F_{D₁∨D_d}} (R^• ×_{H_{D_d}} H_{D₁∨D_d}).
   Its two non-strict components set f := 1 and a := 1ₓ. The projection M^• → F_{D₁∨D_r} is a composite of pullbacks of trivial fibrations, by step 2 and tree lifting. So K^• → M^• is a weak equivalence. Factor it as a Reedy trivial cofibration K^• → K̂^• and a Reedy trivial fibration K̂^• → M^•. Lift the output V^• → K̂^• over the map with three components: the strict tag, V^• → R^• after δ, and the constant f ▷ x. These agree on overlaps, because δ⁰ is 1ₓ ▷ x.

**Use in R3.5.**
- In the algebra B_Z an instance (f, a) carries: a label of K̂ if neither is an identity; a label of R^• extending the input label if only f is one; nothing if a is one, since the label is then forced through H_{D₁∨D_d} or H_{D_d}.
- Restriction along a substitution that makes f or a an identity uses the two maps out of K̂. So B_Z stays functorial.
- The relative latching test uses only K^• → K̂^• and V^• → R^• in place of R3.5's step for an opaque head.
- In the target Y, choose the section of labels relative to the vertex 1ₓ. Use R^• and L₁ exactly when the evaluated arrow is an identity. The choice depends only on evaluated lower data, so the comparison of evaluations with labellings is natural.
- The vertex value of W_f is no longer the raw application, only parallel to it with the same strict tag. R3.5 already allows this for the binary products, and the return uses only strict tags and evaluation in the rigidified algebra.

The rest of R3.5 (all dimensions, high globes, the span, the return) is as in AU §7, which is already written for the Gray kernel. Rank 1 is unchanged.

**Consistency.** The step fails where it should. I₀ would make W_f a functor and relate left and right whiskers. A wide unit law at a cut j ≥ 1 would give F_j a unit. Either way the free algebra is no longer such a coproduct.

## 4. Step (b) and the homwise theorem

**What conservativity uses.** R3.5 lifts only against F of: pasting arities, the two-row trees for F_j (inside one hom, since j ≥ 1), and finite globular sets. The oriental realizations of R3.3 and the action on G are not used; the check of the older proofs found the same (`semistrict-conservativity-older-proofs-2026-12-22.md` §2). So:
- **nothing is used from the homwise strong Steiner theorem**;
- the inputs are FULL and ELid on pasting contexts (`lax-sc-completeness.md` Theorem 1) and on finite globular contexts (AU §2, Gray relative-coherence r1 Part IV).

The result therefore does not depend on the homwise write-up (Theorem HSS, `unified-engine.md` §5.3), which this review does not check.

**Alexander–Whitney tags have almost nothing to act on.** A rank-r head with a rank-r slot is an operation head, because in the coherence case both endpoints have dimension r − 1 and use every variable. Its rank is 1 + Σ(dᵢ − 1) over the column dimensions dᵢ. So for r ≥ 2 a slot with dᵢ = r forces every other column to be an arrow, and all rank-r slots lie in one hom. Only rank 1 has rank-r slots in different homs.

**The claims themselves are correct**, if the realizations are wanted for another purpose.
- G = ΣK₁ ∨ … ∨ ΣKₙ, and each Kᵢ is strong Steiner by R3.3's argument.
- The tensor of strong Steiner complexes is strong Steiner, with tensors of atoms as atoms. So G is homwise strong Steiner. This is a hypothesis on every Gray hom, not the refuted hypothesis on the strict quotient.
- The Alexander–Whitney map is a positive, augmentation-preserving chain map, natural in ordered faces. On an edge it is α(0) ⊗ β[0,1] + α[0,1] ⊗ β(1), the source path of the Gray square, so its direction is the allowed one.
- For this purpose, what is used from the homwise theorem is exactly: η_G ∈ W_O for these G, hence prescribed-boundary lifting for H_G → F_G in every dimension.

## 5. Step (c)

AU §2 uses the equations of W only through two facts: they are strictly sound, and both sides of each generating equation have the same labelled ordinary positions. All equations of D̃^G have both. In particular 1ₓ ▷ (a ; b) and (1ₓ ▷ a) ; (1ₓ ▷ b) both have the positions of a ; b. The rest of AU §2 is about F and raw heads: unfold on positions, compare on the common subtree, fit boundaries from dimension 0 up. So D̃^G_{r−1}(P) → F(P) lifts globes at any converted boundary, for finite globular P.

The clamping argument of R2.227 would not be enough here. A strict cell of a Gray hom with full support need not be the total cell. AU's fitting argument starts from raw FULL and avoids this.

## 6. The 25-variable context

**Direct test.** `middle_wire_check.py` in the same directory evaluates raw terms in D̃^G with identity-valued heads on equal faces read as identities. Every ≈ʳ_{A,U,I⁺} conversion is an equality there. In a normal form, composing rows never cancels a factor. It is run on the middle-wire context M over plain CaTT and on its image in Γ over the Gray kernel. The two routes between opposite corners of the double square are joined by two exchange tiles and by four squares along the perimeter.

| | over CaTT, M | Gray kernel, Γ |
|---|---|---|
| corner comparisons | become identities | become identities |
| both exchange tiles | become identities | become identities |
| the four perimeter squares | sides **not** identified | sides **not** identified |

One of the two 6-terms is a tile, so it becomes an identity. The other goes round through the perimeter squares. Any cell filling such a square joins two different normal forms, so its own normal form has at least one factor, and factors never cancel. So the two 6-terms are **not** ≈ʳ-related. This holds for every choice of the square fillers, which r6 gives only by an existence argument.

**What the test does not show.** Conservativity at Γ also needs the 7-type t → u to be empty in the surface. That follows from §§2–5 and not from the computation.

**Remark on §3.4.** Its first bullet is right. Its third says that ≈ʳ would have to "contract I". In fact both exchange tiles, which move cells past J, do collapse. What survives is the comparison along the perimeter, where whiskers are bracketed differently.

## 7. Item 9 of the prompt

- *Opening paragraph:* wrong for identity arrows (§2). Corrected in this PR.
- *9(b):* nothing false, but not needed (§4). Replaced by the lifting that is used.
- *Section 1:* "≈ʳ_{A,U} only ever reassociates top composites" is wrong for the same reason. Corrected. The heads prompt had the same sentence (corrected in PR 1216).

The questions are well posed. Q1 should not be sent while the repair is being checked. If the check passes, only Q2 and Q3 remain.

## 8. Open items

| Item | Owner |
|---|---|
| Fold §§2–5 into `raw-inner-interchange-gray.md` | "Settle what the surface may identify" (S65) |
| Independent check of §2 (Proposition 2.2′) and §3 (templates), by a thread other than this one | requested from the coordinator |
| Agda: the missing equation, and the equations of D̃^G at their raw types (standard 9) | "Settle what the surface may identify" (S65) |
| Independent check of Theorem HSS | requested from the coordinator; not an input here |
