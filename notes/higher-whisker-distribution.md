# Pure conservativity for higher whisker distribution (D_j)

*2026-12-23, thread "Settle what the surface may identify", ledger S66. It extends the whisker-distribution resolution (`whisker-distribution-resolution.md`, "WD-res" below), which covers (D₀). [in-house, argued; checked in `reviews/higher-whisker-distribution-check-2026-12-23.md`, PR 2520: the plan is right, with the repairs E-1, G-1 and W-1 applied below]*

## 0. Statement

**(D_j)**, for j ≥ 1: whiskering by a cell θ **of dimension j + 1** at cut j distributes over composition at a higher cut k > j. On both sides:

  θ ∗_j (X ∗_k Y) ≈ (θ ∗_j X) ∗_k (θ ∗_j Y),  (X ∗_k Y) ∗_j θ ≈ (X ∗_j θ) ∗_k (Y ∗_j θ).

*Why it is wanted.* With (D_j) for all j ≥ 1, the normal form (NF) of V_∞ holds as first stated, in every dimension (§11 of `conservativity-reduction.md`, "(NF) and (NF′)"). For example, θ ∗₁ (α ∗₂ β) and (θ ∗₁ α) ∗₂ (θ ∗₁ β) are identified, and the user no longer writes that comparison.

*The dimension of θ (W-1).* For dim θ > k the right-hand side (θ ∗_j X) ∗_k (θ ∗_j Y) is not even composable, so the rule is stated only for dim θ = j + 1. This is also the one feature of 1-cell letters that WD-res uses: letters have dimension cut + 1. In a cut-j list, higher cells are slots.

*Soundness.* Every instance lies inside one hom, because j ≥ 1. In 𝔉 the homs are strict, so (D_j) holds in 𝔉 and in V_r. It is functoriality of whiskering and uses no interchange.

*What is to be proved.* The analogue of WD-res for the word operad Q^D, which is Q with (D_j) imposed for all j ≥ 1. One needs a simplicial operad K^D → Q^D with (K1)–(K4) of WD-res §0. The rest of AU §§5–6 then goes through unchanged, as in WD-res §6. That gives pure conservativity of ≈ + (D_j) over the kernel, in the same sense as for (D₀).

## 1. What carries over unchanged

**Actions at every cut.** In Q^D, a single-slot list at cut j, [a ∘ b]_j, is the whisker a ∗_j – ∗_j b. So it acts on lists at higher cuts, as the cut-0 actions of WD-res act on all lists.
- *Labels.* No new label type is needed. A formal action at cut j **is** a single-slot formal list at cut j. The cut-0 actions are the case j = 0, where there are no multi-slot lists.
- *Presentations.* A presentation is h₀ ∘ h₁ ∘ … ∘ h_m ∘ p. Here p is a list at cut i, and each h_l is an action at cut j_l, with j₀ < j₁ < … < j_m < i. So the lower cuts are outermost.
- *Charts.* The chart is h₀ ∗_{j₀} (h₁ ∗_{j₁} (… ∗ J_p)). It is a pasting context, because a composite at cut i has globular boundaries below i.
  - The other order is not a pasting context: a cut-j′ letter would have a composite as its boundary. So a letter of a higher cut stands above a lower one only as a separate vertex.
  - When a cut-j letter a passes below a cut-j′ piece [b ∘]_{j′}, with j′ > j, the piece becomes [a·b ∘]_{j′} and a goes on into the slot. This is WD-res's sliding, with h·a read at cut j.
- *Formal facts.* Positivity and additivity of the weight w (WD-res §1), freeness of the nerve (Lemma 2), and the chart compatibilities (Lemma 1) are formal. They hold for the new presentations by the same proofs, since each one only uses that labels are formal words and that the charts are pasting contexts.

## 2. What is new: entries between two slots

At cut 0 there are no multi-slot lists. So in WD-res every letter has exactly one slot to go into. At a cut j ≥ 1 that is no longer true.

> **Example.** ω = [∘ b ∘]_j (Z, W), with Z and W lists at a cut k > j. In Q^D,
>
>   ω = [∘ ∘]_j ([∘ b]_j Z, W) = [∘ ∘]_j (Z, [b ∘]_j W).
>
> So b can be distributed into Z, as a right whisker, or into W, as a left whisker. The two fully distributed trees are different, and neither is a refinement of the other.

**What this breaks in WD-res §4.**
- *The terminal object of F₀.* F₀, the part where every letter has passed every piece, now has one component for each choice of sides. So it has no terminal object.
- *Lemma 7.* Take the vertex v = [∘ b ∘]_j(Z, W), which has a chart, J_Z ∗_j b ∗_j J_W. Its set D(v) of refinements in which b has passed a piece splits into two disjoint parts: b passed into Z, and b passed into W. No refinement has b on both sides, and the order never moves b across. So D(v) ≃ S⁰, and Proposition 6 does not apply at v.

Both failures are expected. The vertices v of this kind are exactly the cells that join the components of the side choices.

**Restricting to one side fails.** Suppose one fixes a side, for example "an entry between two slots always goes into the slot on its right". Then 𝒟(ω) falls apart. The tree [∘ ∘]_j([∘ b]_j Z, W) is still an object over ω, but the morphism joining it to the undistributed tree is forbidden. So it is connected only to the "b into Z" side. A restriction that depends on the neighbours of a vertex is also incompatible with grafting. So the gluing vertices have to stay.

## 3. The repair: generalized vertices and the side poset

**Generalized vertices.** Allow as a vertex any cut-j list p whose slots hold presentations at higher cuts, or inputs, together with outer actions as in §1. Its chart is the composite of the charts, which is a pasting context.

**Identity slots (E-1).** An identity slot is not inert: [∘ b ∘]_j(1_z, W) ≈ [z b ∘]_j(W) by (U). So the number of gaps depends on the presentation. A(ω) is read on a normal form **without identity slots**, and σ applies the same removal to each tree. It stays monotone.

**Side data.** Look at a gap of p between two consecutive slots whose contents are both at higher cuts. Say it holds entries e₁ … e_m. In any refinement, a prefix e₁ … e_a has passed into the left slot, a suffix e_{b+1} … e_m has passed into the right one, and e_{a+1} … e_b are still in a list at cut j. The entries cannot cross one another. So the state of the gap is an interval [a, b] ⊆ [0, m], and it is fully decided when a = b.

Order the states by inclusion. Every morphism t → t′ of 𝒟^D(ω) shrinks or keeps every interval. This gives a functor σ : 𝒟^D(ω) → A(ω), where A(ω) is the product, over the gaps of the normal form of ω, of the interval posets Int[0, m].

**Theorem 3^D [argued].** N𝒟^D(ω) is contractible for every operation ω of Q^D.

*Proof plan.*
1. **A(ω) is contractible.** Each Int[0, m] has the greatest element [0, m], and so does the product.
2. **Fibers.** For an assignment s ∈ A(ω), let 𝒟_s be the trees with σ(t) = s exactly. Then 𝒟_s is contractible. In 𝒟_s, every decided entry is a letter of a fixed slot, and every undecided entry stays an entry of its cut-j list and never passes. So WD-res §4 applies verbatim, with the letters of §1:
   - Lemmas 4 and 5, and Proposition 6, with Φ counting letters of all cuts;
   - Lemma 7 for the presentations of §1, each of which has a unique slot for each letter;
   - the terminal object of F₀, now the normal form of ω with the sides s.
3. **Gluing (corrected, G-1).** The first version said that the part below t with strictly smaller states is the boundary of a product of intervals, so a sphere. That is false from b − a = 2 on: the proper subintervals of [0, 2] form a path, which is contractible. Strict fibres alone do not give Theorem A. Instead, for t and s′ ≤ σ(t) there is a **greatest** t′ ≤ t over s′, obtained by passing exactly the entries that s′ decides, at the outermost level. The map t ↦ t′ is monotone. It retracts the comma category s′ \ σ onto 𝒟_{s′}, which is contractible by step 2.
4. **Conclusion.** By the dual form of Quillen's Theorem A, σ is a homotopy equivalence. So N𝒟^D(ω) ≃ N A(ω) ≃ pt.

**Consequence.** K^D, the nerve of 𝒟^D, is free (Lemma 2 is formal) and has charts. Its map to Q^D is a weak equivalence on every profile. With AU §§5–6 as in WD-res §6, ≈ + (D_j), for all j ≥ 1, is purely conservative in the same sense as ≈ with (D₀).

## 4. What a check should test

1. Step 2 of the plan: that WD-res's Lemmas 4 and 7 hold for presentations with actions at several cuts, ordered as in §1, including a cut-j letter passing a cut-j′ piece.
2. Step 3: that the part below t is exactly the boundary of the product of intervals, also when an undecided entry sits next to a slot whose content is itself still being refined.
3. That A(ω) is well defined: that the gaps and their entries are invariants of ω in Q^D, read on its normal form.
4. **Mechanical.** Extend `tools/researcher-checks/whisker-distribution-resolution-2026-12-22/drops.py`:
   - with a second cut, so that a list at cut j can hold lists at cut k > j and single-slot lists act on them;
   - to compute the reduced homology of N𝒟^D(ω) directly, for small ω, including [∘ b ∘]_j(Z, W) and gaps with two entries.

   - with the cases the check asks for: an identity slot, [∘ b ∘]_j(1_z, W) (E-1), and gaps with two entries.

   **Done 2026-12-23** (`tools/researcher-checks/higher-whisker-distribution-2026-12-23/dj_fibres.py`, a new script rather than an extension of `drops.py`; it has two cuts, entries, identity slots and Z/2 homology of the order complex). Every case is acyclic, at raw depth 3:

   | ω | trees | reduced homology | control (WD vertices only) |
   |---|---|---|---|
   | [∘ b ∘]_j(Z, W) | 20 | 0 | 7 trees, 0 |
   | [∘ b c ∘]_j(Z, W), two entries in a gap | 16 | 0 | 10 trees, 0 |
   | [∘ b ∘]_j(Z, w) | 8 | 0 | 5 trees, 0 |
   | [b ∘]_j(Z) (same at depth 4) | 3 | 0 | 3 trees, 0 |
   | [b ∘]_j(z ∗_k 1) (E-1) | 24 | 0 | 24 trees, 0 |
   | [∘ b ∘]_j(Z, 1) (E-1) | 8 | 0 | 7 trees, 0 |
   | [∘ b ∘]_j(z ∗_k 1, W) (E-1) | 86 | 0 | 35 trees, 0 |

   Here Z, W are two-slot cut-k lists, and homology 0 means that every reduced Betti number over Z/2 is 0.
   - *Identity slots.* An identity slot must count as part of its vertex, as E-1 says, and not as an input. Read as an input, [b ∘]_j(z ∗_k 1) has a disconnected fibre: 26 trees, with reduced H₀ of rank 8.
   - *Generalized vertices.* The control without them is acyclic too, in every case. So at these sizes they are not needed for contractibility. The proof in §3 uses them, and nothing here says that it must.
   - *Limits of the check.* Homology over Z/2 is evidence for contractibility, not a proof of it. Raw depth is bounded at 3; for [b ∘]_j(Z), depth 4 adds nothing. The enumeration prunes by an entry budget, (entries of the normal form) × (leaves), which is not proved. On cases 1 and 4 the pruned fibres are equal to the unpruned ones (`--check-bound`).

## 5. Interaction with the rest of §11

- With (D_j), (NF) holds as stated, and (NF′) is no longer needed. Lemma T's counts are then read on the leaves of distributed trees.
- (LF) and (N′) concern chosen cells, so they are unaffected.
- Example X and its test are unaffected, since (D_j) adds no interchange.
- Soundness in 𝔉 holds, as stated in §0.
