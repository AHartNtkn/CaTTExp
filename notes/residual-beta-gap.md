# The gap of the right residual's β: one primitive for both (S40)

*Thread "Settle chapter 8's multimap judgment", 2026-12-22. This is by argument; nothing is formalized. The finding comes from `reviews/gap-transport-check-2026-12-22.md` §1.*

## 0. Result

- **β at gap 1 (before A) is the native one.** It is what the universal property of C/A gives. The object-level universal property, applied to W ⊗ ⟦D¹⟧, already fixes the cells of maps W → C/A as multimap cells at gap 1. β at gap 2 (after A) is not a second universal property. It is the transport of β₁ along a path, and it makes sense only because β is `inv`.
- **Proposal: one primitive, (CEN), "invertible time slots are central".** An `inv` cell between multimaps at one gap is moved to any other gap by a coherence. In terms of slots, an input marked as an `inv` time slot commutes with its neighbours.
  - With (CEN), β₂ := gt(β₁) is derived, so there is no second chosen cell and no tie law to state.
  - (GT) is derived at every A.
  - (a′) becomes a theorem: by the review's §4, (GT) together with both β's gives (a′).
- **Soundness rests on one semantic fact, (Q), proved in §3.1:** for an ∞-groupoid K, X ⊗ K ≃ X × K ≃ K ⊗ X, naturally and relative to subspaces of K. The proof is the coordinator's colimit argument, checked here.

## 1. Why β₁ is native

The residual C/A represents: Map(W, C/A) ≃ Mul(W, A; C), naturally in W. Take W = W′ ⊗ ⟦D¹⟧. A cell of maps W′ → C/A is then a multimap (W′, ⟦D¹⟧, A ▸ C), which is a cell at gap |W′|, that is, gap 1.

So once the universal property is stated on objects for every W, the correspondence on cells is fixed at gap 1. A residual whose cells correspond to gap-2 cells would need W ⊗ D¹ ⊗ A ≃ W ⊗ A ⊗ D¹, which fails for lax cells (spec §8.3, B = C = D¹).

So BrepMM's `betaTy`, an ambient 2-cell at gap 2, is sound only because it is `inv`. As a path it is the image of β₁.

## 2. The two suggested single primitives

- **"β with A's shape input at a general gap."** That would be β_g for each gap g, which is again several chosen cells, and they still need a tie. If the tie is a coherence, it is (CEN) restricted to β, so (CEN) is the general form of this suggestion.
- **"Evaluation is an equivalence on multimaps with inputs to its right."** This means e^r ∘ (–, 1_A, 1_R) : Mul(Φ ; C/A) → Mul(Φ, A, R ; C), with R a list. It does not type: C/A absorbs A as the *last* input. With R to its right one gets (C/R)/A, not C/A. Read through (C/R)/A, its β is at the gap before A of (Φ, A, R ▸ C), which is gap 1 again. So this suggestion does not give gap 2 either.

## 3. (CEN)

**Rule.** Let θ be an `inv` cell at gap g between multimaps m, m′ : (L ▸ Z), and let g′ be another gap. Then gt_{g,g′}(θ) is a cell at gap g′ between m and m′. It is `inv`, and it is a coherence: two gt's with the same ends are joined by a gt one dimension up.

The same applies to higher cells whose whole boundary is `inv`. It does *not* apply to higher cells with directed boundaries, where moving the cell would move a directed boundary (review §2).

**As a slot coherence.** A cell at gap g is a multimap (L₁, ⟦D¹⟧, L₂ ▸ Z) with the `inv` mark. The mark means it extends along D¹ → E¹, so it factors as (L₁, ⟦E¹⟧, L₂ ▸ Z).
- (CEN) is (SLOT-coh) over a device in which the colour E¹ is *central*. E¹ commutes past every other input, relative to E¹'s two endpoints.
- The device is F_mm with central E¹-inputs. It stays discrete away from E¹, because E¹ is contractible relative to its endpoints. So the (SLOT-coh) machinery applies with one more generator class.
- Then gt is a head, so it is (K) in `chosen-cells.md`, and it introduces no chosen-cell problem.

**What it derives.**
- β₂ := gt_{1,2}(β₁).
- η and the pair row with R = (W): both of the review's uses are covered.
- (GT) at every A.
- (a′), by the review's §4 (⇐).

**3.1 (Q) and its proof.** Let K be an ∞-groupoid and X an (∞,ω)-category.

*Claim.* The comparisons X ⊗ K → X × K and K ⊗ X → K × X are equivalences, natural in X and K.

*Proof.*
1. The inclusion of ∞-groupoids into Cat_ω has a right adjoint, the core, so it preserves colimits. In spaces, K ≃ colim_{k ∈ K} pt, the colimit of the constant diagram at the point indexed by K itself. So the same holds in Cat_ω.
2. The Gray tensor preserves colimits in each variable, since it has lax internal homs on both sides, and its unit is pt. So X ⊗ K ≃ colim_{K} (X ⊗ pt) ≃ colim_{K} X.
3. Cat_ω is cartesian closed, so X × – preserves colimits. Hence X × K ≃ colim_{K} (X × pt) ≃ colim_{K} X.
4. The comparison X ⊗ – → X × – is natural, and on pt it is the identity of X. So on the colimit it is the identity of colim_K X. The other side is the same. ∎

*Relative form.* For K₀ ⊂ K, naturality of the comparison in the map K₀ → K gives a commuting square. So the composite

  X ⊗ K ⊗ Y ≃ X ⊗ (K × Y) ≃ X ⊗ (Y × K) ≃ X ⊗ Y ⊗ K

restricts on K₀ to the same composite for K₀. For K₀ = S⁰ ⊂ E¹ = K that is the evident identification. The space of such equivalences relative to S⁰ is contractible, because E¹ is contractible relative to S⁰.

*Remark.* This is consistent with the known criterion that "A is a space iff A ⊗ I → A × I is an equivalence" (`conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md`), where I is the interval, which is not a groupoid.

**Soundness of (CEN).** We need L₁ ⊗ E¹ ⊗ A ⊗ L₂ ≃ L₁ ⊗ A ⊗ E¹ ⊗ L₂ relative to L₁ ⊗ S⁰ ⊗ A ⊗ L₂, where S⁰ is the set of endpoints. By (Q):

  E¹ ⊗ A ≃ E¹ × A ≃ A × E¹ ≃ A ⊗ E¹,

all relative to S⁰. Tensoring with L₁ and L₂ preserves equivalences. Uniqueness up to contractible choice holds because E¹ is contractible relative to its endpoints.

## 3.2 The kernel statement of (CEN)

**Cells at a gap, in the kernel.** A cell at gap g of a multimap type (L ▸ Z), with L = L₁ L₂ and |L₁| = g, is a multimap

  θ : (L₁, ⟦D¹⟧, L₂ ▸ Z),

with faces ∂₀θ, ∂₁θ : (L ▸ Z), the restrictions along the endpoints of ⟦D¹⟧. It is `inv` when it carries the `inv` mark, which by the evidence layer means that it extends along D¹ → E¹. A k-cell at gap g is a multimap with ⟦Dᵏ⟧ at g. It is *fully invertible* when it and every cell of its boundary are `inv`.

**The rule.** (CEN) is a form of (SLOT-coh). Its contexts are planar contexts Π (§2.2) that may also contain fully invertible time-slot cells: entries θ : (L₁, ⟦Dᵏ⟧, L₂ ▸ Z), marked `inv`, whose faces are terms over the earlier entries.

The device is F_mm(Π) with one extra colour E, made **central** and **contractible relative to its endpoints**:
- A time-slot cell at gap g has image (⟦∂₀θ⟧, ⟦∂₁θ⟧, g).
- The gap is forgotten: centrality identifies E at all positions.
- Contractibility identifies all fully invertible cells with the same faces.

  SC_cen(Π, A) :⟺
  - Π's node part passes a base test of §§2.2–2.6;
  - A is a fully invertible time-slot cell at some gap g′, or a higher cell between such cells;
  - the faces of A have the same images as the faces of some entry θ of Π, at any gap; at higher levels, the lowest faces;
  - A's heads are allowed;
  - fullness holds as in §2.6.

Every (CEN) head is `inv`, and two (CEN) heads with the same boundary are joined by a (CEN) head one dimension up, so this is (K).

**Instances.**
- gt_{g,g′}(θ) for every θ and every pair of gaps, together with its inverse laws and its composites.
- β₂ := gt_{|Φ|, |Φ|+1}(β₁) for the right residual. The coordinator's "tie" β₂ ≅ gt(β₁) is then the identity, so there is no second chosen cell.
- The cells that (GT) needs at every object A.

**Refused.** A directed cell, or a cell whose boundary has a directed cell: moving it would move a directed boundary (spec §8.3, B = C = D¹). Also refused is a time-slot cell whose faces are not the faces of a given fully invertible entry, so (CEN) gives no new paths between faces.

**Soundness.**
- Let θ be an entry. By the mark, it factors through L₁ ⊗ E¹ ⊗ L₂ relative to S⁰.
- By (Q) relative to S⁰ (§3.1), L₁ ⊗ E¹ ⊗ L₂ ≃ L₁' ⊗ E¹ ⊗ L₂' relative to S⁰, for any other split L₁' L₂' = L₁ L₂. So θ gives a fully invertible cell at g′ with the same faces. The choice is contractible, because E¹ is contractible relative to S⁰.
- A head whose faces are those of an entry is interpreted by this transport. Higher heads are fillers in contractible spaces.
- For a cell Dᵏ with k ≥ 2, the same argument goes through using E^k := the walking fully invertible k-cell, which is contractible relative to its boundary sphere.
- The node part is §2.6's Theorem A. ∎

**Consequences** (from `reviews/gap-transport-check-2026-12-22.md` §4):
- η for the right residual uses β₁.
- The pair row with R = (W) uses β₂ = gt(β₁).
- (a′) follows from (GT) together with both β's, so (a′) becomes a theorem. Spec §8.0 item 3 could then list it as derived.

**Status.** Argument level, not yet reviewed. It is not adopted in the spec: adopting it would retire (a′) as a primitive, so it waits for an independent check. There is no Agda, because of the move to Rocq.

## 4. What is left

- **(Q):** proved (§3.1). The outbox prompt is withdrawn unsent.
- **The kernel statement of (CEN)** is in §3.2. It needs an independent check before it is adopted in the spec and (a′) is retired. Owner: this thread.
- **If (Q) fails:** keep β at both gaps, with the tie β₂ ≅ gt(β₁) stated as a coherence only where gt is defined. Or move the pair-row derivation so that it uses β₁ only.
