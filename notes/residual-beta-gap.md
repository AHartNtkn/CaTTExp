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

## 4. What is left

- **(Q):** proved (§3.1). The outbox prompt is withdrawn unsent.
- **The kernel statement of (CEN) as a (SLOT-coh) form.** Its device is F_mm with central contractible colours, and its soundness needs (Q) and the central-colour analogue of §2.6 (T0). Owner: this thread.
- **If (Q) fails:** keep β at both gaps, with the tie β₂ ≅ gt(β₁) stated as a coherence only where gt is defined. Or move the pair-row derivation so that it uses β₁ only.
