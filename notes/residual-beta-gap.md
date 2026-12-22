# The gap of the right residual's β: one primitive for both (S40)

*Thread "Settle chapter 8's multimap judgment", 2026-12-22. This is by argument; nothing is formalized. The finding comes from `reviews/gap-transport-check-2026-12-22.md` §1.*

## 0. Result

- **β at gap 1 (before A) is the native one.** It is what the universal property of C/A gives. The object-level universal property, applied to W ⊗ ⟦D¹⟧, already fixes the cells of maps W → C/A as multimap cells at gap 1. β at gap 2 (after A) is not a second universal property. It is the transport of β₁ along a path, and it makes sense only because β is `inv`.
- **Proposal: one primitive, (CEN), "invertible time slots are central".** An `inv` cell between multimaps at one gap is moved to any other gap by a coherence. In terms of slots, an input marked as an `inv` time slot commutes with its neighbours.
  - With (CEN), β₂ := gt(β₁) is derived, so there is no second chosen cell and no tie law to state.
  - (GT) is derived at every A.
  - (a′) becomes a theorem: by the review's §4, (GT) together with both β's gives (a′).
- **Soundness rests on one semantic fact, (Q).** It is posed in `conjectures/outbox/gray-tensor-groupoid-factor.md`: for an ∞-groupoid K, X ⊗ K ≃ X × K ≃ K ⊗ X, naturally and relative to K's points. A targeted search did not settle it. The pseudo-Gray analogue for 2-categories is classical (Gordon–Power–Street): the comparison A ⊗_p B → A × B is a biequivalence.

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

**Soundness, given (Q).** We need L₁ ⊗ E¹ ⊗ A ⊗ L₂ ≃ L₁ ⊗ A ⊗ E¹ ⊗ L₂ relative to L₁ ⊗ S⁰ ⊗ A ⊗ L₂, where S⁰ is the set of endpoints. By (Q):

  E¹ ⊗ A ≃ E¹ × A ≃ A × E¹ ≃ A ⊗ E¹,

all relative to S⁰. Tensoring with L₁ and L₂ preserves equivalences. Uniqueness up to contractible choice holds because E¹ is contractible relative to its endpoints.

## 4. What is left

- **(Q):** outbox, ready to send.
- **The kernel statement of (CEN) as a (SLOT-coh) form.** Its device is F_mm with central contractible colours, and its soundness needs (Q) and the central-colour analogue of §2.6 (T0). Owner: this thread.
- **If (Q) fails:** keep β at both gaps, with the tie β₂ ≅ gt(β₁) stated as a coherence only where gt is defined. Or move the pair-row derivation so that it uses β₁ only.
