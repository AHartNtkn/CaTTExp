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
- (CEN) was first stated over a device with a central colour E¹. That version was unsound and is replaced in §3.2.
- The kernel form, as repaired in §3.2, reads `inv` time-slot entries as cell entries of Theorem A, with their gaps forgotten.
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

restricts on K₀ to the same composite for K₀. For K₀ = S⁰ ⊂ E¹ = K that is the evident identification. The equivalence is canonical because it is natural, and that is what makes gt well defined. *Corrected after `reviews/cen-check-2026-12-22.md` §1:* an earlier sentence here said the space of such equivalences relative to S⁰ is contractible. That is false. The self-maps of Z × E¹ relative to S⁰ form Ω_id Map(Z, Z), which for Z = BG is the centre of G.

*Remark.* This is consistent with the known criterion that "A is a space iff A ⊗ I → A × I is an equivalence" (`conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md`), where I is the interval, which is not a groupoid.

**Soundness of (CEN).** We need L₁ ⊗ E¹ ⊗ A ⊗ L₂ ≃ L₁ ⊗ A ⊗ E¹ ⊗ L₂ relative to L₁ ⊗ S⁰ ⊗ A ⊗ L₂, where S⁰ is the set of endpoints. By (Q):

  E¹ ⊗ A ≃ E¹ × A ≃ A × E¹ ≃ A ⊗ E¹,

all relative to S⁰. Tensoring with L₁ and L₂ preserves equivalences. The choice is canonical by naturality of (Q). It is not a contractible space of choices (§3.1).

## 3.2 The kernel statement of (CEN)

**Cells at a gap, in the kernel.** A cell at gap g of a multimap type (L ▸ Z), with L = L₁ L₂ and |L₁| = g, is a multimap

  θ : (L₁, ⟦D¹⟧, L₂ ▸ Z),

with faces ∂₀θ, ∂₁θ : (L ▸ Z), the restrictions along the endpoints of ⟦D¹⟧. It is `inv` when it carries the `inv` mark, which by the evidence layer means that it extends along D¹ → E¹. A k-cell at gap g is a multimap with ⟦Dᵏ⟧ at g. It is *fully invertible* when it and every cell of its boundary are `inv`.

**The rule (repaired after `reviews/cen-check-2026-12-22.md` §2).** (CEN) is (SLOT-coh) under SC_gen of §2.6, with **the gaps of `inv` cell entries and of `inv` heads forgotten**.
- A time-slot entry θ : (L₁, ⟦Dᵏ⟧, L₂ ▸ Z), fully invertible, at any gap, counts as the cell entry ∂₀θ ≅ ∂₁θ of Theorem A.
- §2.6's asphericity test (T0 to T2) runs on the node part **together with these entries**.
- A head may be placed at any gap g′, and its faces are checked as in SC_gen.

**Refused.**
- A directed cell, or a cell whose boundary has a directed cell, since moving it would move a directed boundary (spec §8.3, B = C = D¹).
- Any Π whose node part together with its time-slot entries is not aspherical. Examples are a loop entry θ : m ≅ m, and two parallel entries θ, θ′ : m ≅ m′.

**Why the first version was unsound.** §3.2 first used a central colour, contractible relative to its endpoints, and tested only the node part. Then a loop entry θ : m ≅ m gave a head θ ⇒ 1_m. With Z = BG and θ a non-trivial g ∈ G, that head says g = 1.

**Soundness.**
- By (Q) relative to S⁰ (§3.1), an `inv` time-slot cell at gap g is a path in Map(⊗L, Z), and the path is the same at every gap. So it is a cell of the core of the multimap object, which is Theorem A's notion of a cell entry (Lemma T).
- Theorem A then gives an essentially unique filler, because the presented operad is aspherical. A head at gap g′ is that filler, transported to g′ by (Q).
- (Q) also says that reading a gap-g′ cell as a core path agrees with reading it at gap g. So soundness is Theorem A plus (Q). ∎

**Instances.**
- gt_{g,g′}(θ) for every entry θ that passes, together with its inverse laws and its composites.
- β₂ := gt(θ)[p ↦ e^r ∘ (Λt, 1), θ ↦ β₁], over Π = {p, t, θ : p ≅ t at gap |Φ|}. Here O⟨Π⟩ identifies p with t and is aspherical (T1). β₂ is a substitution instance of a (K) head, so it is not a second chosen cell, and Agda's `betaTy` can retire.
- The cells (GT) needs at every A, data inputs included.

**One open comparison.** This is not new: it is `chosen-cells.md`'s open (SLOT-coh)-against-BREP row, extended to (CEN). Lemma R builds the pair-row ε with R = (W) by pasting. The question is whether that ε and the gt-built cell are joined, since (K) joins heads and not a head and a BREP composite.

**Consequences** (from `reviews/gap-transport-check-2026-12-22.md` §4):
- η for the right residual uses β₁.
- The pair row with R = (W) uses β₂ = gt(β₁).
- From (GT) and both β's, κ_n gets a two-sided inverse up to `inv` cells. That is (a′) **as an equivalence, not as the mark** (`reviews/cen-check-2026-12-22.md` §4). The kernel has no inv-intro rule, and spec §3's saturation theorem rules one out.
- The mark is read by:
  - (OP-inv) and (INV-fac) through terms containing κ_n;
  - FULL predicates;
  - the `inv`-entry tests of (SLOT-coh) and (CEN);
  - possibly the derivations of (GB-probe) and (lhom).
- So (a′) can retire only if an audit shows every consumer uses only the inverse data. Otherwise it stays as a mark clause, justified by (CEN). The audit is owned here.

**Status.** Argument level. The first version was checked in `reviews/cen-check-2026-12-22.md`, and the repair above follows that review's §2. The repaired form is not yet rechecked. It is not adopted in the spec: adopting it would retire (a′) as a primitive, so it waits for an independent check. There is no Agda, because of the move to Rocq.

## 3.3 Audit: who reads (a′)'s mark

This follows `reviews/cen-check-2026-12-22.md` §4. Each consumer of (a′) in the adopted kernel (S1), and what it uses:

| Consumer | What it uses |
|---|---|
| GB-probe and the probe-pair row at every disk pair (`chapter8-brep.md` §7.9, Lemma C, both gaps) | κ_j "is an equivalence of objects", transported by Lemma EP (§4.1), which takes e, e′ and the invertible θ, θ′, which is inverse data. L_m(κ_n) uses only that a limit preserves equivalences. **No mark.** |
| (lhom) at higher levels (spec §8.3) | Through §7.9. **No mark.** |
| (MIX-intro)'s sq(t; a, b) | The derived probe-pair row at D¹ ⊗ D¹, so through §7.9. **No mark.** |
| `marks-soundness.md` §4.5, `groupoid-core.md`'s model checklist | Soundness of the clause itself, not a use of it |
| S2^cl's probe templates (`residuals-unary.md` §9.1) | A presentation that is not adopted. It would need the template, not the mark (cen-check §4) |
| `Binder/BrepGBMark` (Agda) | Encodes (a′) as a mark clause. Retiring it would be a Rocq-side change |

**User terms.** Any term containing κ_n gets its `inv` mark through (OP-inv), (INV-fac) or FULL only if κ_n is marked. With (CEN), κ_n has explicit inverse data, but by spec §3's saturation theorem the mark cannot be recovered from that data.

**Decision (2026-12-22, superseded by §3.4).** (a′) stays a mark clause.
- Removing it would shrink the mark judgment on user terms. Standard 4 says to keep the more general kernel.
- Its content is now justified by (CEN): κ_n is an equivalence by derivation. So (a′) is the mark on a map already shown to be invertible, like the clauses A1 and C1′.
- Spec §8.0 item 3 records this. If the project later wants fewer primitives, this table is the list of what to change.

## 3.4 Recheck of the repaired (CEN), and (a′) by evidence (2026-12-23)

*By this thread, which wrote §3.2, so this is **not an independent reading**. It compares §3.2 with the repair that `reviews/cen-check-2026-12-22.md` §2 prescribes, and closes two points that the check did not cover.*

**§3.2 is the review's repair, word for word in content.**

| Review §2 asks for | §3.2 |
|---|---|
| (SLOT-coh) under SC_gen, with the gaps of `inv` entries and `inv` heads forgotten | yes |
| a time-slot entry θ counts as the cell entry ∂₀θ ≅ ∂₁θ | yes |
| the asphericity test runs on the nodes together with these entries | yes |
| the central colour is dropped | yes |
| directed cells, and cells with a directed boundary, are refused | yes |
| a head at g′ is the (Q)-transport of the essentially unique path | yes |

The loop entry and the parallel pair, which were the check's counterexamples, are now refused by T1: a loop or two parallel cells make a class that is not a pasting context. With cells between composites, (R2) refuses the loop, since a rule l → l is not strictly oriented.

**Point 1, k ≥ 2: "fully invertible" gives a core cell at every gap.** The check states (Q) relative to S^{k−1} ⊂ E^k but does not say why a fully invertible k-cell at gap g is a map out of L₁ ⊗ |Dᵏ| ⊗ L₂.
- |Dᵏ| is Dᵏ with all its generators inverted, a pushout of Dᵏ along maps D^j → E^j, one for each generator.
- L₁ ⊗ – ⊗ L₂ preserves colimits. So L₁ ⊗ |Dᵏ| ⊗ L₂ is the pushout along the maps L₁ ⊗ D^j ⊗ L₂ → L₁ ⊗ E^j ⊗ L₂.
- An extension along each of these maps is exactly the `inv` mark of θ's j-face as a gap-g cell.
- So full invertibility, the mark on θ and on every cell of its boundary, gives L₁ ⊗ |Dᵏ| ⊗ L₂ → Z. By (Q) that is a k-disk in Map(⊗L, Z), the same at every gap. The rest is the check's argument. ✓
- The entry's faces are the gap-g cell type's own faces, which are terms over earlier entries. So no shape point of ⟦D¹⟧ appears in a boundary term, and §2.6's boundary condition (bare heads only) holds.

**Point 2, substitution.** A substitution must send each `inv` time-slot entry to a cell with the `inv` mark at the same gap, as for every marked entry. A cell marked at gap g is then a core path at every gap, by Point 1. So the mark premise does not depend on the gap at which the substitution's value is typed. ✓

**Verdict.** The repaired (CEN) holds at argument level, with Points 1 and 2 added. An independent reading is still needed before the spec adopts it.

**(a′) now follows as a mark, by evidence.** The check's §4 and §3.3 above said that (a′) follows only as an equivalence, because the kernel had no inv-intro. That is no longer so. The evidence layer (spec §3.7) has inv-intro, `inv(t; s, s′, l, r; e_l, e_r)`, checked by the checker.
- With (CEN), the chain of `reviews/gap-transport-check-2026-12-22.md` §§3–4 gives λ_n with l : λ_n ; κ_n ⇛ 1 and r : κ_n ; λ_n ⇛ 1. Both are composites of `inv` cells: β₁, gt(β₁) (a coherence-case head), INIT's higher clause, lim's β and L's `uni`. So they have evidence e_l and e_r by (OP-inv) and `can`.
- Hence Γ ⊢ κ_n inv by inv(κ_n; λ_n, λ_n, l, r; e_l, e_r), for every n and C. This is a derived schema in n, as other derived rules are.
- The saturation theorem (§3.7) is about the evidence-free judgment `!`, not this one.
- *What changes for users.* A term containing κ_n gets its mark through `can`, with κ_n's evidence as an argument, rather than through `!`. Every consumer listed in §3.3 reads marks with evidence. So no mark is lost, only the bare `!` form, and the elaborator can insert the evidence (`kernel-shortcuts.md` row 6).

**So (a′) can leave the kernel as soon as (CEN) is adopted.** *Done 2026-12-23: (CEN) passed its independent reading (`reviews/cen-and-a-prime-independent-check-2026-12-23.md`) and is adopted in spec §8.0 item 3. (a′) is removed.* Its mark is derivable, and no derivation needs it as a primitive.

## 4. What is left

- **(Q):** proved (§3.1). The outbox prompt is withdrawn unsent.
- **The kernel statement of (CEN)** is in §3.2. It needs an independent check before it is adopted in the spec and (a′) is retired. Owner: this thread.
- **If (Q) fails:** keep β at both gaps, with the tie β₂ ≅ gt(β₁) stated as a coherence only where gt is defined. Or move the pair-row derivation so that it uses β₁ only.
