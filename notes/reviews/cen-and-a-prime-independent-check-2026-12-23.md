# Independent reading of the repaired (CEN), and of (a′) by evidence

Reader: thread "Check kernel derivations and research answers", 2026-12-23. This reading is independent of the author, "Settle chapter 8's multimap judgment". Text read: `residual-beta-gap.md` §§3–3.4, spec §8.0 items 1–3 and §8.3, `reviews/gap-transport-check-2026-12-22.md` §§1–4 and `reviews/cen-check-2026-12-22.md` §§2 and 4.

**Verdict: PASSES, with precisions A1–A5.** The repaired (CEN) of §3.2 is sound at argument level. The derivation of κ_n's mark in §3.4 uses neither (a′) nor κ_n's mark, nor anything derived from (a′). So (a′) can leave the kernel once (CEN) is adopted.

## 1. The rule (§3.2, with §3.4 Points 1–2)

- *Soundness.* An `inv` time-slot cell at gap g is a map out of L₁ ⊗ E¹ ⊗ L₂. By (Q) relative to S⁰, it is the same path in Map(⊗L, Z) at every gap. Theorem A over the aspherical node part with these entries gives an essentially unique filler. A head at g′ is that filler, read at g′.
  - (Q) is proved by writing an ∞-groupoid as a colimit of points (§3.1), and that proof is right.
  - The relative form is canonical by naturality, and it is not a contractible choice. §3.1 says this correctly after the first check.
- *The counterexamples are refused.* A loop entry θ : m ≅ m, or two parallel entries, makes a class that is not a pasting context, so T1 refuses it. The g = 1 example is gone.
- *Point 1, k ≥ 2.* |Dᵏ| is Dᵏ pushed out along D^j → E^j at each generator, and L₁ ⊗ – ⊗ L₂ preserves the pushout. So the marks on θ and on all of its faces give exactly the extension. This is right. **A1:** "fully invertible" must be checked on every face of the entry, not only on its top cell. §3.2's definition says this, and the checker's test must too.
- *Point 2, substitution.* The mark premise is gap-independent by Point 1. OK.

## 2. (a′) by evidence: no circularity

The cells l : λ_n ; κ_n ⇛ 1 and r : κ_n ; λ_n ⇛ 1 (gap-transport check §§3–4) use the following inputs. For each, I checked where its mark comes from.

| Input | Source of its `inv` | Uses (a′)? |
|---|---|---|
| β₁, the right row's β at gap 1 | the right-row template, derived from BREP at empty L, R (spec §8.0 item 1) | no |
| β₂ = gt(β₁), and (GT) | (CEN) heads, over Π = {m, m′, θ : m ≅ m′}, which T1 accepts | no |
| the left row, the right row's cut (GB-cut_{r,1}) | rows derived from BREP (§8.0 item 1). Λ of an `inv` cell is `inv` | no |
| INIT's higher clause on the `inv` cylinder θ | the clause itself, with components from the left row, INIT and lim's β | no |
| lim's β (π ∘ κ ≅ ρ(e^r)), L's `uni` | the lim rules | no |

- κ_n occurs in l and r only as a whiskering argument. Whiskering an `inv` cell by any map is `inv`, and no step asks for κ_n's mark.
- **A2 (the one way to make it circular).** Spec §8.0 says that the *shape-pair row* and (GB-probe) are derived from (a′). The chain above uses neither of them, only the right and left rows and the right row's cut. This must stay so. If the left row or (GB-cut_{r,1}) were ever re-derived through the shape-pair row, the derivation of κ_n's mark would become circular. Spec §8.0 should record that κ_n's evidence uses only the item-1 rows.
- After (a′) is removed, the shape-pair row and (GB-probe) must take κ_j's mark from this evidence. §3.3's audit already shows that they use only the inverse data (Lemma EP). So they do not depend on the mark at all, and the order of derivation is: BREP rows, then (CEN), then κ_n's evidence, then the shape-pair row and (GB-probe). It has no loop.

## 3. Precisions

- **A3.** The mark is derived as evidence, by inv(κ_n; λ_n, λ_n, l, r; e_l, e_r), not by `!`. Users get it through `can`. The elaborator must insert this evidence wherever (a′) used to fire (`kernel-shortcuts.md` row 6). This is a change in the judgment where the mark is found, not in what holds.
- **A4 (S101).** If marks become t ≡ u, the same l and r feed the one rule from finite inverse data. So the result does not depend on how S101 is decided.
- **A5.** §3.2's open comparison (the gt-built ε against Lemma R's pasted ε) concerns joining two choices. It is not used in deriving the mark, and it stays with its existing owner (`chosen-cells.md`, (SLOT-coh)-against-BREP row).
