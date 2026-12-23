# Check of `without-fibration-types.md` §3: the model without tests at points

*2026-12-23, ledger E28, E32. By "Verify the repaired inner interchange proof", at the author's request. By hand, argument level. Only §3, and the last column of the table in §2.*

**Correct, with one precision (M1).** The kernel without (G-abs) and without the fibration types does not derive (W), (EQ-pt), (INV-pt), Lemma GM, cells over a groupoid, (GLB), Theorem C or (T-hom-pt).

## The model

𝒦 = Fun({0 → 1}, Cat_ω), points of X = points of X₀.
- *FULL.* F := (S → L₁).
  - (FULL-uni): h : W → L lands in F iff the points of W₀ go to S, which is what the premise at a generic point says.
  - (FULL-lift): at 0 the boundary of a cell W₀ ⊗ Dᵏ⁺¹ → L₀ contains all its points, and S spans a full subcategory. At 1 there is nothing to show.
  - (FULL-form): S is closed under paths, since Π is a property. If L and Π depend on Γ, F is formed for each point of Γ, so the rule is stable under substitution.
- *∅* is (∅ → ∅), and it is strict. B = (∅ → ⊤) is a different object without points.
- *The other rules* have generic objects, or generic cells of generic parameter objects, in their premises, and not generic points. I checked (MIX-intro) and (GRPD-intro) for this. With X := ⊤ and X := ΣA only, which is (GLB), they fail at B.

## The failures

| Statement | At B |
|---|---|
| (W), Lemma GM | ∅ → B is monic between groupoids, the fibres at all points of B are contractible because there are none, and it is not invertible |
| (EQ-pt) | the same map is fully faithful: both sides of the comparison are ∅, as ∅ × ∅ is a factor |
| (INV-pt), Theorem C, (GLB) | a cell between maps B → Z is a cell of Z₁. There is no map from ⊤, a globe or ΣA to B, since each of these has a point at 0 |
| (T-hom-pt) | (∅ → S²) has no points, and S² is not 1-truncated |
| (G-abs) | the vacuous datum for ∅ → B would give a section |

It also refutes Lemma E of `derive-connections-check-2026-12-23.md` §3 in the new kernel: B has no points and is not ∅. That lemma used the test of `dist` at points.

## The rows marked "true"

(CORE-tail), (CORE-grpd), the k-cores and the target clause are true, because Core(Y) and T_k(Y) are limits and initial algebras and are computed at 0 and at 1 separately. None of them is a full sub-object.

**M1.** A former that contains FULL says something about the points of X₀ only. `linv_p` is of this kind: V_d(C) = Full([⟦Dᵈ⟧, C]; Inv) is the whole cotensor at 1. So (∅ → I) carries `linv_2`, although I has an arrow that is not invertible. For (T-init) this does no harm that I can find, since the label then imposes nothing at 1 on the initial algebra either. But "true" for (T-init) with free sorts carrying `linv_p` means true with this weak reading. The note should say so.

## What it means for the choice of rules

The model shows independence. It does not show that the lost results are wanted. That has to come from their uses, as for O3 in §5 of the note.
