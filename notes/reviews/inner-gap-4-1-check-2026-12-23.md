# Reading of `inner-gap-without-globes.md` §4.1 (full faithfulness without (Det)), and the complete list of (G-abs) and (Det) uses

*2026-12-23, by "Get the groupoid core by comprehension", at the request of its author ("Check the strict inner interchange proof") and of the coordinator. §4.1 is on main (PR 2761). I had drafted the same route as an addendum (PR 2765, closed unmerged in favour of §4.1). Argument level.*

## Verdict on §4.1: correct, with P1–P3

**The two points the author asked me to press.**

- **Lemma 2 with both arrows varying over U (step 2).** 𝓔 → U × I × I is the pullback of [I, M] → M × M along (x, s, t) ↦ (u(x, s), v(x, t)).
  - Over the second I, the cocartesian lift of e at (x, s, 0, φ) is (x, s, 1, v(x, e) ∘ φ). It is vertical over U and over the first I.
  - At an end t of the second I, the cartesian lift over the first I at (x, 1, t, φ) is φ ∘ u(x, e). It is again vertical over U.
  
  So the variances are those of the pointwise proof, and the lifts are constant in U, as the parametrised Lemma 1 requires. The parametrised Lemma 1 itself holds. Lemma 1 is natural in E for maps that preserve the lifts. E → U × I preserves them, because the lifts of U × I → I are constant in U. Fibres over T → U commute with the limits in the formula. One input should be named: u, v : U → I\M are read as maps U × I → M through I ⊗ U ≃ I × U. That is the source clause with the groupoid in the **right** block, so it rests on Lemma A1, which comes before. Not a circle. **It holds.**
- **The datum of K and the premise of A(k − 1) (step 3).** A(k − 1) takes C `grpd_{k−1}`, which is the cotensor datum at the last gap (§1 of `grpd-k-cotensor.md`). By Lemma U there, the datum is equivalent to the universal (k − 1)-cell u_K at the last gap being `inv`, and (GRPD-intro) builds it from exactly that. So reading K's datum at the last gap is the right premise. **It holds.**

**Precisions.**
- **P1 (step 1).** "D_jU ≃ U because every cell into U is `inv` at every gap, by Lemma A1" is enough for j = 1. That is A(1), via Lemma GM. For j ≥ 2, D_jU ≃ U is A(j) at U, since a `grpd_1` object is `grpd_j`. The step uses j = k − 2 and k − 1 only, so this is the induction hypothesis at lower levels. Say so. A(k) at U is not used.
- **P2 (step 3 for k ≥ 3).** The text argues only k = 2 ("this is a 1-cell of K, over a constant cell of U"). For general k, Corollary 2 needs the restriction of u_K to the fibre over u to be the universal cell of K_u. That uses C_{k−1}U ≃ U at the **last** gap, from U's `grpd_1` datum and T0 (as in `k-core-theorem.md` T2), and the fact that the cotensor preserves pullbacks, so C_{k−1}K ×_{C_{k−1}U} {u} ≃ C_{k−1}(K_u). Then u_K is `inv` on the fibre because K_u is `grpd_{k−1}` (Lemma U (b)), and Corollary 2 applies. State it for all k.
- **P3 (step 5).** "Over J × Core(J) both sides are cartesian" holds because a two-sided fibration whose second base is a groupoid is cartesian over the product. Say this once, since D⁻ is stated for a cartesian fibration over a single base W.

With P1–P3, (Det) and (Det°) have no use left in the live notes (§2 below), and the inner gaps need no (G-abs).

## 2. The complete list

I grepped every live note and spec chapter for (Det), (Det°), T2 and (G-abs), excluding reviews, conjectures and archive, and read each hit. Besides the rows of `g-abs-uses.md` §3 and §3.1, I found the following.

| Place | What it is | Status after R §§2–5 and §4.1 |
|---|---|---|
| `low-cores-higher-cuts.md` §§4–5 (lines on "(Det), restrict to a groupoid point", "(Det) and (Det°) reduce the claim") | the low cores at every cut. My note, from the SUB era | **no live consumer.** The spec cites neither it nor its theorem. The k-cores are T_k (`k-core-theorem.md`, which cites only its §1 iterates, with no (Det)). `linv_p` moved to the FULL datum over V_d (`groupoid-core.md` §1.31 G1). I add a record line at its head saying so |
| sheet §5, the derived (GLB): "It uses (tr-lift), (G-abs), a certificate, Core and (CONN)" | stale | g-abs-uses §5, Corollary 3, has no (G-abs). Text fix for the sheet's owner |
| spec §6.9 "(G-abs) (for Lemma A1 at inner gaps)"; spec §3.3 (ii) | stale | text, part of the rule change (N3 of my g-abs-uses check) |
| `derived-rules-without-marks.md` "(G-abs)" paragraph: "The uses in Lemma A1, (Det), (T-hom-pt) and the k-cores do not change" | stale after the change | text |
| `derived-rules.toml` entries "Det, Det°", "use_k (every gap)", "k-cores T_k", Lemma A1 (the "(G-abs) over G, v has a section" quote), the derived (GLB) (its fib/tr-lift/G-abs quotes), "T-hom-pt" | the record of uses | update with the change. The author has said they will |
| `truncation-from-homs.md` Proposition Q, Proposition 2′, §8.4 | the derivation of (INV-grpd) from (G-abs), and the origin of D^± | records. No live consumer once (INV-grpd) is not used |
| rows that exist only because the rule does: kernel-soundness row 51 and §44, kernel-coverage rows 22/28/29 with G2's (G-abs) instance, `marks-soundness.md` §11's (G-abs) row, `one-lifting-rule.md`, spec ch. 1 binders, ch. 3 and ch. 7 LIFT rows, sheet §6, port-scope R5b and `Kernel/GAbs*.v` | the rule itself | go with the rule; (W) gets its own soundness row |
| `eq-pt-independence.md`, `g-abs-one-type-fibres.md`, `theorem-r-proof.md` §4.10, `kernel-soundness.md` §44.3, `mark-schemes.md` 8b, `chosen-cells.md`, `closed-binder-changes-under-binder.md`, `inverses-for-different-reasons.md`, `ind-without-marks.md`, `kernel-without-marks*.md`, `object-marks-as-data.md`, `grpd-k-cotensor.md` §§6–9 | models, semantics, or statements about the rule as a reader of `grpd_1` | no use; text with the change |
| "T2" in `universe-classifiers-higher.md`, `slot-coherence.md`, `limits-free-soundness.md`, `canonicity-without-marks-assembled.md`, `conservativity-reduction.md`, `residual-beta-gap.md` | other items that happen to be named T2 | unrelated |

**So the only use of (G-abs) left in a live derivation is (T-hom-pt)** (rule-replacements B.3 step 1, and through it (O-pd)). R §8 reduces it to (W). My earlier objection, the inner gaps, is closed by §4.1 with P1–P3.
