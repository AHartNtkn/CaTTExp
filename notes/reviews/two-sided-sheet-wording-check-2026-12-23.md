# Check of the two-sided wording of `spec/kernel-summary.md` §§6–7

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request, after (effective) was stated for both sides of ⊗. Background: `descent-four-variances.md`, `descent-two-sides-judged.md` §3, and the reading `descent-four-variances-reading-2026-12-23.md`.*

## Stated for both sides

- **X.N.** Both lax pullbacks N ↓ X and X ↓ N are given, with r "in either gap". The derived N ×_P X entry is stated "for either variance and side".
- **(effective).** It is stated with w ∈ {◁, ▷}, the cylinder on the side of the fibrations.
- **The Side paragraph.** It defines ▷ and describes the mirror correctly, as AM's co: all inputs reversed, and the cells of even dimension reversed.
- **Already side-free.** (lift), (arrow) and (shape) cover every gap. The residuals are on both sides. "Sources that are tensors", (prod) and mix are symmetric. (nat), (unit) and (eqv) have no side. The core goes to the same object under the mirror, given (core-grpd) on both sides. Fib(G, G′) and `ps` are definitions only.

## Not yet, at the time of reading

| Item | Repair |
|---|---|
| "Targets that are limits" says "the free arrow stands beside S: (S, ⟦D¹⟧, K ▸ X)", which fixes the gap after S | "stands in the gap of the cell": (S, ⟦D¹⟧, K ▸ X) after S, and (⟦D¹⟧, S, K ▸ X) before |
| The sheet does not say whether one side of (effective) follows from the other. "Neither type follows from the other" is about ≡ against → | Add: *whether (effective) at ▷ follows from (effective) at ◁, or the other way round, is not known, at either type; no derivation and no separating model is known (`descent-four-variances.md` §4)*. Say the same in the count |
| "The mirror sends every rule … to a rule or a derived one" needs its derivations cited | **(V-3)** (cells) and (img) contain one-sided definitions: D, built with X ⊗ I, and the cotensor in Img. D^M ≃ D follows by Lemma 3 of `literature-rows-written-out.md`. Full faithfulness on the two sides agrees, since the homs have the same Cell objects, together with (cells). **(V-5)** The `grpd_k` and `trunc n` data, by the same argument. **(coh)** The closure rests on SC ordering 𝔉(Δ) by gap, so that the mirrored interchanger is the oplax one in the first gap. I did not re-derive this, and it is the step most worth checking |

With these repairs, every rule's mirror image is a rule or is derived, and the sheet is closed under D and M, and so under all four dualities.
