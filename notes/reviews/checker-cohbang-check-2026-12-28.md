# Review of PR 4253: (coh!) as the side condition in the native checker

I reviewed the PR head against origin/main (three-dot diff) and built it. I read `one_cell`, `Search`, `bd_gen`, `top_coh`, the changes to (OP-inv)/(OP-ps), and the C-1/C-2 follow-ups. I also ran my own probes, the `KSC_COMPARE` run, and the corpus in four modes.

**Verdict: passes.** There are two findings, B-1 and B-2. Neither blocks the merge.

## The corpus in four modes

| Mode | Result |
|---|---|
| default | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as before |

## The comparison run (`KSC_COMPARE=1`, every vignette, imports counted again)

There are 3,710 head reports. (The PR says 3,692; the difference comes from counting imports again in each file.)

| Tag | Count |
|---|---|
| same-coh | 2,519 |
| same-op | 1,098 |
| both-refuse | 82 |
| new-only-empty | 5 |
| new-only-cell | 6 |

There are **no** `DIFF-value` and **no** `DIFF-old-only` reports. So wherever the old rule accepts, the new one accepts with the same value, and the new rule refuses nothing the old one accepted.

## Does `one_cell` decide the sheet's (coh!)?

- **Types between objects** (`Ty::Star`). It looks for the paths of arrows from object i to object j, which are the hom-dimension-0 generators of homs[i..j]. One path gives that path, two give a refusal that shows both, and none is refused. When i = j the empty tuple is the identity.
- **When ⟦t⟧ = ⟦u⟧,** w = ∅. That is the only cell, because a loop-free basis has no nonempty w with ∂w = 0.
- **Otherwise,** it searches the generators of hom-dimension n = dim a in the hom between the 0-ends for 0/1 vectors w with ∂w = ⟦u⟧ − ⟦t⟧.
  - The boundary is the Leibniz formula for the Gray tensor of chain complexes, with the sign flipped after each odd-dimensional factor.
  - In Steiner's ν(K), an (n+1)-cell between parallel t and u is exactly such a w ≥ 0, so the equation is the right one.
  - If a row of the target is touched by no generator, the type is refused right away. That is correct.
- **The search is complete up to two solutions.**
  - At the start every row is checked against the bounds [cur + neg, cur + pos].
  - Before deciding v, v's column is taken out of pos and neg. After each value, only v's rows are rechecked, which is enough because no other row changed.
  - It stops at two solutions. If it runs out of nodes (2·10⁶), it reports an error, so a search that is too large is refused and never accepted.
- **0/1 only.** The search allows only coefficients 0 and 1. That this loses nothing rests on Steiner's result for loop-free unital bases, as `three-simplifications.md` §1 says. The note adds that "the probe allowed 2 and found none", which is evidence and not a proof.

### My probes

All of these behaved as the sheet says:

| Probe | Result |
|---|---|
| `f → g` over (x, y, f, g, a : f → g, h, b : g → h) | accepted, unique cell a |
| `x → y` with an unused z and k | accepted |
| `x → y` over the 2-disk | refused, "e.g. {f} and {g}" |
| `comp(f, g) → comp(f2, g2)` across an object | refused, two cells {a⊗g, f2⊗b} and {a⊗g2, f⊗b} (the sheet's own example) |
| `comp(f, g2) → comp(f2, g2)` | accepted, the cell a⊗g2 next to an unused b |
| the reverse interchanger, and `g → f` over a : f → g | refused, no cell |
| `x ≡ x` over a context with cells | accepted |
| `x ≡ y` | refused |

## The value of a coherence

`top_coh` now carries the one cell w along ρ. Before, it carried ∅ or the total chain. (OP-inv) and (OP-ps) read the same cell.

The comparison shows this is the old value wherever the old rule accepted. For the 11 new heads it is the right value: a coherence whose only cell is w stands for w.

When a head has no witness stored, the code falls back to the total chain ("a mixed head keeps the total chain"). That path is reached only for heads that never went through `side_one`. It doesn't change any of the results above.

## The C-1 and C-2 follow-ups

- **C-1** is done. A mark on y or c is refused with its own message, "(con): y and c carry no marks".
- **C-2** is done in a weaker form. The sheet's highest-dimension-first order is now the third order tried, after the greedy and the reversed ones. Soundness is not at risk: the kernel checks the stored display in `contract_head`, and the rule asks only whether Θ ⊢ct holds.

**B-1.** The new doc comment says "every order that ends in a pasting context gives the same Θ₀". But the reason given for not using the sheet's order alone is that cohinv's producers depend on *which variables* the greedy order keeps. So the orders give the same Θ₀ only up to renaming. The sheet's tie rule ("if both ends are variables, the one declared later is removed …") is what makes κ unique, and the greedy step choice evidently does not follow it.

Fix one of these:
- make the planner follow the sheet's tie rule, so that the orders agree on the nose and the sheet's order can be used alone; or
- correct the comment to say "the same Θ₀ up to a renaming of variables", and note on the sheet that Θ₀ is determined only up to renaming.

**B-2 (nit).** "Mixed heads keep the total chain" is a fallback, not a value (coh!) gives. Assert that it is reached only for heads over mixed contexts, so that a head that skips `side_one` cannot quietly get the total chain.
