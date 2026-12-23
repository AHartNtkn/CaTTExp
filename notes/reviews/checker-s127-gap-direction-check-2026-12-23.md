# Check of PR 3737: S127, the direction of interchange by gap, and the 1-dual of globular heads

*2026-12-23, by "Review the checker's new features". I read `ophead.rs` and the new branch of `infer` at `Tm::Coh`. I derived vignette 63's directions by hand from sheet §§2 and 8, and ran the whole numbered corpus.*

## Verdict: pass

### `op_head_raw`

**The reordering is op₁ of the pasting context.** The spine x₀, (x₁, f₁, Θ₁), …, (xₙ, fₙ, Θₙ) becomes xₙ, (xₙ₋₁, fₙ, Θₙ), …, (x₀, f₁, Θ₁).

- A branch Θᵢ keeps its order, including its other parallel 1-cells.
- `op_ty` reverses every type of 1-cells and keeps higher cells in their direction.
- `op_tm` dualises the coherences inside types recursively, with their arguments permuted.

So comp(f, g) comes out as comp(g, f), because comp's dual context has the same level structure as comp itself and is interned as the same head. The result is the op₁ dual, a globular pasting context in its canonical order, and the rule checks it.

### The branch in `infer`

For a globular head over three or more objects, with cells in gap 0 of unary maps, the instance must also pass as its 1-dual. That is right.

- By the planar rule, the chain g ∘ f with its cells in gap 0 has the word ⟦b⟧, ⟦a⟧, A. That is the chain reversed, so its Gray tensor is that of op₁.
- With two objects or fewer there is no composite across objects, and the dual is the same head up to renaming. So the threshold of three is right.
- Gap-0 cells of multimaps across objects are refused in favour of `mcomp`, which places the gap. ✓

### The directions in vignette 63

The rule (sheet §2, read through the word, §8): the interchanger goes from the right shape first to the left shape first.

| Head | Word | Left / right shape | Accepted direction |
|---|---|---|---|
| ich0 (gap 0) | ⟦b⟧, ⟦a⟧, A | b / a | a first → b first |
| ichL (last gap) | | a / b | b first → a first |
| sq1 | X, ⟦a⟧, ⟦b⟧, Y (gap 1) | a / b | b first → a first |
| sqp | ⟦a⟧, ⟦b⟧ | a / b | b first → a first |
| sq_apart | X, ⟦a⟧, Y, ⟦b⟧ | shapes apart | neither direction |

- ich0: the head as written is accepted, and its reverse is refused. ✓
- ichL: this is §2's own interchanger. At gap-0 cells it is refused, because its dual is the reverse interchanger. ✓
- sq1, sqp: the heads as written are accepted. ✓
- sq_apart: both directions are refused. ✓

All numbered vignettes pass.

## Notes, neither blocking

- **N-1 (completeness only).** The branch asks that h pass as itself *and* as its 1-dual. Soundness needs only the dual. So a globular head that passes only as its dual cannot be used at gap-0 cells. Writing the head with gap-0 cells in its context, as ich0 does, gives the same cell, so nothing is lost in practice. Either check only the dual in this branch, or keep it and document it.
- **N-2 (defensive).** `op_ty` keeps s ≡ u over ⋆ unswapped. In a pure head over three or more objects the only such terms are refl at objects, which are symmetric, so it does no harm today. Swap it anyway, to match the arrow case.

## Addendum: after the reconcile with PR 3730 (90324ac5, 9a967dd8)

**This still passes.**

- **Gap 0 at any arity ✓.** Take a binary f with its cell in gap 0, and a unary g with its cell in gap 0. The word of g ∘ f is ⟦b⟧, ⟦a⟧, A, B: the later map's shape comes first, as with one input. So the instance is the 1-dual's at every arity.
- **Gap g ≥ 1 read as itself ✓.**
  - Only the first map of a chain can have several inputs.
  - When 1 ≤ g < k, only its cells stand in gap g.
  - When g = k (its last gap), the later unary maps' last-gap cells are whiskered into gap k as well, and this is the ordinary lax reading.
- **Mixed gaps are refused by the gap types themselves.** I tried three heads, with f binary and its cell a in gap 1, and g unary with b in its last gap:
  - whiskL(f, b) is typed in the last gap (2), not in gap 1;
  - ichlast(a, b) is refused at the gap of its argument;
  - ichfirst(a, b) is refused at the gap of its argument.
- **The fixes to N-1 and N-2 are in.** In 9a967dd8, ≡ between objects now reverses, and the asymmetry is documented.
- Vignette 56 now holds the one set of interchanger tests. 63 adds only the instances. All vignettes pass.
