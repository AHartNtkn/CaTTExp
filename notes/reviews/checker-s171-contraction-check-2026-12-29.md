# Review of the S171 fix (PR 4473): contraction with two entries of type ≡

*2026-12-29, review thread "Review the checker's new features". Asked for by the coordinator. Read at main after 155866d15. The question: does the fix make the checker accept a coherence that the sheet refuses?*

## Verdict: the fix is correct, and it accepts nothing new that the sheet refuses

**What changed.** `apply_step` (`checker/src/cohinv.rs`) now applies the earlier replacements to `refl(u)` before using it as the value of the removed ≡-entry. That is the replacement κ of sheet §4: "put u for y and refl_u for c", read in the context after the earlier steps. Before the fix, `refl(u)` was typed by u's declared type, which could still name an entry removed earlier (e in be : c ≡ e). That only made valid heads fail.

**Why it can't let anything wrong through.** `contract_head` uses the replacement only to rewrite the type of the head. Everything else is unchanged:
- every step is still checked by `step_ok` (u does not depend on y, transitively, and c is in neither u nor B);
- every ≡-entry must still be contracted;
- the entries left must still be well formed in the displayed order;
- the resulting h₀ is still checked as a pure coherence (pasting context and side condition).

So a wrong replacement could only make h₀ ill-typed, and then it is refused.

**Probes.** Built on main. Variants of `ucr` with two ≡-entries:
- **Accepted, as they should be:** `r == r`; `cj(sy(be), refl(e'), n) == cj(sy(be), refl(e'), n')`; and an equation between two composites that become equal once be is contracted.
- **Refused, as they should be:**
  - two parallel arrows left after contraction (n == m): not a pasting context;
  - a directed goal n ->[0] n′: a gap above a cell;
  - two ≡-entries into e from different c and c₂: an ill-typed end.

**Corpus.** All vignettes, 0 failed.

## An older gap found while probing (not from S171): the gap form accepts an unused map entry

In the gap form (cells written `->[0]`), a context with an extra map entry that nothing uses passes as a pasting context. The globular form refuses the same context.

| Item | Result |
|---|---|
| `(x y : *) (e e' : x -> y) (n : e ->[0] e') (k : x -> y) : n -> n` | accepted |
| the same with `(k k' : x -> y)` | accepted |
| the same with `: e ->[0] e'` | accepted |
| the same, with `n : e -> e'` (globular) | refused, "not a pasting context" |
| the same with an extra object `(z : *)` | refused, "the composite does not use the object z" |
| `(e e' : x -> y) (n : e ->[0] e') (k : x -> y) : e ->[0] k`, `: e == k`, and `e′ ->[0] e` | refused |

Everything I found accepted this way is a weakening of a valid coherence (an identity, or n itself). So I found no false statement. But the sheet asks Δ ⊢ps for (coh), and (x, y, e, e′, n, k) is not a pasting context, so this is a rule the sheet does not have. The path is `slot_shaped` → `check_slot_head` → `check_slot_cell_head` ("(planar), read over the chain of shapes"). The unused map entry seems to be read past. Recorded as **S172**. It needs an owner among the checker threads, and the coordinator has been told.
