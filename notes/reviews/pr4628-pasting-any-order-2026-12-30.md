# Review of PR 4628: the entries of a pasting context in any order

*2026-12-30, thread "Review the checker's new features". Head a50343411 (current main merged in). Independent reading of `checker/src/pasting.rs`, the object order in `checker/src/gray.rs` (`info`), the message in `arrow.rs`, and vignette 211.*

**Verdict: it holds.** I found no accepted non-pasting context, and no code that reads a wrong boundary because of the new order.

## What changed

`is_pasting` first runs the old left-to-right judgment (`in_rule_order`). Only when that fails does it try `any_order`. So every context accepted before is accepted for the same reason as before. The change can only add contexts.

`any_order` groups the entries by type. Every arrow entry must have variables as its ends, and both must be listed before it. For each type A that is reached, starting from ⋆, the entries of type A must form one chain y₀ → … → y_r. The steps are the distinct types yᵢ → yᵢ₊₁ over A that some entry has. `chain` refuses a step that leaves or enters a point twice. It also refuses a set of steps that is not one path through all the points: a loop, a branch, or two pieces. Then the search goes down into each step type. In the end every entry must have been reached.

This is the tree description of a globular pasting scheme: one level per dimension, and the children of each node form a sequence. Checking the cases one at a time:
- **No cell between non-consecutive points.** Every arrow type over A is recorded as a step, so a type xᵢ → xⱼ that is not consecutive breaks `chain`. That covers `skip`, and `parallel` and `br` at dimension 2.
- **No two parallel top cells without a cell between them.** Such cells are two points with no step, so the chain fails (`besides`, `par2`).
- **Nothing over a type that has no entry.** Entries below such a type are never reached, so `seen < len` (`disc`, and a 2-cell over x → z with no 1-cell x → z).
- **Hash-consing makes types canonical.** Each type is visited once, since a type fixes its base, so `seen` counts each entry once.
- **The empty context.** `any_order` accepts it (no ⋆, seen = 0 = len), but `check_head` then refuses its only type, ⋆ ("a coherence's type must be an arrow type"). This is harmless, but an explicit `es.is_empty()` refusal in `any_order` would make the judgment not depend on that later check (minor, m1).

The Rocq kernel asks for the same thing: `pasting D xs := exists T, planar D T /\ Permutation (tree_vars T) xs` (`rocq/Kernel/Coherence.v`:34).

## Code that reads the order

The side condition reads the context through `Gray::info`. Its homs are indexed by the position of an object in `objs`. Before this PR, `objs` was the list order. It is now the chain order: the steps are the object ends of every entry (`ends_ty` goes down to ⋆), and `chain` orders the objects along them. When the steps are not one chain, it falls back to the list order. That only happens for a context that `is_pasting` has already refused, or one that `slotcell` handles itself. For a context in the old order, the chain order is the list order, so nothing changes for it.

Inside a hom, `piece` and `chain_t` select cells by `hdim` and by `src`/`tgt` (levels), not by position, so the list order of cells inside a hom does not matter.

A contracted entry e : Y₂ ≡ Y counts as a step (Y₂, Y). That is the right reading, and `contracted` in vignette 211 tests it.

I found no other reader of entry order for globular heads. `head_gens` and instantiation are positional in the arguments, which is the declared order. That is what the user writes at a call.

## Probes (`zz-p28`, removed afterwards)

Each correct type was accepted, and its reverse was refused by the side condition:
- r1: 1-cells of one hom listed w, v, u.
- r2: 2-cells listed c, b, a, with the 3-cells reversed.
- o3: objects listed Y, X, Z, W, with associativity across them (o3as).
- ich: interchange with the 1-cells and 2-cells of two homs scrambled.
- v1: a planar vertex with g2, g1, g0 listed before f.
- fg: cells in the first gap (`->[0]`) listed in reverse.

Refused as non-pasting: skip (k : X → Z beside f, g), par2, disc, br, and v1par (a planar branch). idc (an identity with the objects reversed) is accepted. Vignette 211: 40 items, 0 failed.

## Corpus and Rocq

Corpus (all numbered vignettes, this head against main at its base): 174,085 items on both sides. The only verdicts that change are the 11 `coh` items of vignette 211, all FAILED → ok. Rocq on 211: 32 items accepted by both, 9 refused by both, no difference.

## Minor

- m1: refuse the empty context in `any_order` itself (see above).
- m2: the error message for a context that is pasting in neither order is still the one from `in_rule_order`, e.g. "a pasting context has an odd number of entries" for `par2`. That is true, but for a scrambled context it can name an entry position that means nothing in the user's order. A message from `any_order` (which type has no chain) would help.

Neither needs repair before merge.
