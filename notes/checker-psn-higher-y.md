# The inverse of y ⊗ t for y of dimension 3, in the native checker

*Thread "Build inverses of squares", 2026-12-30. A plan: the construction is written but not accepted yet, and the section "What blocks it" says why. Unread.*

Proposition 3.4.1 gives Inv(y ⊗ t) for every cell y between maps W⃗ → B, from the two entries of Inv(□_t). The checker builds it for y an arrow and t of any dimension (`checker/src/ps.rs`, `checker/src/psn.rs`, vignette 183) and for y a 2-cell, t a 2-cell. No vignette needs y of dimension above 2. It is refused.

## The construction

Let y : a → b be a 3-cell between maps, a, b : f → g, and x a pseudo cell between maps B → C.

1. **The names of y.** [checker-use1-higher-levels.md](checker-use1-higher-levels.md), steps 1 to 3, gives M := [P, Q, R] : (W⃗, I₁, I₂ ▸ B) whose value at (i, i) is y, up to moves. No datum on B is used there.
2. **An arrow.** N := M with i in the slot of I₂ is an arrow between maps (W⃗, I₁ ▸ B). So N ⊗ x has Inv by the case that is built.
3. **Its value at i.** The Gray cell of i : 0 → 1 in I₁ and N ⊗ x has Inv by (coh), since N ⊗ x has it.
4. **Back to y.** That cell and T(y, x), the coherence asked for, have one value once the moves of step 1 are contracted. So they differ by coherences at each level of the boundary (`sandwich` in `psn.rs`), and Inv goes along.

Dimension 4 and up is the same with (arrow) one level higher, by induction.

## What blocks it

Step 4 asks the checker's planar reader (`checker/src/slotcell.rs`) for the value of a composite like (k ◃ a) ; (k ◃ b), where a and b are themselves whiskered 2-cells over two shapes. The reader leaves the ends as `comp(k, comp(h, l))` where the next cell of the chain has `comp(comp(k, h), l)`. It normalizes associativity for chains of two shapes and not of three, so it reports a composite that is not well typed. The two values are the same planar cell, so this is a limit of the reader and not of the rules: no rule is missing.

The next step is to read composites of three or more shapes in one bracketing.
