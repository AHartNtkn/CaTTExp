# The inverse of y ⊗ t for y of dimension 3 and up, in the native checker

*Thread "Build inverses of squares", 2026-12-30. Dimension 3 is built and checked (`checker/src/psn.rs`, vignette 183 part 5). Dimension 4 and up is a plan. Unread.*

Proposition 3.4.1 gives Inv(y ⊗ t) for every cell y between maps W⃗ → B, from the two entries of Inv(□_t). The checker builds it for y an arrow and t of any dimension (`checker/src/ps.rs`, `checker/src/psn.rs`, vignette 183 parts 1 and 4). For y of dimension 3, t of any dimension, it uses the arrow case as follows.

## The construction for y of dimension 3

Let y : a → b be a 3-cell between maps, a, b : f → g, and x a pseudo cell between maps B → C.

1. **The names of y.** [checker-use1-higher-levels.md](checker-use1-higher-levels.md), steps 1 to 3, gives M := [P, Q, R] : (W⃗, I₁, I₂ ▸ B) whose value at (i, i) is y, up to moves. No datum on B is used there.
2. **An arrow.** N := M with i in the slot of I₂ is an arrow between maps (W⃗, I₁ ▸ B). So N ⊗ x has Inv by the arrow case.
3. **Its value at i.** The Gray cell of i : 0 → 1 in I₁ and N ⊗ x has Inv by (coh), since N ⊗ x has it.
4. **Back to y.** That cell and T(y, x), the coherence asked for, have one value once the moves of step 1 are contracted. So they differ by coherences at each level of the boundary (`sandwich` in `psn.rs`), and Inv goes along.

Step 4 has cells over three shapes. The planar reader used to give values as bracketed terms and refused such composites, although their values agree. It now computes the values in the free Gray structure, which is what the rule says (`checker/src/slotcell.rs`).

## What is left

- **y of dimension 4 and up.** Steps 2 to 4 are the same. Step 1 needs the names of a cell one level up, and M := [P, Q, R] has no form for R of dimension above 2. This is the cube of [checker-use1-higher-levels.md](checker-use1-higher-levels.md), section "Level 3 and up", which use₁ at level 3 needs too.
- **Composites t of dimension 3 and up.** The entries are read for a variable t only. A composite of k-cells is a vertical composite of k-cells whiskered by lower ones, so two cases are enough:
  - u ; v along the top boundary: y ⊗ (u ; v) is ((f ◃ u) whiskered onto y ⊗ v) followed by (y ⊗ u whiskered by g ◃ v);
  - u whiskered by a lower cell z along level j: by the Leibniz formula, y ⊗ u whiskered at level j by f ◃ z or g ◃ z, and at level j + 1 by y ⊗ z.

  The ends of these parts differ from those of y ⊗ t in their bracketing only, so `sandwich` closes them.
