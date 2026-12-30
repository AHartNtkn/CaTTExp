# The inverse of y ⊗ t in higher dimensions, in the native checker

*Thread "Build inverses of squares", 2026-12-30. Built and checked for y of dimension 2 and 3 and for t of any dimension, composites included (`checker/src/psn.rs`, vignette 183 parts 4 to 6). For y of dimension 4 and up it is a plan. Unread.*

Proposition 3.4.1 gives Inv(y ⊗ t) for every cell y between maps W⃗ → B, from the two entries of Inv(□_t). The checker builds it for y an arrow and t of any dimension (`checker/src/ps.rs`, `checker/src/psn.rs`, vignette 183 parts 1 and 4). For y of dimension 3, t of any dimension, it uses the arrow case as follows.

## The construction for y of dimension 3

Let y : a → b be a 3-cell between maps, a, b : f → g, and x a pseudo cell between maps B → C.

1. **The names of y.** [checker-use1-higher-levels.md](checker-use1-higher-levels.md), steps 1 to 3, gives M := [P, Q, R] : (W⃗, I₁, I₂ ▸ B) whose value at (i, i) is y, up to moves. No datum on B is used there.
2. **An arrow.** N := M with i in the slot of I₂ is an arrow between maps (W⃗, I₁ ▸ B). So N ⊗ x has Inv by the arrow case.
3. **Its value at i.** The Gray cell of i : 0 → 1 in I₁ and N ⊗ x has Inv by (coh), since N ⊗ x has it.
4. **Back to y.** That cell and T(y, x), the coherence asked for, have one value once the moves of step 1 are contracted. So they differ by coherences at each level of the boundary (`sandwich` in `psn.rs`), and Inv goes along.

Step 4 has cells over three shapes. The planar reader used to give values as bracketed terms and refused such composites, although their values agree. It now computes the values in the free Gray structure, which is what the rule says (`checker/src/slotcell.rs`).

## Composites t of dimension 3 and up

Let t be a composite of dimension k ≥ 3 whose k-cells x₁, …, x_r are pseudo (`psn_comp_inv`).

1. **One cell at a time.** Start from the source of t and replace the source of one x_i by its target, until the target of t is reached. Each step is a coherence v_i over the entries that it uses, with x_i as its only k-cell. So t ≡ v₁ ; … ; v_r.
2. **One cell with lower ones around it.** □_{v_i} has one generator of dimension k + 1, y ⊗ x_i, where y is ev₁ followed by the maps before x_i. So it is y ⊗ x_i, whiskered at each level by the cell between the two ends. That cell is a coherence, since there is exactly one, and Inv goes along the whiskering.
3. **Two in a row.** □_{u ; v} is □_v after f ◃ u, then □_u before g ◃ v. Both are moved to the ends of □_{u ; v} as in step 2 and then composed.

Doing the k-cells one at a time matters. For two cells side by side, step 2 on the whole of t would leave two choices at the other cell, and the coherence rule refuses such a type.

**Interchangers in t** (`rows3`, `interchanger_inv`). For 2-cells b, c, y ⊗ (b ⊗ c) is (y ⊗ b) ⊗ c, and y ⊗ b is invertible when b is pseudo. When b ⊗ c is one of several 3-cells of t, each part is a coherence between the 2-cells that it changes, whiskered by the 2-cells before and after them.

**A coherence written over y and the separate cells of t** (`shape_of`). With y and its ends put to identities, the part f ◃ t in the boundary of the coherence is t itself. So t is read off the coherence, for y of dimension 2 or 3, between maps with one input.

## What is left

- **y of dimension 4 and up.** Steps 2 to 4 of the construction for dimension 3 are the same. Step 1 needs the names of a cell one level up, and M := [P, Q, R] has no form for R of dimension above 2. The cube of [checker-use1-higher-levels.md](checker-use1-higher-levels.md), section "One step, repeated", gives these names at every level, and it is built (`cube_name` and `cube_moves` in `checker/src/grpd3.rs`, 2026-12-30). What is left is to use it here: each move of `cube_moves` compares two cells X and Y over a generic context, and with x added to the context it compares T(X, x) and T(Y, x).
- **Interchangers of dimension 4 and up.** For b ⊗ c with b, c of higher dimension, where only b is pseudo, y ⊗ (b ⊗ c) is (y ⊗ b) ⊗ c, and that needs the Gray cell of a cell y ⊗ b of dimension 4 or more with c as a term. It is the same missing piece as for y of dimension 4 and up. With c pseudo, b ⊗ c is invertible for b of dimension 2 or 3, and nothing more is needed.
