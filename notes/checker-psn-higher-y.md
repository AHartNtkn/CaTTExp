# The inverse of y ⊗ t in higher dimensions, in the native checker

*Thread "Build inverses of squares", 2026-12-30. Built and checked for y and t of any dimension, composites t with interchangers included (`checker/src/psn.rs`, `checker/src/cellterm.rs`, vignette 183 parts 4 to 8). The construction as built, with its checks, is read and holds ([review](reviews/pr4686-inv-y-tensor-t-2026-12-30.md)). That review does not cover Proposition 3.4.1 itself.*

Proposition 3.4.1 gives Inv(y ⊗ t) for every cell y between maps W⃗ → B, from the two entries of Inv(□_t). The checker builds it for y an arrow and t of any dimension (`checker/src/ps.rs`, `checker/src/psn.rs`, vignette 183 parts 1 and 4). For y of dimension 3 and up it uses the arrow case as follows.

## The construction for y of dimension 3 and up

Let y be a cell of dimension ℓ + 1 between maps W⃗ → B, ℓ ≥ 2, and x a pseudo cell between maps B → C.

1. **The names of y.** The cube of [checker-use1-higher-levels.md](checker-use1-higher-levels.md), section "One step, repeated", gives M := L^ℓ(y) : (W⃗, I, …, I ▸ B) with ℓ copies of I, whose value at (i, …, i) is y, up to 2ℓ − 1 moves (`cube_name`, `cube_moves` in `checker/src/grpd3.rs`). No datum on B is used there.
2. **An arrow.** N := M with i in the last copy of I is an arrow between maps (W⃗, I, …, I ▸ B). So N ⊗ x has Inv by the arrow case.
3. **Its value at i.** The Gray cell of i : 0 → 1 in one copy of I and N ⊗ x has Inv by (coh), since N ⊗ x has it. This is repeated for the ℓ − 1 copies that are left.
4. **Back to y.** Each move of step 1 compares two cells X and Y over a generic context that contracts. With x added to the context, T(X, x) and T(Y, x) have one value too, where T(y, x) is the coherence asked for. So they differ by coherences at each level of the boundary (`sandwich` in `psn.rs`), and Inv goes along. In the first move T(X, x) is the cell of step 3.

Nothing in this depends on ℓ. It replaced the first version, which was for dimension 3 alone.

Step 4 has cells over three shapes and more. The planar reader used to give values as bracketed terms and refused such composites, although their values agree. It now computes the values in the free Gray structure, which is what the rule says (`checker/src/slotcell.rs`).

## Composites t of dimension 3 and up

Let t be a composite of dimension k ≥ 3 whose k-cells x₁, …, x_r are pseudo (`psn_comp_inv`).

1. **One cell at a time.** t ≡ v₁ ; … ; v_r, where v_i has x_i as its only k-cell, with cells of lower dimension around it (next section).
2. **One cell with lower ones around it.** □_{v_i} has one generator of dimension k + 1, y ⊗ x_i, where y is ev₁ followed by the maps before x_i. So it is y ⊗ x_i, whiskered at each level by the cell between the two ends. That cell is a coherence, since there is exactly one, and Inv goes along the whiskering.
3. **Two in a row.** □_{u ; v} is □_v after f ◃ u, then □_u before g ◃ v. Both are moved to the ends of □_{u ; v} as in step 2 and then composed.

Doing the k-cells one at a time matters. For two cells side by side, step 2 on the whole of t would leave two choices at the other cell, and the coherence rule refuses such a type.

**Interchangers in t** (`interchanger_inv`). Let t be b ⊗ r, where b is a cell of dimension 2 or more and r is a chain of cells after it. y ⊗ (b ⊗ r) is (y ⊗ b) ⊗ r. Take a generic cell Y in place of y ⊗ b, and write the coherence Y ⊗ r between its two ends.
- If b is pseudo, y ⊗ b is invertible, and so is Y ⊗ r at Y := y ⊗ b, by (coh).
- If r is pseudo, Y ⊗ r is invertible for every Y, by the construction above.

**A coherence written over y and the separate cells of t** (`shape_of`). Let its value be y ⊗ t. Then every top generator of the value is y ⊗ c for a top generator c of t. At a level j below the dimension of t, the generators of the source that start with the lowest source f of y are f ⊗ c, for c in the source of t at level j. The same holds for the targets. So the value of t and its ends are read off, and t is written as a term (next section).

**Several inputs, or none** (vignette 183 part 9). A cell y between points, maps ( |> B), has a name too: a point of B/I. So nothing changes for it. A coherence can also be written over the separate inputs of y : (U, V ▸ B), with `mcomp(G; y)` in its type where another has `whiskR(y, G)`. Its value is read by the planar reading. For y an arrow it is one `sandwich` away from the coherence over the one list of inputs. For y of dimension 3 and up the cube adds inputs to y, so the construction is done for the coherence with the same value over one input (`one_input`), which is then used at the list.

## A cell of 𝔉 as a term

The parts v_i and the coherence Y ⊗ r have ends that are composites of several cells of the free Gray structure 𝔉, in every dimension below. `checker/src/cellterm.rs` writes the term from the value.

- **What a cell is given by.** A generator is a chain u₁ ⊗ … ⊗ u_n, one entry for each step from x₀ to x_n, some of them maps. A cell of dimension k is its set of k-generators and its *frame*: for each level below k, the two sets of generators that are its ends there.
- **One generator** is one coherence between its ends, over the entries that it uses. Its ends are cells of one dimension less, written in the same way.
- **More than one generator.** They are done one after the other. Each stands in a larger cell. So it is whiskered at level 1, then at level 2, and so on, by the generators that come before it and after it at that level (`lift`). The whiskers are cells of lower dimension, written in the same way.
- **The order.** The next generator is any one whose source lies in the boundary reached so far. This never gets stuck. Write c ◁ c′ if a part of the target of c is in the source of c′. The generators of a pasting context have no loop under ◁, and a Gray tensor of such structures has none either (Steiner, *Omega-categories and chain complexes*, 2004). A generator whose source lies in the current boundary has nothing left before it under ◁. So the order found is a linear extension of ◁. A wrong order could only give an error, since `parts` compares the end that it reaches with the one asked for.
- **Terms that meet.** The ends of each term are the terms that `real` writes for those ends. So two cells that meet have the same term there.

The whiskers have to be written out. As one coherence over the whole context a part would be refused in some cases, because there can be a second cell with the same ends: with a modification b → b′ in the context, both b and b′ fit in a whisker.

This gives no new rule and no new side condition. Every coherence that it writes is checked like any other, and the last step compares the result with t itself.

## What is left

Nothing of Proposition 3.4.1 for a cell t between maps B → C that is a variable or a composite. The other gaps of the checker are in [open-issues.md](open-issues.md), S94.
