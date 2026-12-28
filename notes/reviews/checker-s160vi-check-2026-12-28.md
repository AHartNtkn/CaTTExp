# Review of PR 4329: S160 (vi), with unused nodes dropped and multimap-typed (SLOT-coh) heads

I reviewed the PR head against origin/main (three-dot diff) and built it. I read the kernel changes in slotcell.rs and check.rs: the dropping of unused nodes, the dimension-1 branch, `slot_tree_img`, the ≡ at the lowest level, and the `lin` hooks. I also probed for types with no cell and with two cells, and ran the corpus in four modes.

**Verdict: passes.** There are two notes, L-1 and D-1, and neither blocks the merge.

## The corpus in four modes (numbered vignettes)

| Mode | Result |
|---|---|
| default | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as before |

## (1a) Dropping unused nodes in the planar cell form

A node that the type doesn't mention, and every cell whose type mentions a dropped node, become kind 3 and are left out of the reading. If no cell is left, the old reading is used.

### Why this cannot accept a type with no cell or two cells

In a planar tree, a multimap composite uses a connected set of nodes, and every map in the hom has the same leaves and root, so the same set of nodes. A cell of 𝔉(T) between two ends is a composite of generators whose lowest ends are those maps. So a cell between ends that don't mention a node v can still pass *through* v's vertex (b ; c with g → g1 → g2). It can never be made from generators that live only over v.

Dropping a node therefore removes cells and never adds one. The reduced reading can:
- find the same one cell, as in the vignettes' `isame` and my `t4`; or
- find none, and refuse something that has a cell.

It can't turn two cells into one, because every route through a dropped vertex is lost together.

I probed the dangerous shape: two parallel cells b, b2 : g0 → g1 with m : b → b2, then c : g1 → g2, with g1 left out of the type (`t1`, `t2`). Both are refused.

### D-1 (note): coherences that the dropping now refuses although they hold

- `t3`: mcomp(g0; f) → mcomp(g2; f), through b : g0 → g1 and c : g1 → g2, with g1 not in the type. The full tree has exactly one cell, (b ; c) whiskered. Dropping g1 removes both b and c, so it is refused.
- `t5`: an identity type over g1, with every other node and cell unused. Nothing is left, the old reading is used, and it refuses.

Both are refusals of things that hold. They are conservative and not unsound.

The sound repair is to drop only the nodes that lie on no path between the type's ends inside their vertex. In other words, keep the nodes of every vertex the type touches, and drop whole vertices that the type doesn't touch. Please record this under S160.

## (1b) Multimap-typed (SLOT-coh) heads (dimension 1)

This branch runs only after the bare form's tree checks: each edge used once, one root, every node reached from the root, and no object off the nodes.

- `slot_tree_img` builds the composite: the root's image, with each input replaced by the composite of the subtree that produces it.
- The type is accepted only if its inputs are exactly the leaves in order and its output is the root's output.

In the free multicategory on a tree, the composite is the one map from the input word to the root's output. So this is §2.2's "one map (X⃗ ▸ Z) if there is no shape", and the value is exactly the composite.

`slot_img` reads such a head inside other terms as `slot_tree_img` at its arguments. So `dimTwoIs` (dimTwo(f, g) → mcomp(g; f, id(D))) is a cell between equal values. These are refused, as they should be: `dimTwoWord` (the word permuted), `dimTwoOut` (the wrong output), my `d3b` (one node of the tree left out of the word), the old `a_multimap` (no node, several objects), and `diagonal` (an object used twice).

## (2) ≡ between the lowest maps in the cell form

A user head with ≡ entries is contracted before the planar reading:
- `e : g == g2` gives both directions, g → g2 and g2 → g, as identities;
- `e4` is refused for its gap after contraction.

So the new `Eqv` case in the lowest-level walk is reached only by the checker's own internal heads. That matches how `check_slot_head` already treats the bare form.

## The lin hooks (check.rs)

`lin` is set only inside `gen_linearize` (acrt.rs, around line 1706) and is unset right after. GEN builds its heads after that, through `mk_head`, `check_head_internal`/`check_head` and `coh_at`.

`lin_unify_*` relaxes only mismatches between copy variables, which are fresh variables that record their base in `lin.base`. Anything else compares exactly as before. With `lin` unset, both hooks return false, so the default path is unchanged.

### L-1 (note): lenient types stay in the memo table

While `lin` is set, `infer` still stores what it finds in `ty_memo`. That is safe today only because every term typed leniently contains fresh copy variables that no later term reuses. To make this a property of the code and not of how it is used today, bypass `ty_memo` while `lin` is set, or clear the entries added during linearization.

## The rest

The planner prints more under `KPLAN_DBG2`, and `cone_check` is now `pub(crate)`. Everything else is probe code in acbca.rs and acrt.rs behind `KBCA_*`.
