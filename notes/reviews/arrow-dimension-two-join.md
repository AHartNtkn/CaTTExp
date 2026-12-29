# The target join of the dimension-two arrow

At commit `da80a7a01`, the two cells on the target side of the arrow tensor at dimension two disagree at their common face. This is a discrepancy in the named terms of Def 21 used by (arrow) in Def 16. The typing obligation is item 5 of Thm 6 of `notes/conjectures/outbox/complete-rocq-formalization.md`.

## Which terms must agree

For α from f to g, with f and g from u to v, the target in §5.3.1 of `spec/05-derived-constructions.md` at `7e881b5ad` is

    (u[i] ◃ α[1]) ; g[i].

The target of the left factor and the source of the right factor both have to be the term u[i] ; g[1]. Section 1 of `spec/kernel-summary.md` requires syntactic equality. Even if two coherences have the same value, that alone does not identify their terms.

In `rocq/Kernel/Named.v` the public operation `pcmp` puts the first argument before the second. When their dimensions are both one above the composition level, it uses the same argument order as `cmp`. At higher dimensions it uses the other order to place the higher cell first in the generic context. The old recursive call in `cmp_` retained that order even at the first level where the two dimensions became equal. This is how the whiskering on the left and the square on the right came to use different terms for their common face.

## A concrete check

Use the slot `the_I 0` and the hom `arr_hom [] [] (var 5) [(var 4,var 3); (var 2,var 1)]`. Let the chosen endpoint α[1] be the variable at index 0 with the hom computed by `arr_end` at the true endpoint. Form the left factor by `pcmp` at level 0 with the tensor of the false face at level 0. The right factor is the tensor of the true face at level 1.

Project the first coherence argument twice from each of the two terms at the join. On the left this gives `Iarr`. On the right it gives `var 1`. Rocq checked the inequality by discriminating these constructors. This gives the precise failure of the common-face premise of composition. The check does not establish nonderivability of the full arrow judgment.

At that commit `rocq/Tests/Terms.v` tests the side condition of the dimension-two tensor coherence. Its tests of the arrow terms themselves cover dimensions zero and one. A side-condition check can succeed without checking whether the two factors have literally matching faces. The separate comparison in `rocq/Tests/replay.ml` normalizes the order of declarations in coherences, so it also cannot certify this syntactic equality.

## Repair and regression

`cmp_face` now applies the same convention as `pcmp` at the first face above the join. For precomposition at level m and recursive face i = m + 1 it exchanges the two operands and uses ordinary composition. The same function computes the actual and generic boundaries. All other recursive faces retain their order. Equality of terms is unchanged.

The change can switch which operand determines the depth of recursion. `composite_fuel_bound` in `rocq/Facts/CompositeBoundarySyntax.v` accounts for any extra depth of the second operand. For a matching partner of dimension m + 1 the bound is still the dimension of the main cell.

The regression `arrow_tensor_two_dimensional_target_join` in `rocq/Tests/Terms.v` checks literal equality of the two terms above. It failed before the repair and passed after it. The group `arrows_by_dimension` checks all four results of (arrow) in dimensions zero, one and two at the first, middle and last input positions. Each case checks the ambient context, term and computed result type. These examples do not establish the general claim of Thm 6.
