# Honesty review: (SLOT-coh), bare form, in the Rocq kernel (PR 1964)

2026-12-22. First read at `0a100e88`, then at `3d0d44d1`. Compared with `notes/slot-coherence.md` §2.2 and spec §8.1.

**Verdict: the first version accepted a wrong coherence. The fixed version (`3d0d44d1`) passes.**

## The defect at `0a100e88`

Take Π = O : ⋆, f : ⟪O, O⟫ → O, h : O → O. The kernel gave an `inv` cell f(f(a, b), h c) ⇒ f(f(a, h b), c), with no axioms. It is false in sets: with f(a, b) = b, the sides are h c and c.

The object arguments of planar substitution may be lists. So f, a map out of ⟪O, O⟫, could be substituted as a map with one input. The typed list then had two entries, ⟪⟪O, O⟫, O⟫, while the token list had three leaves. A later substitution at the second entry was grafted at the second leaf, inside the inner f. Both faces got the same tokens and the same type.

**Repair.** `denote` now requires that each substituted tree has as many leaves as its typed list has entries. The counterexample is `mixed_refuted` in `SlotCohExamples.v`, beside a proof that both of its faces are well typed.

## What was checked at `3d0d44d1`

- **Build and axioms.** The full build passes. `rocqchk` reports no axioms, no type-in-type, no unsafe fixpoints and no assumed positivity.
- **Statements.** `kernel_typed_decided` changes from one unit of fuel to two, because this is the first head with premises. The bound is proved, not assumed. No other theorem statement in `Names.v` changes.
- **Leaf reading.** The equality test is right only if every accepted face has a tree whose leaves are the entries of its typed source, or one leaf for the whole source. The leaf check gives this for planar substitution. For L's composites of chains, which this version adds, it holds because every map after the first must have one leaf. Identities have one leaf.
- **Enumeration.** A Python copy of `denote` was compared with symbolic evaluation, on faces with up to 5 maps over f : ⟪O, O⟫ → O, h : O → O and k : ⟪O, ⟪O, O⟫⟫ → O, with identities and list objects as arguments. With the leaf check, none of 2,540 distinct faces shares its type and tokens with a different map. Without it, 98 of 3,844 faces with up to 4 maps do, so the test does find this defect. The chains in the test have length 2.
- **Rejections in Rocq.** Distinct nodes, wrong nesting, swapped slots, h ; h against h, an unused node, an unused object, a cell in Π, dimension 1, a malformed Π and a missing argument are all refused. Nesting, interchange, and planar substitution against L's composite are accepted.

## Limits

These are refused, which is sound: cells in Π, dimension 3 and above, other heads in the faces, and (SLOT-coh⊗). The spec allows them, so R8 still owes them.
