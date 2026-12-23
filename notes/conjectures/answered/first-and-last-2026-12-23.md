# First and last structures by one comparison

Proposal for [sheet §6](../../../spec/kernel-summary.md#6-objects-with-a-universal-property-ch-9-93-ch-6). Paper argument. [Proofs and tests](first-and-last-proofs-2026-12-23.md) include a [comparison with S122](first-and-last-proofs-2026-12-23.md#relation-to-s122).

**Ask whether a cone of carriers lifts to a cone of structures in a contractible space of ways.** There are two ways we use this question. Sometimes we assemble many structures. Sometimes we carry one piece of data along one map. In both cases there is one comparison to check.

For example, suppose we have structures `S(Xᵢ) → T(Xᵢ)` and a cocone to X. What we get and what we need are
```
                 colim S(Xᵢ) ─────→ T(X)
                       │             ║
                       ↓             ║
                      S(X) ─ ─ ─ ─→ T(X).
```
If the vertical map on the left is invertible we are done. Now let the family have **one member and the leg be any map**. The comparison is just S(h). A fixed input passes. This is precisely the check we need to carry a term in (nat). We never needed the target to preserve colimits.

## Proposed text

A signature consists of carriers and entries as in §6. A carrier may specify **which diagrams determine one another**. Write `X[q]` for a carrier on which restriction along q is invertible, where q is a map between globular pasting diagrams. This is data in the context, as explained below. The empty list of requirements gives X.

Mark the carriers that vary. Read an entry, including a cell entry, at its underlying multimap `(S⃗ ▸ T)`. Write S for the **whole ordered input**, including the position of a cell's gap. Both S and T must act on maps of structures. At each entry check **the comparison on the side from which the missing map has to be obtained**.

| Legs on carriers | Comparison required invertible | Use |
|---|---|---|
| Into the family, a limit over the base t | T(X) → lim T(Xᵢ) | first |
| Out of the family, a colimit | colim S(Xᵢ) → S(X) | last |
| Into one member, any map h | T(h) | restrict an entry |
| Out of one member, any map h | S(h) | transport an entry, including the motive of (nat) |

In the first row include t and all the maps to it in the diagram. In the last two rows vary only the marked parameters and hold the other carriers fixed. For (nat) the entry is **C alone** over the generic morphism out of σ. For (unit) the space of whole morphisms to or from the universal structure, with the competitor fixed, is contractible. Its paths are invertible, so any motive works.

Keep the conclusions (form), (lift), (unit), (unit-β), (nat), (nat-β), and the morphism telescope of §6. Keep (shape) and the residuals on lists. A comparison in this table is a judgment on syntax. No limit over a variable diagram is a term.

## How to check the table

Think of **two passes over the same entry**. For example, inside μ, can I move a competitor back along a change of the outer parameters? Then, if I want to use this μ as an input, can I glue competitors when both the parameters and the carrier change? The first pass explains functoriality. The second explains preservation.

* **Variables and weakening.** A carrier takes the legs it is given. An expression with no varying data takes identity legs. Thus a projection preserves a limit or colimit computed on carriers. A constant preserves limits **over its value at t**. A fixed noninitial object fails the empty colimit test. For the one-leg rows use independence of the marked variables.
* **Binding.** To show that a smaller first structure acts on a parameter map, **restrict** a competing structure. For a smaller last structure, **transport** it. Use the corresponding one-leg row, marking the parameters and fixing the inner carriers. The base must be fixed. This is the covariance check, recursively at every depth.
* **Binding again.** A last structure preserves limits if its body passes the limit row **jointly in parameters and inner carriers**. Dually, an unbased first structure preserves colimits if its body passes the colimit row jointly. In each case also require the preceding map check. A selected carrier of a simultaneous structure works the same way.
* **Inputs.** Tensoring on either side by fixed inputs preserves colimits. Pullback along a displayed fibration over a fixed object does too, in the slice. Apply these facts by composition. For a cell, insert its fixed shape in its actual gap and keep its boundary. No exchange is involved.

Here and in the proof, independence refers to the object positions. Ends of cells can be arbitrary well-typed terms. Dependence through a map to a fixed base is tracked by its commuting triangle. A new opaque object depending on the varying data has no certificate just from its name.

For instance, to use `∀(W, a : W → X, b : W → Y)` as a first target, transport a pair along X and Y, then check X and Y for limits. To use `μ(Z, a : X → Z, b : Y → Z)` as a last input, restrict along X and Y, then check X and Y for colimits. This admits **X ⊔ Y** as one input. It also admits **X ⊔ X** by using X at both injections. It refuses **A ⊔ X** for arbitrary fixed A, at the single entry a. Counting occurrences in the answer would get this wrong.

## Where the core went

For q : P → Q the requirement on a carrier is inverse data on
```
                q* : [⟦Q⟧, X] → [⟦P⟧, X].
```
Use the lax cotensor with the parameter on the left. This tests diagrams in families. The **pasting lemma** in the proof says that these carriers admit limits and colimits computed on the underlying objects. So the very same projection rule applies to every carrier. No operation with arbitrary source [⟦P⟧, X] has been admitted.

Take q to collapse the walking arrow to the point. Then q* includes the identity arrows. Its invertibility says exactly that every arrow is invertible, in families. Thus
```
             Core(Y) = ∀(X[q], e : X → Y)
                 |W| = μ(X[q], η : W → X).
```
The only entry to check in the first line has input X. In the second it has output X. Collapse Dᵏ onto Dᵏ⁻¹ for the k-core.

**Smallest implementation.** A globular pasting diagram is a string of suspended smaller diagrams. Compare the vertex lists by the map q. If the map of lists is bijective, descend into the corresponding intervals. At the first depth d with a non-bijection, starting at zero, write the two existing entries `Inv(ev_{d+1})`. If there is no such depth, write nothing. For a list of maps use the shallowest failure. This is a presentation of the carrier condition. It needs no new term former. The [pasting lemma](first-and-last-proofs-2026-12-23.md#the-pasting-lemma) proves the interpretation and explains the distinction between this presentation and exporting literal inverse terms for arbitrary q.

**Why this stops at pasting diagrams.** If we allowed the collapse of the free loop to a point, we would require every endomorphism to be an identity up to equivalence, in families. Each walking arrow passes. Glue two of them end to end and identify the last point with the first by a pseudo pushout. The two arrows now make a nonidentity loop. Thus even invertibility of a restriction map can fail to survive gluing.

**What this costs.** One still owes a theorem about the ambient category. Existence of cores does real work. The gain is to place that work in a theorem about maps of pasting diagrams, independent of first versus last. We can even keep the small presentation and the current range of sources for a first implementation. The joint colimit check above is a genuine extension. The example X ⊔ X shows what it buys.
