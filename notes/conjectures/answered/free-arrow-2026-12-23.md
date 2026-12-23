# What it means to take an arrow as input

**Replace both the disk clause of (shape) and (tensor) by the universal property of the free arrow, stated for cells.** Keep multimaps, the two residuals on lists, and the definition of the tensor of objects as a first structure. The change belongs in [sheet §6](../../../spec/kernel-summary.md), where we say what a free object does in an input. The comparison in §8 becomes a theorem.

Here is the test case. Write I for the first object with two points and an arrow i : 0 → 1. How does one give an oplax transformation between two functors out of I? Give its components at 0 and 1 and its naturality cell at i. The **type** of that cell is already determined by coherence. Require that giving those three values is a universal way to give the transformation. Say the same thing for a map and for every higher cell.

The earlier choice to change was to stop the universal property of an input at **maps** and restart it with a different representing object for every dimension. That gives two routes to a square. One can apply interchange to the two generic arrows, or represent an arrow of maps out of I by adding a second object input. Coherence supplies the restriction from the second description to the first. It has no introduction or uniqueness principle for that restriction.

## The proposed line on the sheet

> In any list of inputs, a directed cell immediately before the free arrow input is given by its values at the two points and its coherence at the arrow. These data admit a lift with the displayed comparisons. The lift, including its comparisons, satisfies (unit) and (unit-β). A map counts as a cell of dimension zero.

Here are the types. Use M(L,R;Z) for the judgment of multimaps with those inputs and target Z, with cells in the gap between the lists. Let Gⱼ(M) denote the finite context consisting of a directed j-cell **with all its faces** in that gap. A point of G₀(M) is just a multimap. I·R means I followed by the list R. These are abbreviations for syntax. There is no type of contexts.

Take F in Gⱼ(M(L,I·R;Z)). For each entry a of its globe, take the three terms

    a₀ = a[0]          a₁ = a[1]          aᵢ = the total cell of a with i.

Brackets here plug a nullary term into the indicated slot. All three outputs live in the gap of M(L,R;Z). If a has dimension d, their dimensions are d,d,d+1. Use **the same planar operation case** for the three terms, first over a variable object with a generic arrow, then substitute the universal arrow. The word has the shape of a before the arrow. The ends of aᵢ are pastings of the two values and the earlier faces at i. Call the resulting telescope Cⱼ(M) and the substitution into it Rⱼ.

    F in Gⱼ(M(L,I·R;Z))       ↦       Rⱼ F in Cⱼ(M(L,R;Z))

    Given b in Cⱼ, lift to (F, κ) with κ : Rⱼ F ≡ b.
    Contract any such (F, κ) to the lift by (unit), with (unit-β).

The comparison is a list, one ≡ per entry, after moving over the previous comparisons. Use the existing dependent motive of (unit) on that entire list. In particular the rule makes no judgmental equation. An equivalent reading fixes the proper faces of F and asks for just the three new entries at its top. Take fibres over the lower faces in one direction and lift the faces in order in the other. [Proof notes §1](free-arrow-proof-2026-12-23.md#1-what-an-equivalence-of-data-means) spell out the moves.

### First three cases

* **Map.** Give x,y and u : x → y. Obtain f : (L,I,R ▸ Z) with those values. This is exactly (shape) at 1.
* **Arrow.** Fix f,g and write u=f[i], v=g[i]. Give
  ```
  a : f[0] → g[0]        b : f[1] → g[1]
  s : u ; b → a ; v
  ```
  Obtain an arrow from f to g in the gap before I. Its value at i is s, after the two component comparisons. This is the [oplax direction](../../conventions.md) for transformations of maps out of the **second** factor. Read across the first factor, the same square is lax. Coherence does not supply the reverse filler.
* **2-cell.** Between two such arrows with data (a,b,s) and (a',b',s'), give p : a → a', q : b → b' and
  ```
  s · (p ▹ v)  →  (u ◃ q) · s′ .
  ```
  Here · composes 2-cells in execution order. This third entry is free even when all the displayed lower cells have been fixed.

The rule always inspects the same three generators of **one** input. No other input is required to be free. It makes sense before defining an object tensor, a higher disk object or an internal hom. It is asymmetric because the list is ordered. The opposite side will follow. An intervening object blocks this use of the rule. Equivalences between maps still have no gap, and an equivalence at fixed ends is still distinguished from one allowing the ends to move.

## Why this suffices

1. At dimension zero the rule represents arrows in any gap by inserting I.
2. Suppose we can represent j-cells by inserting the free j-disk. Insert it immediately before I, and apply the new rule. Maps with those two inputs now give precisely the labellings of the cylinder of a j-globe. Its top generator has dimension j+1.
3. **Every (j+1)-globe is a retract of that cylinder.** Make the two end diagrams constant at the two objects of the globe. Put the positive-dimensional faces of the globe across the cylinder, with units inserted where necessary. Reading off the top cell and its actual globular boundary gives the original globe up to coherence. The same retraction works on the representing objects. Consequently the ordinary restriction at the free (j+1)-disk is an equivalence even with arbitrary side inputs. This proves (shape) by induction. The [proof](free-arrow-proof-2026-12-23.md#3-recovering-shape-with-side-inputs) constructs both inverse laws. Just collapsing the ends in the strict decision procedure would leave a gap here.
4. With no side inputs, step 2 identifies maps out of the tensor of the two objects with labellings of that cylinder. The equivalence is restriction along the **specified** comparison of §8. This gives every pair (j,1). Attaching one cell at a time gives the other pairs, then all lists of pasting contexts. Conversely the current sheet proves the free arrow rule with the same comparisons.

For example, a multimap on (I,I) is first an arrow of maps out of the second I, then the square above. The universal such multimap therefore exhibits I ⊗ I as free on the square. The lift of the generic square gives the inverse map.

## What changed in strength and in implementation

The proposed basis and the current one give each other's rules. **The independent content lives in the positive-dimensional part of freeness.** In [the acyclic-family model](../../tensor-rule-independence.md), at cutoff 1, an arrow of maps out of I has one naturality 2-cell. Its restriction gives a constant family. A square carrying the generic nonconstant family has no lift. At cutoff n the same failure first occurs at j=n. Thus neither ordinary initiality of I nor the square alone will do.

[S123 proposes a simultaneous lift for adjacent disks](../../tensor-as-lift.md). I would use that as the **derived rule for writing proofs**. It matches the input word of SC and treats all arities uniformly. Its two-disk case already asks for precisely the missing equivalence on maps. As a primitive I prefer the rule above, which explains the same result by how one evaluates a cell on a single arrow. Even the whole family of higher **single** disk input rules is recovered. The globular cells of CaTT and their planar coherence patterns survive unchanged. See [the comparison with S123](free-arrow-proof-2026-12-23.md#the-simultaneous-lift-in-s123).

The object tensor itself was a sound choice. It represents a list of arbitrary objects, including variables for which no presentation by generators is available.

I recommend this as the mathematical specification. For a small trusted implementation there is a tradeoff. The current comparison is closed and has [short metatheory proofs](../../shape-form-metatheory.md). The new statement has parameters and dependent comparisons. The simplest implementation path is to elaborate it to the existing rules by [§5](free-arrow-proof-2026-12-23.md#5-the-current-sheet-proves-the-proposal). A kernel adopting the new basis directly should check displayed boundaries as in [§6](free-arrow-proof-2026-12-23.md#6-checking-and-scope). It would need a fresh audit of the term formers and their metatheory.

This is a design proposal and paper argument against the sheet at `a8197f28`. The specification, checker and formalisations are unchanged.
