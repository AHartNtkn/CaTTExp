# Review of PR 4717: data entries hold in their own item only

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-31. First read at `9ff884ddc`, then at `f1011e692`.

**Verdict at `f1011e692`: holds,** for the data entries, Inv from `Trunc(C, 1)` at every level ≥ 2, the export, and the cones with 2-cells between composites (last section).

**The fault (S203), found at the first reading and also on main then.** Items share the variables of their contexts, and the checker kept data entries, and what was built from them, from one item to the next.

- With `let same (A : *) := A`, after an item with `{g : Trunc(same(A), 0)}` the same item without g was accepted: a cell was inverted without data. A test that the final term names only variables of its context does not see this, because the term is c⟨m⟩, the name of a derived inverse of m.
- A context could use a datum before the entry that gives it.
- At the first reading, a right item was refused: the filler of a `Trunc` entry was that of an earlier item.

The export to Rocq left such items out, so the second check never accepted one. No vignette depended on the fault: all pass with the repair.

**The repair.** The data entries are one record. It is emptied when an item starts and when a context opens, and everything that can depend on it is forgotten when it changes. The types of a context may name only earlier entries. The tables that are kept hold closed heads, registered closed data, and built terms that are checked again where they are used.

**A test over the vignettes.** From each of the 188 checks and refused items with a `Trunc` or `Grpd` entry, two items were made: one with the entry written through `same`, and after it the same one without the entry. The verdict of the second was compared with its verdict in a file that never has the entry. Without the repair 41 of 188 differ. With it none does, and 150 of the items with the entry are accepted.

All 263 numbered vignettes pass. **Rocq** accepts every exported item of vignette 290 (124; it was numbered 280 then) and of my file (107); vignette 19 has 83 accepted and 3 refused by both.

**Cones with 2-cells between composites** (`checker/src/acends.rs`, vignettes 21 and 291, then 281). β at a 2-cell, η and Λ on cells for entries a_y ; θ′ → a_x ; θ with each map optional, such as comma objects. No rule is added: each step is a coherence over a generic context, or a term of (nat), (unit) and (nat-β), and the kernel infers its type. The reader of a cone's ends refuses a map that uses the cone itself.

- Accepted beyond the vignettes: two 2-cells in opposite directions, two parallel ones, three with and without maps after the legs (η, and β at the last), Λ on cells for two parallel 2-cells, F = G, a composite and an identity after a leg.
- Refused: Λ on cells with its two squares exchanged, and a 3-cell in the cone.
- Rocq accepts all exported items of vignette 291 (134), vignette 21 (586) and my file (119).
