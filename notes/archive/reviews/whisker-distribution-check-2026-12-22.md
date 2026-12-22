# Independent check: wide {A, U, D₀} is conservative

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S65. Subject: `whisker-distribution-wide-2026-12-22.md` §§3–4 (PR 1283), "WD" below. "AU" is the part "Wide associativity and units by separate composition cuts" of `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`. D₀ is f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b) for k ≥ 1, with its mirror image. "Construction level" means the steps are named and their interfaces checked, not every diagram written out. Nothing here is formalized.*

> **Corrected 2026-12-22.** The second reading (`../../reviews/whisker-distribution-second-reading-2026-12-22.md`, W2–W4) found that §3's "Equivalence" paragraph does not prove contractibility, and that §3's cells are not a complex. The reductions, their termination and the normal forms stand. `../../whisker-distribution-resolution.md` gives another resolution, with a proof, in place of §3's equivalence and §4's cell model.

## 1. Verdict

**The argument passes at construction level, the level at which AU itself was read.** Wide ≈_{A,U,D₀} is conservative over CaTT_G in every finite context and dimension, variable form, relative to AU's inputs. So the surface may identify D₀ together with A and U, and the prompt on hold does not need to go out.

| WD §5, point to test | Result |
|---|---|
| 1. Chain resolution with AU's subdivisions and with constants 1_a | works, **with one convention of AU dropped** (§3) |
| 2. Cofibrancy for Berger–Moerdijk | enough holds, and full cofibrancy is not needed (§4) |
| 3. AU §2 lifting with nested D₀ | holds (§2) |

Two things were missing in WD and are supplied here: why the resolution is an equivalence (§3), and a model of its cells that is compatible with units (§4).

## 2. The target theory and its arities

- *Rank by rank.* The two sides of D₀ at output rank r have the same faces in the theory of rank r − 1: at k = r − 1 both have faces f ∗₀ s(a) and f ∗₀ t(b), and at k < r − 1 the faces are instances of D₀ one rank lower. So D₀ at rank r has no consequence at lower rank. Unequal ranks reduce to equal ranks by padding, using f ∗₀ 1_a = 1_{f ∗₀ a}.
- *Soundness.* D₀ holds in 𝔉, so the identity prescription for (ii) stands. All words equal under {A, U, D₀} agree in the target, also at tuples typed by conversion.
- *Lifting.* The two sides have the same ordinary positions. The two copies of f on the right lie on the common k-face, which contains all of f because k ≥ 1. So their lifts agree. This is the check already made for the raw-parallel theorem (`semistrict-surface-gray-kernel-r2-partial-2026-12-22.md` §1). An equality used inside the type of a head lives over the arity of that head. The head lifts as a whole, so nesting adds nothing.
- *The rank operad.* The word part is P ⋊ Act. Each arrow pair h = (f, g) acts on the lower cells and commutes with all compositions at cuts ≥ 1, by D₀ in rank r − 1. An operation has one normal form: a reduced tree of lists over the cuts ≥ 1, with one action at each leaf. No two operations of different cuts are related beyond the constants. In particular no exchange follows, so the Eckmann–Hilton argument does not start.

## 3. The chain resolution

**Reductions.** Generators are actions h, lists p at a cut, and constants 1_a. The reductions are
- h h′ → (hh′), and p ∘ p′ → spliced list at the same cut;
- h ∘ p → p^h ∘ (h, …, h), where p^h has gaps h·a;
- p ∘ 1_a → the list with a merged into its gap, and h ∘ 1_a → 1_{h·a}.

They terminate. The overlaps are h h′ h″, h h′ p, h p p′, p p′ p″, and with constants h h′ 1_a, h p 1_a, p p′ 1_a. All are confluent. The one asked about is h ∘ p ∘ 1_a. One way gives p with a merged, and then the gap entry h·a. The other gives p^h with h ∘ 1_a = 1_{h·a} inserted, which is the same list.

**The convention to drop.** In AU, the composite of an action with 1_a is recorded as a chart (f ; a ; g) with a distinguished cell, not as 1_{h·a}. With that convention the overlap h p 1_a does **not** close: the second way stops at p^h with (f ; a ; g) inserted, which does not splice into the list at cut i. AU needed the convention because there a contracted edge keeps the chart of the tree. Here the cell for h ∘ 1_a has its own chart h·D_d. Its two ends are the graft and the constant 1_{h·a}, whose chart D_d maps to h·D_d by a ↦ f ∗₀ a ∗₀ g. So distinguished cells are not needed.

**Subdivisions.** Take the nerve of the subdivision categories, and use the reductions in each simplicial degree. An action sends a subdivision a = a₁ ∗ᵢ … ∗ᵢ a_m to h·a = h·a₁ ∗ᵢ … ∗ᵢ h·a_m, by D₀ in L. So actions are functors on subdivisions, and the face maps respect the reductions. The presentations over a fixed normal form have the initial element of AU §4 at each gap and at each leaf action.

**Equivalence.** WD says this follows from confluence. The argument is as follows.
- A cell is a tree t of generators with a chosen set S of reducible edges, of dimension |S|. An edge from a list down to an action is never reducible. So every connected cluster of S is a chain of actions above a tree of lists at one cut, as WD claims.
- Over a fixed normal form, the space of cells is simply connected, because all overlaps are filled and the reductions terminate (Squier's argument).
- It is acyclic, because this is the resolution by chains of a quadratic convergent presentation (Anick's argument, in the free nonsymmetric coloured setting). As a check, the Euler characteristic is Σ_t Σ_S (−1)^{|S|}, which counts the trees with no reducible edge, and there is exactly one.
- So each component is contractible.

The argument never uses that h·a determines a, which would be false in general.

## 4. Cells, charts and the action

**A model of the cells.** WD lists the faces but gives no simplicial set. One is needed because a subdivision can end in an empty list, so a generator can become an operadic unit. Use metric trees with level lines, as for the multiplihedra:
- the lists of a cluster form a tree with edge lengths in [0, ∞];
- each action h_j is a line crossing the tree at one common distance from the root, above, at or below a vertex, with h₁, …, h_m in order;
- an infinite distance is a graft.

If h_j becomes a unit, delete its line. If a list becomes a unit, delete its vertex and add the lengths. These rules commute, so the construction is functorial in subdivisions and in the lower data. A line below a vertex crosses all branches at the same distance. This is exactly why p ∘ (h, h′) with h ≠ h′ occurs only as a graft. The cells are polytopes. The singular complex of this topological operad is the simplicial operad needed.

**Charts.** For a cluster h₁ … h_m over a tree with spliced chart J, the chart is H·J, where H is the concatenation of the arrow lists. It is a finite globular tree of height ≤ r. Each constituent of each face maps to it by a substitution:
- a list that has been crossed by some of the lines: z ↦ (the product of those h_j) acting on z. This is typed, because the seams of J go to seams;
- an action above other factors: its slot goes to the readout below it;
- a leaf action: the inclusion.

These maps compose correctly by A at cut 0 and by D₀. All readouts agree with the readout of H·J by D₀ in V_r. So AU's lifting step applies to each cell, relative to its boundary and to time one.

**Grafts need no chart.** For p ∘ (h, h′) the parent receives the output path of each child, as for lists of different cuts in AU. The compound context that WD wants to avoid never occurs.

**Berger–Moerdijk.** AU §6 uses that the two operads are Σ-cofibrant with cofibrant units, that the map is a profilewise equivalence, and that the construction is natural in L. The symmetrization of a nonsymmetric operad has free symmetric actions. So cofibrancy of the resolution as an operad is not required for the comparison. Freeness of the cells is used only to construct the action. The remaining heads are added freely, and an action above such a head is not reducible.

**The rest of AU.** §§6–7 use only the action with paths, naturality in the formal coefficients L_Q → L, and the fact that no root equation has rank above r. All three hold.

## 5. Scope

- The variable form only, as for AU.
- The result inherits AU's inputs and level. AU has been checked independently (`semistrict-surface-answers-2026-12-22.md`).
- D₀ excludes k = 0, which would be I₀. Nothing here covers D₀ with an exchange I_j, and no decision needs that.

## 6. Open items

| Item | Owner |
|---|---|
| Retire the prompt `archive/conjectures/retired/semistrict-surface-whisker-distribution.md`, and carry {A, U, D₀} into T₁ | "Settle what the surface may identify" (S65) |
| Add §3's convention and §4's model to the write-up in WD §4 | same thread, proposed |
| Agda (standard 9): the reductions of §3 and their seven overlaps | same thread, as proposed in WD |
