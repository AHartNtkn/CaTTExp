# (SLOT-coh) with cells: check of the two proposed forms

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger S40(e1). Subject: `archive/reviews/slot-coherence-check-2026-12-22.md` §2 (repaired side condition for directed cells) and §3 (invertible cells in every slot). Argument level throughout. Nothing here was run in Agda, which has only the bare form.*

## 0. Verdict

**Both forms are sound. The form with invertible cells needs one change to its variable condition: as written it refuses ⟪L, α, R⟫, the instance it was made for. With the change it gives naturality in every slot for cells that are derivably `inv`. It does not give it for cells that are invertible only by an infinite tower, and the unmarked gluing for C5⁺ uses those too.**

| Question | §3, invertible cells | §2, directed cells |
|---|---|---|
| Sound in ∞Cat with the lax Gray tensor, every dimension | **Yes** (§1.1) | **Yes**, with both clauses of the repair (§2) |
| Inverts a lax interchanger? | **No** (§1.2) | **No** |
| Decidable, stable under substitution | **Yes** (§1.4) | **Yes** |
| Gives what it claims | **Not as written.** Repair in §1.3 | Yes |
| Naturality in invertible cells in every slot | **For derivably `inv` cells** (§3) | – |

## 1. Invertible cells in every slot

### 1.1 Soundness

Let Π have nodes f, each with a pasting context P_f of cells in its hom, all marked `inv`.
- *Assignments.* An invertible cell of Hom(Φ, y) is a cell of the mapping space M = Map(⊗Φ, y). So an assignment for a node with its cells is a map from P_f with all cells inverted into M. A globular pasting context is an iterated gluing of disks along disks, so inverting its cells gives a contractible space. Hence assignments of (f, P_f) are assignments of one map, up to contractible choice. This holds in every dimension.
- *Destructors.* In A one may use α⁻ˡ, α⁻ʳ and the cancellation cells, at every level. The space of bi-inverse data of an invertible cell is contractible, and so is the limit of the tower. Adding them does not change the device. This needs the two-sided form of (DES): a single inverse with two unrelated cancellations would add a loop.
- *Images.* So the free monoidal ∞-category on Π is F_mm of the collapsed context, whose homs are discrete. Every map term has a specified path to its forest, and every cell term a specified homotopy to the canonical path. For L's coherences on these cells, the operation case included, this holds because all their inputs are invertible. The filler then exists and is unique up to contractible choice.
- *The slots.* – ⊗ R and L ⊗ – are functors of underlying ∞-categories, so they act on cells of M of every dimension. No time slot is moved.
- *Repeated nodes.* In g ; g with α : g ⇒ g′, one occurrence may use g and the other g′. The forests agree after collapsing, and the canonical path uses α at each place separately. This is sound.

The filler inherits L's open end (S2′), as the bare rule does.

### 1.2 What it cannot invert

Take nodes f and g in disjoint slots with cells α and β. The rule fills the interchange square of ⟪α, –⟫ and ⟪–, β⟫, in both directions. That square is invertible in 𝒱, because α and β are. An instance with a lax α is not available, since substitution must preserve marks. If only β is marked, α cannot be a cell of Π in this form.

Two exclusions are needed, and the rule should state both:
- *Pasting shape.* α, β : f ⇒ f′ in parallel, or a loop α : f ⇒ f, give a space with a loop. The review says this for the first.
- *Marks on nodes.* A node, which is a map, stays unmarked. `inv` on a node would make Π's device a localisation of F_mm(Π), whose homs are not forests.

### 1.3 The variable condition is too strong

**Defect.** The rule asks that both sides use *every* variable of Π, types included. Take Π = (…, f, f′ : (Φ ▸ y), α : f ⇒ f′ `inv`) and the type ⟪L, f, R⟫ ⇒ ⟪L, f′, R⟫. The left side uses f and the variables of its type, but neither f′ nor α. So the type is refused, and ⟪L, α, R⟫ is **not** an instance. In CaTT and L such types belong to the operation case, and §3 has none. The other claimed instances, the composition law and the naturality of `nest`, `unit` and `swap`, are accepted, because their sides contain α. But their types mention ⟪L, α, R⟫, so they need `sc` or the missing instance.

**Repair.** Replace the condition by:

> the two lowest maps have equal forests after collapsing, and every *collapsed node* and every object of Π occurs in them.

So each side has to use some vertex of each P_f, and not all its cells. The first half is what soundness uses (§1.1). The second is the analogue of fullness, at the level where the device sees it. Then:
- ⟪L, α, R⟫ is an instance, at every level of α, and so is its reverse. The `sc` clause for R nonempty is redundant.
- ⟪L, α, R⟫ ; ⟪L, α⁻ˡ, R⟫ ≅ 1 and ⟪L, α⁻ˡ, R⟫ ≅ ⟪L, α, R⟫⁻ˡ are instances. The first would also be refused before, since 1 does not use α.
- For a single unary node this restates facts that already follow from (DES), such as α⁻ˡ ≅ α⁻ʳ.

On a bare Π it is the condition in Agda, unchanged.

All heads of this form are invertible, so the mark clause "every head is `inv`" is sound here too.

### 1.4 Decidability and stability

- *The condition* reads a closed telescope. "P_f is a pasting context" is ⊢ps in the hom. Collapsing renames each vertex map to its node. Forests are compared structurally.
- *Substitution* acts only on the arguments and preserves their marks (spec §3.2), so the condition does not change.
- *Implementation.* The present check refuses marked entries (`BrepMMSlot`, module `SlotCoh`). This has to be relaxed for cells, and kept for nodes and objects.

## 2. Directed cells

**The repaired condition is right.** A cell on node n is a map (Φ_n, D¹) ▸ y. To extend it to the total composite, its time slot must pass every input to the right of n's own. If n's tree is the last one and every slot on its path to the root is the last, there are none. The slots of several such nodes then stand in the order leaf first, which is L's order. If an input stands to the right, the needed map is in general the swap that does not exist.

*Both clauses are needed.* The review's counterexample ⟪f, z⟫ ⇒ ⟪f′, z⟫ is right. Linearity is what makes "the last tree" and "the total cell" well defined. The order of the trees is not in Π. It is read from the lowest maps, and this is decidable.

*Slightly stronger than necessary, with no loss.* If everything to the right of n is a closed tree, as in ⟪f, c⟫ with c : ( ▸ z), no input is in the way, and the cell exists. It is already derivable: ⟪f, c⟫ ≅ f ; ⟪y, c⟫ by `swap` and `unit`, and α is whiskered with ⟪y, c⟫.

**Combining the two forms.** Collapse the `inv` nodes, wherever they are, and let the spine nodes keep directed cells. This is sound: a Gray tile with an invertible factor is invertible, so inverting the cells of the collapsed nodes gives 𝔉_mm of the collapsed context. The variable condition is then L's on the directed nodes, in both clauses, and §1.3's on the collapsed ones. A head is `inv` in the coherence case. It is not `inv` in general in the operation case.

## 3. What C5⁺ gets

With §1.3, the slot action respects every CaTT operation on derivably `inv` cells, in every slot and coherently. The reason is that each such law is a type over nodes with pasting contexts. So on the class D of derivably `inv` cells the planar structure is natural.

**This is not yet naturality on 𝓕₀.** The mapping spaces of 𝓕₀ are those of 𝓕̂. Their paths are all invertible cells, including those with only an infinite tower of inverses, and such cells exist without any derivable mark (`c5plus-gluing-third-reading-2026-12-22.md` §1). For such an α : f ⇒ f′ and R nonempty, no rule forms ⟪L, α, R⟫: a lax α is not admitted there, and α has no mark. So "the underlying ∞-category 𝓕₀ is monoidal" does not follow from any rule that reads marks. I have no proof that it is false.

This is the obstruction already found for FULL (`kernel-soundness.md` §35.1), at a new place. It has the same two ways out:
- glue along paths in D only (§35.3 there, the marked-gluing prompt). The repaired rule supplies what former 3 needs there;
- keep the unmarked gluing, and show that ⟪L, α, R⟫ exists for tower-invertible α. For R a free shape this looks possible, because cells out of ⟦Θ⟧ are given by data. For a general R I see no argument.

So former 3, the tensor, belongs on the list of rows that need the marked gluing. The bare rule and the row equivalences are not affected.

## 4. Open items

| Item | Owner |
|---|---|
| State the `inv`-cell form with §1.3's condition, unmarked nodes, and pasting contexts of cells; then drop the `sc` clause for R nonempty. Encode it | "Settle chapter 8's multimap judgment" (S40(e1)) |
| Directed form with the repaired condition of the first check, §2 | same |
| Former 3 in the gluing: use paths in D only, or treat tower-invertible cells (§3) | "Prove the whole kernel sound" (E11) |
