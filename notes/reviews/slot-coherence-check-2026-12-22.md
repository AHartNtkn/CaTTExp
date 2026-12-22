# Check of (SLOT-coh), coherence of planar substitution

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S40(e1). Subject: `slot-coherence.md` (PR 1472), spec §8.1, `Binder/BrepMMSlot` `SlotCoh`. The arguments are at argument level. The tests are in Agda (`tools/researcher-checks/slot-coh-2026-12-22/Brk.agda`), because the Rust checker has no planar-substitution coherence.*

*Corrected 2026-12-22 after `slot-coherence-cells-check-2026-12-22.md`: the variable condition of §3, and its reach. "Every variable of Π on both sides" refused ⟪L, α, R⟫, the instance the form was made for. The form gives naturality for derivably `inv` cells only.*

## 0. Verdict

**The bare rule (note §2.2, the one in Agda) passes: sound, decidable, stable. The form with cells (§2.3) needs a tighter side condition. The rule does not yet give everything the canonicity response assumes, and §3 gives a form that closes most of what is missing.**

| Question | Verdict |
|---|---|
| Bare rule sound in ∞Cat with the lax Gray tensor, every dimension | **Yes**, sharing L's open end (S2′) |
| Can it invert the Gray interchanger? | **No** (§1.2) |
| Cell form §2.3 | **As worded, it can be read to admit a cell that does not exist** (§2). Easy repair |
| Side condition decidable, stable under substitution | **Yes** for the bare rule (§1.3) |
| Coherent biclosed structure | **On maps, yes**, including an invertible associator. Four things are missing (§4) |
| Naturality in invertible cells, every slot | Not given. **A form that gives it for derivably `inv` cells is in §3** |
| CaTT style | **Fits**, with one real difference (§5) |

## 1. The bare rule

### 1.1 Soundness

Let Π be bare. A node assignment in 𝒱 extends to a strong monoidal functor φ from F_mm(Π), whose homs are discrete. Three points could have failed.
- *Mapping spaces of 𝒱 are not discrete.* So "s₀ and u₀ have equal images" does not by itself make fillers unique. The note handles this correctly: each cell carries a homotopy to the canonical path through φ, so two parallel cells are compared through that path and not through a claim about the space of all fillers.
- *Contexts that are not trees.* A node may occur twice (h : x → x, used as h ; h). Occurrences in s₀ and u₀ are matched by their position in the common forest, and every map inside a higher cell of A has the same forest. So the instance is a substitution instance of one over the linear tree. Free planar operads have discrete operation spaces with loops as well.
- *Eckmann–Hilton.* Two scalars ( ▸ ⟪⟫) commute in two ways, so a rule identifying the two would be unsound. A node's output is an object *variable*. For a, b : ( ▸ x), the forests a | b and b | a differ, and the rule refuses to identify them, before or after substituting x := ⟪⟫. Tested.

### 1.2 The Gray interchanger

- *swap.* It compares (f ⊗ 1) ; (1 ⊗ g) with (1 ⊗ g) ; (f ⊗ 1) for **maps** f and g. Both are f ⊗ g, because ⊗ is a functor on maps. The interchanger is not between these two. It compares cells *inside* homs.
- *Cells hidden in maps.* A lax cell can enter a bare Π as a map with a time slot, f : (A, ⟦D¹⟧ ▸ S) and g : (B, ⟦D¹⟧ ▸ S′). Then f ⊗ g is a map out of (A, ⟦D¹⟧, B, ⟦D¹⟧), and swap keeps both slots in place. Extracting a mixed cell restricts along an L substitution D² → D¹ ⊗ D¹. That is no planar composite, and the reverse one does not exist in L. So no reverse interchanger appears.
- *Dimension ≥ 2.* A bare Π has no cells, so every cell of A is invertible with identity image. L's interchanger applied to such cells is invertible in 𝒱 as well. The rule adds no directed cell and inverts none.
- *Only cells of dimension ≥ 2.* A one-dimensional type is refused, so no new map arises. Tested.

### 1.3 Decidability and stability

The image is computed by recursion on a finite term, and forests are compared structurally. The telescope Π ▸ A is closed, so substitution acts only on the arguments, and the side condition is literally unchanged. Heads outside the list are refused at every level of A. A variable of an enclosing binder is refused too: `kindsOf`, `img` and `okTm` accept only variables of the innermost telescope. What is not proved is `BinderLaws` for `pc`, as the note says.

### 1.4 Tests

| Test | Result |
|---|---|
| ⟪L, 1_⟪U,V⟫, R⟫ ; ⟪L, m, R⟫ ≅ ⟪L, m, R⟫ (flat list to nested list, then m) | accepted, and it type-checks at a context |
| two nullary nodes in two slots, both orders | accepted, type-checks |
| the same two, exchanged (braiding) | refused. The exchanged term is well typed |
| h ; k against k ; h, loops on one object | refused |
| (h ; h) ; h against h ; (h ; h) | accepted |
| h against h ; h | refused |
| cell entry in Π; one-dimensional A | refused |
| a type containing ⟪E, nest⟫ (`sc` applied to a slot law) | refused, although ⟪E, nest⟫ itself is well typed (§4, item 2) |
| ⟪nest, E⟫ (R nonempty) | ill typed: the law has no `inv` mark (§4, item 1) |

## 2. The cell form (note §2.3)

**Defect: "right spine" does not say what happens in a forest.** A node is on the spine if every slot *on its path to the root* is the last one. Maps may have a list as target, so images are forests, and the root of any tree has an empty path. So the root of a tree that is **not the last** counts as a spine node.

*Counterexample.* Let Π have objects x, x′, z, nodes f, f′ : x → x′ and a lax cell α : f ⇒ f′. The type ⟪f, z⟫ ⇒ ⟪f′, z⟫ is then an operation-case instance: the total cell is α next to the wire z. This is ⟪[], α, z⟫ for a lax α, which the note itself excludes. It does not exist in 𝒱. Take x = ⊤, x′ = z = D¹ and α the generic arrow of D¹. The cell would be a map D¹ ⊗ D¹ → D¹ ⊗ D¹ that swaps the two factors on the boundary, so it would send the generating 2-cell to its reverse. This is the counterexample of `reviews/multimap-interpretation-2026-12-22.md` §5.

**Repair.** A node may carry directed cells only if
1. its tree is the last one of the forest **and** every slot on its path to the root is the last, and
2. Π is a linear planar forest: each node and wire is used exactly once.

Clause 2 is needed for the wording and not only for tidiness. "Spine" is a property of an occurrence: in g ∘ (g, x) one node g is both on and off the spine. "The total composite", whose Gray tensor is the device, is defined only when Π determines it. Nothing is lost, since other cases are substitution instances.

With the repair the form is right at argument level. A ⊗ – acts on lax cells, precomposition keeps the time slot last, and along the spine the slots appear leaf first, as in L. The spec's phrase "cells only on the right spine" needs the same words.

## 3. A form with invertible cells in every slot

The note asks for this and calls it plausible. It can be had with almost no new device.

**Rule.** Let each node carry a **pasting context** of L-cells in its hom, every cell of it declared `inv`. Collapse each such node, with all its cells, to one node. Then apply the bare side condition to the collapsed context: equal forests at the lowest level, with every collapsed node and every object of Π occurring in both. Nodes themselves stay unmarked. The conclusion is invertible, as in the bare rule. The allowed heads in A grow by the destructors of `inv` on Π's cells.

**Why it is sound.**
- An assignment of such a node in 𝒱 is a map from a pasting context with all cells inverted into a mapping *space*. (In 𝒱, `inv` means invertible, since 𝒱 is coinductively complete.) A pasting context is contractible, so this is the same as one map, up to contractible choice.
- So the free monoidal ∞-category on Π with these cells inverted is F_mm of the collapsed Π. It is still discrete, and §1.1 applies word for word.
- Slots with R nonempty cause no trouble: ⊗ is a functor of ∞-categories in both variables, so it acts on invertible cells in either.

**The pasting condition is essential.** Take two parallel `inv` cells α, β : f ⇒ f′ on one node. After collapsing, α ⇛ β would be accepted, and it is false in general: the two differ by a loop. A pasting context has no such pair.

**What it gives.**
- ⟪L, α, R⟫ for every L and R, with α `inv` at every level, as an instance. So the remaining `sc` clause becomes redundant.
- ⟪L, α ; β, R⟫ ≅ ⟪L, α, R⟫ ; ⟪L, β, R⟫, and units.
- Naturality of `nest`, `unit` and `swap` in invertible cells in every slot, and all higher compatibilities.

It combines with §2: collapse the `inv` nodes first, and let the spine nodes keep directed cells. **Limit:** the rule reads marks, so it covers derivably `inv` cells. It does not cover cells invertible only by an infinite tower, and the mapping spaces of 𝓕₀ contain those (the cells check, §3). **Status:** argument level, checked with the correction above, not in Agda.

## 4. Does it give the coherent biclosed structure?

**What the bare rule gives, on maps.**
- *Tensor and associator.* ⟪L, 1_⟪M⟫, R⟫ is a map from the flat list ⟪L, M, R⟫ to ⟪L, ⟪M⟫, R⟫. The first test of §1.4 factors ⟪L, m, R⟫ through it, for m : ⟪U, V⟫ → U ⊗ V. The pair row makes ⟪L, m, R⟫ an equivalence with flat source, and it makes m itself one, so its image with nested source is one too, once the slot action preserves equivalences (item 1 below, with §3). By two out of three the comparison is invertible. So the associator comes from the rows with (SLOT-coh), as the note claims.
- *Pentagon, triangle, `nest` against `swap`.* These are instances, stated between flat composites.
- *Residuals.* Naturality of (Φ ▸ A\C) ≃ (A, Φ ▸ C) in Φ along maps is a `nest` instance.

**What the response assumes and this does not give.**
1. **An `inv` mark on the heads.** The heads are invertible, but `pc` has no mark clause. Without it ⟪L, p, R⟫ with R nonempty cannot be formed for a slot law p (tested), and the consumer's marked inputs cannot use the laws. Clause to add: every (SLOT-coh) head is `inv`, sound by §1.
2. **The slot action on slot laws.** ⟪L, nest, R⟫ and the direct instance with the same ends are not related, because `sc` is not an allowed head (tested). The usual pentagon contains such a term. In §3's form this is an instance: put the law in for a cell variable. Allowing `sc` on allowed cells in A also works, and it is sound for the same reason.
3. **Naturality in invertible cells in every slot.** Known open. §3's form gives it for derivably `inv` cells only.
4. **Compatibility with free shapes.** The response also uses ⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧ as a *monoidal* functor from the shapes (its §0 and §3). The probe corollas p_{Δ,Θ} are not nodes of any Π with a law between them, so p ∘ (p, 1) ≅ p ∘ (1, p) and its higher coherences are not (SLOT-coh) instances. They should follow from the universal property of the free shapes, since both sides classify the same Δ ⊗ Θ ⊗ Λ diagram, but nobody has written this down. **Not listed as open in the note.**

With 1–4, item 3 for all invertible cells, the claim "the syntax presents a representable biclosed planar ∞-multicategory" has the status of "CaTT's syntax presents a weak ω-category", as the note says.

## 5. Fit with published CaTT

- *Same shape.* A closed context, a decidable condition on (Π, A), arguments by substitution, laws as cells, no definitional equality. This is Finster–Mimram's `coh`, restricted to the coherence case.
- *Closest published relative: Benjamin's MCaTT* (arXiv 2111.14208). It has two formers, `mop` and `mcoh`, indexed by an ordinary CaTT pasting context and applied to a substitution into its desuspension. So the tensor of objects is itself an operation-case instance there, and there are no multi-input maps.
- *The real difference.* Here the slot action and the list objects are primitive, and the contexts have many-input nodes, so they are planar trees and not globular pasting contexts. The reason is chapter 8's multimap judgment with flat lists. Naming a flat source ⟪Φ⟫ by one variable gives a globular context, but then the lists are nested and the types differ from `nest`'s.
- *Side condition.* "Equal forests" is an image equality, as in L's 𝔉, and not a pure variable check as in CaTT. A variable check would not do: h ; k and k ; h use the same variables. In CaTT the pasting shape excludes that case. Restricting Π to linear planar trees and forests would bring the rule closer to CaTT and lose nothing up to substitution. This is a matter of taste for the bare rule and is needed for the cell form.

## 6. Open items

| Item | Owner |
|---|---|
| Repair §2.3 and spec §8.1: last tree of the forest, linear Π (§2) | "Settle chapter 8's multimap judgment" (S40(e1)) |
| `inv` clause for the heads; `sc` on slot laws (§4, items 1 and 2) | same |
| The form with `inv` cells in every slot (§3): adopt and encode | same |
| Coherence of the shape comparisons ⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧ (§4, item 4) | "Prove the whole kernel sound" (E11, C5⁺ input (i)) |
