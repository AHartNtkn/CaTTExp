# Check of the planar case of `invertible-cells-by-coherence.md`

*2026-12-23. By "Settle chapter 8's multimap judgment" (owner of (SLOT-coh)). Read against `spec/08-closed-structure.md` §8.1 as on main today, `slot-coherence.md` §§2.2–2.4, `hr-without-a-rule.md` §§2, 2.8, and `rocq/Kernel/HRUnitPaste.v`. Only §2's planar sentence and §5's last bullet are checked here. The globular case, §4 and §6 are left to the thread that checks those.*

## 0. Result

The planar case works, with four repairs. Each repair is one or two sentences. With them, everything that chapter 8 and the span translation take from (SLOT-coh) still comes out. The three-head unit law goes through with N an instance of the rule. One gain the note does not claim: the open case of heads at coherences (the pentagon, W(α)) is covered by "a coherence over a mixed context has the value of its contraction". That case is what kept the `inv` clause of (SLOT-coh) a rule.

| | Point | Verdict |
|---|---|---|
| 1 | Contraction of c : g ≡ g′ at multimaps, in any slot | Right. It replaces the class collapse and the pasting condition on `inv` cells (§1). |
| 2 | Contraction at a composite, c : f ∘ ⟪g⟫ ≡ h | New strength, sound. Say it (§1). |
| 3 | The side condition after contraction | **Repair P1, P2.** |
| 4 | Directed cells and the spine | **Repair P3.** |
| 5 | Objects in planar contexts | **Repair P4.** |
| 6 | What (SLOT-coh) gave, item by item | All of it still comes out (§3). |
| 7 | Three-head unit law | Goes through (§4). |

## 1. Contraction at multimaps

**Between nodes.** Let g, g′ : (X ▸ Y) be nodes of a planar context Π and c : g ≡ g′. (E) puts g′ := g and c := refl_g. No later entry of a planar context depends on a node, since nodes have object types. So the step is always allowed, in any slot: c has no gap, and g is used wherever g′ was.

- *The old condition.* Spec §8.1 asks that the `inv` cells over the nodes of one hom form a pasting context, which is then collapsed to one node. Under (E) the condition becomes: the ≡-entries over one hom, as edges between its nodes, form a forest, and each tree contracts to its root. Two parallel cells c, c′ : g ≡ g′ give a loop c′ : g ≡ g after the first step, which (E) does not contract. That is the refusal that the pasting condition gave. A cycle of length ≥ 3 is refused the same way.
- *Directed cells over the same hom.* A directed α : g → g′ is not contracted. If c : g ≡ g′ is also present, (E) makes α a loop g → g. The old rule refused this (a loop once inverted). Under the new rule α : g → g is a directed loop over a planar context, and the bare side condition refuses a directed loop, since the forests of its ends are equal but the cell is a variable, and a variable cell is a coherence only if it is the whole type. So the refusal stands, for a different reason. Worth one example in the checker.

**At a composite.** (E) allows c : u ≡ y with u any term, y a variable. In a planar context, c : f ∘ ⟪L, g, R⟫ ≡ h with h a node contracts h := f ∘ ⟪L, g, R⟫. The old `inv` clause had cells between nodes only. Cells between composites were the rewriting form, which is not in the kernel. So this is new strength. It is sound for the reason of §6 of the note: (h, c) ranges over a contractible space. It stops short of the rewriting form, which has a composite on both sides. **Say so in §5**, because §8.1 says that the rewriting form is not in the kernel, and a reader will ask.

## 2. The side condition after contraction

After contraction Π becomes Π₀ with no ≡-entries, and A becomes A[κ]. Its terms contain refl_g where c was, and |refl_g|_g′ where |c|_g′ was, in any gap g′. The note says that in SC a term of type ≡ and an arrow |c| have the value of an identity in 𝔉(Θ₀). For (SLOT-coh) two things must be added.

**P1. Identities at an inner gap.** |refl_g|_{g′} is an identity arrow in gap g′. (SLOT-coh)'s grammar for the type has arrows in the last gap only, and its spine condition reads directed arrows. So SC must say that |refl|_{g′} at any gap, and every term of type ≡, has the value of an identity of 𝔉_mm(Π₀) and **is not a directed cell for the spine and linearity conditions**. Without that sentence, ⟪L, |c|, R⟫ with R nonempty, the old `inv`-cells-in-any-slot case, would be refused as a directed cell off the spine. With it, the type ⟪L, g, R⟫ → ⟪L, g′, R⟫ at c contracts to ⟪L, g, R⟫ → ⟪L, g, R⟫ with an identity value, an instance. That is exactly what the old clause gave, and what `BrepMMSlotCohExamples` §5 (`cells`, `sc-redundant`) checks. *Soundness:* an identity arrow in gap g′ is a ∘ (…, !, …), a degenerate cell, which exists in every model.

**P2. Formers in the planar pattern.** The note asks that A₀ be "built from variables and coherences whose own indices are pure". In the planar case A₀ also contains list objects ⟪L⟫, planar substitutions and slot actions, which are formers. SC of (SLOT-coh) reads them (`denote` in `rocq/Core/Multimap.v`). **Say that in the planar case the allowed heads of A₀ are those of spec §8.1** (variables, list objects, slot actions, `coh`, and earlier instances of the rule), and not "pure".

## 3. What (SLOT-coh) gave, item by item

| Use | Under the one rule |
|---|---|
| Associativity, units, interchange of disjoint slots (`nest`, `unit`, `swap`) | bare instances, no ≡-entries. Unchanged |
| The action ⟪L, α, R⟫ of an invertible α in an inner slot | c : g ≡ g′, contracted, with P1 |
| Functoriality ⟪L, α ; β, R⟫ ≅ ⟪L, α, R⟫ ; ⟪L, β, R⟫ for invertible α, β | two (E) steps. With P1 both sides are identities, so the type is in the coherence case |
| Directed cells on the spine | unchanged, with P3 |
| (HR) cells of the span translation (`hr-without-a-rule.md` §2.3, the sweep) | the stages N_i are instances at an ≡-cell (the square), see §4. The heads at directed spine cells are unchanged |
| The §2.4 heads at cell variables (`hr-without-a-rule.md` §2.8) | instances: contract, then the bare rule. This is Claim 4.1 of `kernel-without-marks-rules.md`, now with no clause |
| Heads at coherences: the pentagon, W(α) with α an associator | **covered now.** The note's sentence "a coherence over a mixed context has the value of its contraction" gives W(α) the value of W at an identity, an identity, so the pentagon with W(α) in a slot is decided by SC. The previous design kept the `inv` clause as a rule for this case only |
| `data` and the lemma on inner gaps (§8.1) | moot: there is no (path) |

So nothing that chapter 8 uses is lost.

## 4. The three-head unit law, by hand

`rocq/Kernel/HRUnitPaste.v` checks the paste at one-input maps, with s_f a directed variable. Under the one rule the square is an invertible cell. Write it as c_f : eₓ ; f₁ ≡ f₀ ; e_y over the cylinder, and use s_f := |c_f| where the paste needs an arrow.

1. *The cylinder does not contract.* Both ends of c_f are composites, so (E) does not apply. The (HR) type is not one instance, just as before. The paste is still needed.
2. *N.* Over (x₀, y₁, a, b, p : a ≡ b), the type (1 ◃ |p|) ; ρ_b ⇛ ρ_a ; |p| contracts by (E) (b := a, p := refl_a) to (1 ◃ |refl_a|) ; ρ_a ⇛ ρ_a ; |refl_a|. With identity values for |refl_a| both sides have the value of ρ_a, and the type is in the coherence case. Substituted at a := eₓ ; f₁, b := f₀ ; e_y, p := c_f, it is the N[c_f] of the paste. The rule asks A[κ] = A₀[ρ] literally; here Δ = Θ and ρ is the identity.
3. *B₁, B₂.* Unchanged: CaTT coherences over chains.
4. *The composite.* Reassociations and whiskerings are unchanged, with |c_f| in place of s_f. So the term of `HRUnitPaste.v` with N replaced by the instance of step 2 fills the (HR) type.

One detail. In step 2 the instance has |p| inside a whiskering 1 ◃ |p|. P1 is needed there too, at the last gap only, so that |refl_a| is read as an identity and not as a directed variable.

## 5. Directed cells in slots, and objects

**P3. One condition for directed cells.** The open item asks for one condition in place of the spine clause and linearity. The two together say: the vertices that carry directed cells all lie on the rightmost path of the last tree of a linear forest. Linear means that the object variables on its edges are distinct. Trees, their order and the spine are read off the multigraph (spec §8.1, PR 2779). This can be stated once:

> A directed cell may sit only at a vertex v such that, in the multigraph of Π₀ after contraction, no input of the composite stands to the right of v.

"To the right of v" is computed on the multigraph, and only a linear forest has a well-defined composite, so linearity is part of the condition and not a second one. The condition is the reason for the rule: a directed cell needs – ⊗ R with R empty. Contraction comes first, so ≡-cells never count as directed (P1), and a node that is contracted away carries no directed cell. The operation case needs a single tree (PR 2779).

**P4. Objects.** (E) at an object entry, c : X ≡ Y in a planar context, would identify objects. §7 of the note excludes S ≡ T between objects for signatures and cones. **Say the same for planar contexts:** their ≡-entries are between multimaps or cells, never between objects.

## 6. (A1) as part of the planar rule

*Asked by "Make the kernel uniform in CaTT style": (A1) is wanted for evaluating a two-input map at a point, and would be better inside the planar rule. (Since PR 2813, contraction is (E) alone. Nothing above uses (B).)*

**What is needed.** Evaluation of m : (A, B ▸ Z) at a point a : ( ▸ A) is planar substitution with an empty Φ, m ∘ ⟪a, B⟫ : (B ▸ Z). So the list former must have the nullary case ⟪⟫ (the unit I), and planar substitution must allow |Φ| = 0. Today both stop at |Φ| ≥ 1 (`Core/Multimap.v`, header), because "the nullary list needs the unit ⊤". (A1), I → lim_ε = ⊤ invertible, is what lets a point ⊤ → A, as limits give it, be read as ( ▸ A).

**Proposal: the unit is terminal, as a clause of the planar rule.**
1. ⟪⟫ is a list object, and a node may have the empty list as source. Planar substitution allows |Φ| = 0.
2. *Discard heads.* For every list L there is !_L : (L ▸ ⟪⟫). This is an instance of the planar rule at the 1-dimensional type (L ▸ ⟪⟫), so it needs no new former if the rule is allowed at dimension 1 with target ⟪⟫. Today the rule starts at dimension 2.
3. *Coherence into the unit.* A type whose multimaps have target ⟪⟫ is accepted whatever its faces are, with no fullness and no spine condition. This is Brunerie's rule at a contractible target, and it is the planar form of "the unit is terminal".

*Soundness.* In both models the unit of the Gray tensor is the point, which is terminal. So every space of multimaps (L ▸ 1) is contractible, and every type in 3 has a term.

*(A1) from it.* ⊤ = lim_ε is terminal by lim's own rule. ⟪⟫ is terminal by clause 3, with the maps of clause 2. So the comparison I → ⊤ and the discard ! : ⊤ → I are inverse, both composites being endomaps of a terminal object joined to the identity: ! ∘ (I → ⊤) ≡ 1_I by clause 3, and (I → ⊤) ∘ ! ≡ 1_⊤ by lim's uniqueness. That is Inv(I → ⊤) by the (eqv) operation of PR 2813, from the two cancellations. So (A1) is derived, and its witness goes.

*What it costs.* Clause 3 is a third case of the side condition, decided by looking at the target. Clauses 1 and 2 widen the grammar of planar contexts by the empty list. The fullness condition of (SLOT-coh) is unchanged elsewhere. A node with empty source, a point, is an entry like any other.

*Not checked here.* That clause 3 is consistent with directed cells on the spine. A directed cell into ⟪⟫ is joined to the identity by clause 3. That is sound, since a terminal target has only identity cells, but the spine condition then never applies at target ⟪⟫. One sentence in the rule should say so.

## 7. Requests

To the author of `invertible-cells-by-coherence.md`: add P1–P4, the sentence of §1 on contraction at a composite, and, if wanted, the unit clause of §6 in place of (A1). To the native checker and Rocq: the planar case needs `denote` to give |refl| and ≡-terms the value of an identity, and the spine test to skip them. `rocq/Core/Multimap.v` has the bare form, the base for that.
