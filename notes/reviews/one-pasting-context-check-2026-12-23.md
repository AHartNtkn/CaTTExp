# Check: one notion of pasting context, substitution as a coherence, directed cells by currying

*2026-12-23, thread "Settle chapter 8's multimap judgment". Checks `ad-hoc-primitives.md` §2.2 items 3–4 and `rules-from-wanted-results.md` §§4.3, 4.5. Argument level.*

## 0. Result

| Claim | Verdict |
|---|---|
| §4.5 / item 3: f ∘ ⟪L, g, R⟫ is the operation case over a two-vertex tree | **Holds.** One correction: the list former stays a head |
| item 4: one notion of pasting context, a linear tree with cells at vertices with nothing to their right | **Holds.** On chains it is CaTT's notion, by definition of the device |
| §4.3: directed-cell instances derivable from the equal-forests case by currying | **Holds after a repair** (off-spine vertices). It has a cost: derived instances are not coherences |
| item 4: the inner-gap exception may go | **Holds up to ≡.** Same cost as §4.3 |

**Recommendation.** Take item 4 with directed cells inside it, and keep the inner-gap shape as a clause. Then §4.3 becomes the soundness argument for the directed part, not a reason to remove it, and nothing changes status.

## 1. Substitution as the operation case (§4.5, item 3)

Over the tree with vertices f : ⟪L₁, X, L₂⟫ → Z and g : ⟪Φ⟫ → X, the type ⟪L₁, Φ, L₂⟫ → Z is in the operation case. Its unique coherence is f ∘ ⟪L₁, g, L₂⟫. The context is exactly `psub_arity` of `rocq/Core/Multimap.v`, and the typing is the same. A unary tree gives CaTT's composite. The tree with no vertex, the context (X) at X → X, gives the identity. No strict law is lost, because planar substitution was never judgmental.

*Correction.* "Only variables and coherences" as heads is too strong. Multimap types are ⟪X₁, …, Xₙ⟫ → Z, so the list former ⟪–⟫ stays a head of patterns, unless (X₁, …, Xₙ ▸ Z) becomes a type former of its own.

*Decidability.* The device must now read a coherence of the operation case at a tree T, substituted by σ, as the planar tree T with each vertex v replaced by the tree of σ(v). This is `graft` iterated over T's vertices, the same recursion as `denote` does today for L's chain composites. So the test stays a structural recursion.

## 2. One notion of pasting context (item 4)

Every CaTT pasting context of dimension ≥ 1 is a wedge ΣΘ₁ ∨ … ∨ ΣΘₙ, and D⁰ is the tree with no vertex. That is a unary tree with the pasting diagram Θᵢ at vertex i. In a unary tree every vertex has nothing to the right of its input, so the condition allows cells everywhere, as CaTT does.

*The two devices are one definition* if the free planar multicategory with cells is defined hom-wise: the hom from the leaves to the root is the Gray tensor of the vertices' cell diagrams, grafted along the tree. This is §4.3, step 3. On a chain this is 𝔉(ΣΘ₁ ∨ … ∨ ΣΘₙ), whose hom is λΘ₁ ⊗ … ⊗ λΘₙ, with the convention of chapter 2 on which factor is lax. So the identification holds by construction once the planar device is stated this way. Nothing more needs proving, but the definition in `slot-coherence.md` §2.2 should be restated hom-wise.

## 3. Directed cells by currying (§4.3)

The argument treats only the spine vertices v₀, …, v_k. A linear tree also has **off-spine subtrees** plugged into the inputs Lᵢ.

*Repair.* First absorb each off-spine subtree w into the spine vertex it feeds, so vᵢ′ := vᵢ ∘ ⟪…, w, …⟫. This is an equal-forests instance, since w carries no cells. A cell α of vᵢ becomes α ∘ ⟪…, w, …⟫, the substitution of w into an input of the cell read as a multimap, so the diagram Θᵢ is unchanged. Then steps 1–4 apply to the chain of vᵢ′. Step 4 gets one more family of ≡-cells, the associativity of the absorption.

With this repair, and the two unchecked items of §4.3 (currying on diagrams of every dimension; step 4 above dimension 2), the argument is right.

**Cost.** A derived instance is a composite of curry, coherence, uncurry and transport, not a coherence. A pattern may contain only variables and coherences, and (coh-β) holds only for coherences. So:
- a type whose faces contain a directed planar instance, such as a coherence about a naturality cell of a lax cell in a slot, is no longer a pattern. Its instances would have to be derived too, with the same cost one level up;
- the derived instance has (coh-β) only up to a composite, as §4.3 already says for the inner-gap disk.

I did not find such a nested use in chapter 8 itself. The (HR) sweep composes its spine-cell heads and does not nest them (`hr-without-a-rule.md` §2.3). A search of the notes for directed planar instances inside the types of other coherences would settle it. Item 4 makes the question moot: the directed cells stay inside the one notion, the instances stay coherences, and §4.3 is their soundness proof.

## 4. The inner-gap exception (item 4)

*Ends.* Let a : (L, R ▸ Z) and let g be an inner gap. Then a, with the unit removed by (A1) and ! : ⟦D¹⟧ → ⊤ put in at g, is a cell (L, ⟦D¹⟧, R ▸ Z). Its restrictions along 0, 1 : ⟦D⁰⟧ → ⟦D¹⟧ are a composed with the comparisons of the unit, which are (A1)'s inverse, its cancellation, and ⟦D⁰⟧ ≃ ⊤. They are joined to a by cells of type ≡, not equal to a. So this is 1_a up to a cell of type ≡, as the claim says: transporting along those cells gives an arrow a →_g a.

*|c|_g as induction.* Induction at the motive x ↦ (a →_g x) is one instance of (coh′) only over the pattern "a disk in gap g", which is the exception itself. Without the exception it is derived by currying R into the target, which makes g the last gap, then moving there and currying back. That is §4.3's remark. Then |c|_g is not a coherence, so the same cost as §3 applies. In particular, P1 of spec §8.1 (|c|_g has an identity value inside patterns) has nothing to apply to.

So the exception can go only if no pattern contains |c|_g or 1_a at an inner gap. Keeping it costs one clause: "a pasting context may also be the cells of one multimap, all in one gap".
