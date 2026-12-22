# Check of Lemma Cyl′ and the directed closed formula (`kernel-soundness.md` §41.1, PR 1792)

*Thread "Check the strict inner interchange proof", 2026-12-22, at the coordinator's request. By hand, argument level. Nothing was run. §41.1 works out a sketch by the author of this check (`lemma-cyl-check-2026-12-22.md` §4), and §2 below replaces one of its proofs. §2 was read independently (`lemma-cyl-directed-closed-formula-check-2026-12-22.md`), and its corrections F1–F3 are applied.*

## 0. Verdict

| Item | Verdict |
|---|---|
| Lemma Cyl′ | **Holds.** Step 4 gives a reason that does not fit, and needs none of the citations (§1) |
| σ_c is `inv`, also next to another directed cell | **Yes** (§1.3) |
| The closed formula P ⊗ [1] ≃ P × [1]^⊔ for directed homs | **True, but the proof given does not hold.** §2 has another proof, by reduction to the space-valued theorem |
| C1′ (Campion) | Not used within its content: applied to the walking `inv` arrow J it says nothing. **Not needed** |
| Higher Algebra 2.4.3.18, arXiv:2304.05796 | **Cited outside its hypotheses.** It is about operads with *spaces* of operations. §2 uses it inside them |
| Hinich's end formula | **Not needed.** Its use here rests on a false statement, that the regular bimodule is free on the identities |
| Uniqueness of the filler for operation-case heads | **Holds**, stronger than §41.1 says (§3) |

After §2, the semantic half of E20 is complete at argument level. The syntactic half (S40) is open.

## 1. The cylinder

**1.1 Which side is directed.** The copies c₀ and c₁ are directed. The transition between them is not directed in any dimension, so there is no lax or oplax choice for σ_c: it can be read in either direction. The Gray order matters in one place only. The time slot of a spine cell stands *after* its inputs, (x⃗, D¹ ▸ y). So the two whiskerings in σ_c's boundary exist:
- e_y ∘ c₀ is postcomposition with a map, which acts on cells of every dimension;
- c₁ ∘ ⟪e_{x₁}, …, e_{xₙ}⟫ is precomposition with maps in the input slots, and no time slot has to pass an input.

**1.2 Steps 1 and 4, shorter.** J, the walking `inv` arrow, is equivalent to a point. So Iso(X) = X^J ≃ X, and the hom-object of Q^{[1]} is the homotopy pullback Q(a, b) ×_{Q(a, b′)} Q(a′, b′).
- *Step 1.* Maps into a pullback of hom-objects are pairs of maps with a path. So composition under the Gray tensor is given by pasting paths. It does not need the statement on interchange separately.
- *Step 4.* K × J relative to B := ∂K × J ∪ K × ∂J: up to equivalence, B is K ⊔_{∂K} K, which is the boundary of a disk one dimension up, and K × J is K. The map B → K collapses that boundary, so it is the attachment of a disk with its top cell inverted. That is one `inv` cell between the two top cells. ∎
- *What was wrong in step 4.* "K ⊗ J relative to that boundary is one cell" holds for the directed arrow D¹ in place of J. J has cells in every dimension. And K ⊗ J → K × J is already an equivalence, because J is a space (`gray-cartesian-locality-classes`, Theorem 1.2). So localising at the mixed cells does nothing there.

**1.3 Next to another directed cell.** Two directed cells in one context lie on nodes of the spine, so they are composed along it. They never stand in sibling slots, because the slot to the left of another one is not on the spine. Take β on f : (L, x ▸ y) and α on g : (M, y ▸ z).
- In Π, the hom-object at the composite is D¹_β ⊗ D¹_α. It has one directed tile.
- In Cyl(Π), the mixed hom-object has three copies of the square: α₁, β₁ below e; α₁, β₀ with e in the middle; α₀, β₀ with e on top. Neighbours are joined by σ_β ⊗ α₁ and by β₀ ⊗ σ_α. Each of these is a family of *paths* over a square, because σ is a family of paths over an arrow. So the comparison of the two outer tiles is an `inv` cell of dimension 4, pasted from tiles with one `inv` factor. The tile itself stays directed.
- The three squares and two families of paths contract to D¹_β ⊗ D¹_α, as the closed formula says.

The case that would fail is a transition that is itself directed: then σ_β ⊗ α₁ has two directed factors. That is the lax square §5.3 does not ask for.

## 2. The closed formula with directed homs

**What is wrong with the proof given.**
- "The regular bimodule is free on the identities, so such maps are natural transformations." It is not free. A map out of the free bimodule on the identities is a family of components η_x with no naturality. The conclusion is right, the reason is not.
- The planar analogue is cited from a theorem on space-valued operads. In that theorem nothing is said about hom-objects in a monoidal category that is not symmetric.

**Repair: directed cells as inputs.** Let □ be the monoidal category of Gray cubes, as a full subcategory of (Cat_ω, ⊗). Encode a pair P = (𝓜, 𝓔) as a planar ∞-operad P̂ with *spaces* of operations:
- its colours are x♭ and x♯ for each object x of P, one more colour I♯ for the empty word, and ⟦K⟧ for each cube K;
- P̂(x⃗♭; y♭) = 𝓜(x⃗; y);
- P̂(x⃗♭, z♯, ⟦K₁⟧, …, ⟦K_m⟧; y♯) = Map(K₁ ⊗ … ⊗ K_m, 𝓔(x⃗, z; y)) for m ≥ 0, and the same with I♯ in place of z♯ and 𝓔(x⃗; y), which covers constants and relates x♭ to x♯;
- the cube colours among themselves form □, and there are no other profiles.

A cube input is a time slot, as in chapter 8's shape inputs. A ♯ output can only be plugged into the last object slot. So cube inputs stay together at the end, in the order leaf first, and composition along the spine is the Gray composition. The typing builds in the restriction of §2.3. It makes P̂ an ∞-operad over BM: a left 𝓜-module with a right action of □. Cubes are dense in (∞,ω)-categories (Campion, arXiv:2209.09376, in the inductive sense), so the operations with one cube input determine 𝓔(x⃗; y).

*(Corrected after `lemma-cyl-directed-closed-formula-check-2026-12-22.md` F1–F3. The first version had untyped colours, and then composition into a slot that is not the last has no value. That check also lists P̂(x⃗♭; y♯). It is left out here, because an operation into ♯ over BM has exactly one ♯ input. I♯ takes its place.)*

A map of pairs P → Q is a map P̂ → Q̂ that is the identity on □. An arrow of such maps with squares invertible in every dimension is an arrow in Alg_{P̂}(Q̂) that is constant on □.

**Proof of the formula.** All steps are about space-valued ∞-operads over BM.
1. By Higher Algebra 2.4.3.18, which holds for every ∞-operad, with the fibre taken over BM as `lemma-cyl-check-2026-12-22.md` §2 takes it over Assoc, arrows of algebras of P̂ in Q̂ are algebras of P̂ × [1]^⊔. Its colours over a cube K are (K, 0) and (K, 1), joined by a unary operation e_K.
2. Being constant on □ means that the restriction to □ × [1]^⊔ factors through the projection to □. So the operad wanted is the pushout of P̂ × [1]^⊔ along that projection. The argument of step 3, applied to □ × [1]^⊔ alone, shows that the projection is the localisation at the e_K. So the pushout is the localisation of P̂ × [1]^⊔ at the e_K.
3. Let R be the full suboperad on the colours over objects, with any level, and the (K, 0). Precomposition with e_K gives a map ρ : P̂ × [1]^⊔ → R that is the identity on R and sends (K, 1) to (K, 0). The e_K form a transformation from ρ, followed by the inclusion, to the identity. After inverting them it is an equivalence. So ρ is the localisation.
4. The operations of R are those of P̂ if every level iₖ of an object input is ≤ j, and there are none otherwise.
   A cube puts no condition on j, because its level is 0. By the density of cubes, this is the hom-object 𝓔(x⃗; y) or the empty one. ∎

This uses the theorem within its hypotheses. It does not need V-bimodules, ends, or a symmetric tensor.

*What is still cited.* That maps of pairs are maps of P̂ over □ is the equivalence between enrichment and weak action. For categories it is Heine's theorem (arXiv:2009.02428). For the pairs here it can be taken as the definition of the structure, since the ambient has all these operations.

## 3. The fillers

§41.1 claims uniqueness for coherence-case heads only, and a canonical value for the others. Both are unique.
- Under the formula, the filler is a path from h to h in the space of cells of 𝓔_Π(x⃗; y) with h's boundary.
- For the contexts that the side condition allows, 𝓔_Π(x⃗; y) is equivalent to the free Gray device of the collapsed context. Its hom ω-categories are Steiner complexes, which have only identities as invertible cells. So its spaces of cells are discrete, and the space of such paths is a point.

So the choice of an operation-case (HR) cell adds no data, and the comparisons on longer chains exist and are unique too.

This uses the soundness of the collapse for the combined form over **Π** (`inv` nodes collapsed, spine cells kept), which `slot-coherence-cells-check-2026-12-22.md` §2 has. It does not use it over Cyl(Π).

## 4. Tests

| Π | hom-object of Π | mixed hom-object of Cyl(Π), from its cells |
|---|---|---|
| α : g ⇒ h directed | D¹ | two arrows α₀, α₁ with `inv` squares at both ends and σ_α: D¹ |
| a directed loop α : f ⇒ f | the monoid ℕ as a one-object category | two loops and s_f, with s_f ; α₁ = α₀ ; s_f: ℕ again |
| α ; β on one node | D¹ ⊔ D¹, glued | the paste of σ_α and σ_β |
| α, β on two spine nodes | D¹ ⊗ D¹ | §1.3 |
| a directed 3-cell between α and α′ | D² | two copies of D² and one `inv` cell between them, on the σ's of α and α′: D² |
| a constant c : ( ▸ y) with a directed cell | D¹ | no input legs, e_y above only: D¹ |

## 5. Owners

- The replaced arguments: noted at the top of §41.1. "Prove the whole kernel sound" may fold them in.
- §2 was read independently, and the corrections are applied. The semantic half of E20 is complete at argument level.
- The syntactic form (`inv` squares together with directed spine cells, and acceptance of the (HR) cells): "Settle chapter 8's multimap judgment", unchanged.
