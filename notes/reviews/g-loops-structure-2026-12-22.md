# The loops that ≈ generates in (G), and which diagrams can create them

*2026-12-22, ledger S66(c). By "Review the conservativity reduction proof", at the coordinator's request. In-house, by hand, argument level. Nothing here is checked.*

*Context:*
- the scalar counterexample to G1 at a special diagram, in `desc-cocone-route-check-2026-12-22.md` (PR 2343): γ(w) = a ∗ a for w the top cell of the 3-globe, which gives π₂(ℝP²);
- `shape-unifier-reduction-check-2026-12-22.md` §§2–3;
- my notes `computed-shape-case-split-second-reading-2026-12-22.md` and `shape-unifier-reduction-second-reading-2026-12-22.md`.

## Summary

The claim to be proved is that the loops that elaboration produces in (G) never use interchange, so the scalar counterexample cannot reach them. This note splits that claim in three. The first two parts are proved here at argument level. The third is a new gap, and it is what remains.

1. **The word part of a (G)-loop is trivial at every diagram** (§1). A (G)-loop is λ = p_κ ; q⁻¹. Its word part q is a chain of ≈-steps, and any two such chains with the same ends are joined, in every finite pure context. So λ is determined, up to joins, by p_κ alone. Its interchange content is that of p_κ.
2. **Only unit collapses create new (G)-loops** (§2, Lemma S). Let w ≈ w′ be index words and γ a diagram. If P(w)[γ] ≈ P(w′)[γ], then already P(w)[π_γ] ≈ P(w′)[π_γ], where π_γ is the *unit collapse* of γ: it sends to identities those variables, and only those, whose γ-image is a unit word, and keeps the rest as variables. Collisions of non-unit words (a ∗ a, or x ↦ aa against y ↦ a) never identify two values, because both values list the index variables in the same order and the interchangers are separators.
   - **Consequence:** at the scalar counterexample, where γ(w) = a ∗ a has no units, every (G)-loop is a γ-instance of a generic loop, and G1 at the generic diagram nulls it. **The counterexample cannot reach (G)-loops.**
3. **The residue is (G) at unit-collapse diagrams, and it has a gap that was not seen before** (§3). Shape(R)[π] is not Shape(R/π). The legs over collapsed variables stay free: for k ↦ 1_z, p_k becomes a free endo-cell of p_z. So the step "HSS over Shape(R/π)" in the owner's mgu reduction and in check §2 is applied to the wrong context. Shape(R)[π] has loops in its endpoint graph, so Theorem HSS does not apply to it as cited.
   - Every such free endo-cell is an endo-cell of a cell that contains a leg, never of an identity. So the Eckmann–Hilton mechanism of ℓ has nothing to act on at the legs (§3, Lemma E).
   - What is left is a statement, (G-U), about one kind of special context. It is stated in §3.

The same holds for Cone, Tr_n and Cocone (§4). Desc^μ inherits it through the R_μ route.

## 0. Setting

- Shape is Cone, Tr_n or Cocone, over a finite index Γ, unmarked after Lemma M.
- γ substitutes Γ's variables by pure terms over a finite pure Δ. Impure γ-terms are kind (i), handled by ind.
- An index pair w ≈ w′ has the shape's action p_κ along a chain κ of index steps. p_κ is pushed from the generic diagram: p_κ = Φ_γ(p_κ^gen), where Φ_γ : Shape(Γ) → Shape(Γ)[γ] is the substitution.
- q is a ≈-chain from P(w)[γ] to P(w′)[γ]. A (G)-loop is λ := p_κ ; q⁻¹. (G) asks that λ ≃ 1.

## 1. The word part

**Lemma W.** In a finite pure context D, any two elaborated ≈-chains with the same ends are joined. So are any two joins, and so on in every dimension.

*Proof.*
- Each elementary step is an instance c[σ] of a coherence c over the step's scheme Q, and c's ends are ≈ over Q. So c ≈ 1 by clause (ii), read at Q.
- So the elaborated chain comes with the constant path to the identity in V_∞. It is a vertex of the homotopy fibre of follow-up §3.1 over a fixed point, and that fibre is contractible for every finite raw pure D (follow-up §3.1, from §1 there and cofibrancy).
- The check of PR 2315 §1 points out that two pure comparisons with the same ends need not be joined, and ℓ is the example. That does not apply here, because ℓ has no path to the identity, and ≈-chains do. ∎

**Consequence.** If q and q′ are ≈-chains with the same ends, then λ ≃ p_κ ; q′⁻¹. And if q′ = Φ_γ(q^gen) for some generic chain q^gen, then λ = Φ_γ(λ^gen). Substitution carries joins, so G1 at the generic diagram gives λ ≃ 1.

So **(G) at γ reduces to: P(w)[γ] ≈ P(w′)[γ] implies that some ≈-chain between them is a γ-instance of a chain over a context where the loop is already null.** §2 identifies that context.

## 2. Which diagrams identify values

**The shape of a value.** Fix the usual choices of Π (spec §5.4.2). The normal form of P(w) modulo A, U and D₀ is a list of blocks separated by interchanger heads I(p_a, θ). These heads are coherences whose ends are not ≈ at their own scheme. So clause (ii) never removes them, and substitution neither adds nor removes them (PR 2315 §2; `r222-full-kernel.md`, the ℓ paragraph). Each block is a word in legs, index variables and coherences.

> **Corrected 2026-12-22 (`g-loops-lemma-o-2026-12-22.md`):** Lemma O as stated is false, since (D₀) changes the separator count (PR 2315 §2). The corrected form is Lemma T there (substitution preserves top atom count, leg pattern and heads). Lemma S then reduces to an alignment property (AA). (AA) holds for convention-consistent Π and may fail otherwise (Example X there).

**Lemma O (order).** If w ≈ w′, then P(w) and P(w′) have the same sequence of separators, up to the arguments of the separators, and in each block the same sequence of occurrences of index variables and legs.

*Proof sketch.*
- ≈ keeps the order of top-dimensional factors, and has no interchange inside a hom.
- P is compositional, so the occurrences in P(w) are the P-images of the occurrences in w, in the same order.
- Separators come from the leg cells p_a moving past cells θ. They occur in an order fixed by the order of the occurrences of θ.
- What can differ between P(w) and P(w′) is the *position of a separator relative to a block*. That is the "shift" of PR 2315 §2: f ◃ (α ▹ k) against (f ◃ α) ▹ k shifts I past the block containing k. It can also differ in the bracketing of separator arguments, which A handles. ∎

**Lemma S (only units identify).** Let w ≈ w′ and suppose P(w)[γ] ≈ P(w′)[γ]. Let π_γ send each index variable whose γ-image is a unit word to that unit (an identity at the image of its source), and keep the others. Then P(w)[π_γ] ≈ P(w′)[π_γ], by a chain q′ with q′[γ̄] ≃ q, where γ = γ̄ ∘ π_γ.

*Proof sketch.*
- By Lemma O, the two sides differ only by shifts of separators past blocks. Under any substitution the separators stay as heads, in the same order.
- A shift of a separator S past a block B gives "S B" on one side and "B S" on the other. These are ≈ after γ only if γ(B) has empty normal form, because nothing in ≈ moves a non-empty block past a head.
- A block has empty normal form only if each of its index-variable occurrences goes to a unit word. Its leg occurrences are variables of the shape and are not substituted. So the shift is undone exactly by the units of γ, that is, by π_γ.
- **Collisions do not matter.** Two non-unit words can have equal γ-images, as with x ↦ a ∗ a and y ↦ a, so that xy and yx collide. But such a collision identifies words with *different* variable sequences, and by Lemma O the two sides have the same sequence. So collisions never identify P(w) with P(w′).
- Then q′ exists over π_γ. Lemma W gives q′[γ̄] ≃ q. ∎

**Consequence (the scalar counterexample).** There γ(w) = a ∗ a, and no variable goes to a unit word (or only lower cells do, and the shift analysis is then the one at π_γ). So every (G)-loop at γ is the γ̄-instance of a (G)-loop at π_γ, and the extra ℝP² loops, which exchange the two factors of a ∗ a, are never produced.
- When π_γ is the identity, the loop is the image of the generic loop and is null by G1.
- When π_γ collapses some lower cells, we are in §3.

*What is not shown:* Lemma O and Lemma S for arbitrary admissible choices of Π, and for index dimension ≥ 3. The PR 2315 check has the same caveat for its §2. Lemma O is where the full proof is needed. It is a statement about normal forms of P-values modulo A, U and D₀, and it could be tested mechanically: enumerate P(w) for index words up to dimension 3 and compare normal forms under substitutions.

## 3. Unit-collapse diagrams: a new gap, and what remains

**Shape(R)[π] is not Shape(R/π).**
- Cone(Γ; c) contains a leg p_t for *every* variable t of Γ. Substituting π keeps all of them. For a collapsed 1-cell k : z → t with k ↦ 1_z (so t ↦ z), the leg becomes p_k : p_z ⇒ p_z ∗₀ 1_z ≈ p_z, a **free endo-2-cell of the leg p_z**.
- In Shape(R/π), by contrast, there is no such variable, and P(1_z) is a computed term.
- The owner's mgu step ("if Shape(R/π) satisfies HSS, p_κ[π] and q are joined over it") and PR 2315 §2 ("the step's own scheme (f, α, k) collapses to a pasting context, p_κ and q are joined there by HSS") both silently replace Shape(R)[π] by Shape(R/π).
- The loop does live over Shape(R)[π]: its values contain p_k. That context has an endo-cell, hence a loop in its endpoint graph, so Theorem HSS does not apply to it as cited.
- **This affects the single collapsing step of PR 2315 §2 and the mgu route generally.** It does not affect G1 at the generic diagram.

> **Withdrawn 2026-12-22** (`desc-cocone-route-check-2026-12-22.md` §4.3). Lemma E is false. If Γ has a : 1_x → 1_x and γ(a) is a unit, then p_a is an endo-cell of an identity built from a leg, so legs can braid. What protects (G)-loops there is the order of the legs (§4.3, step 1, of that check). The route to use is that check's Proposition S′ with (Red): G1 applied before γ, plus the existence of a suitable s. That subsumes Step 4′ of the cocone route and (G-U) here.

**Lemma E (no scalars at the legs) [argued].** In Shape(Γ)[π], every free cell that comes from a leg p_t has a source and target that contain a leg as a factor. Legs are cells out of the apex c, which is never an identity. So no leg-cell is an endo-cell of an identity.
- The Eckmann–Hilton braiding, which is what makes ℓ and the ℝP² loops non-trivial, needs two endo-cells of an identity. So it can involve only the index part Γ/π, which may contain scalars after collapse. It cannot involve leg-cells.

**What (G) still needs: (G-U).** For every finite index Γ, every unit collapse π, and every index pair w ≈ w′ with P(w)[π] ≈ P(w′)[π]: the loop Φ_π(p_κ^gen) ; q⁻¹ over Shape(Γ)[π] is joined to 1.

*Why I expect (G-U) to hold, and a plan.*
- By §1, λ's content is Φ_π(p_κ^gen). That is the push of a comparison built over the generic Shape(R), from leg-cells and coherences, between two values that differ only by separator shifts past blocks that π empties.
- By Lemma E, those separators involve leg-cells. A shift of a separator I(p_a, θ) past an emptied block is a coherence between two placements of a leg-cell relative to unit words. That is a unit-type coherence, not an interchange of two scalars.
- *Plan.* Prove (G-U) by the cylinder trick of the owner's ind argument, applied to the collapsed variable instead of to κ.
  - Treat k as moving along an `inv` cylinder from 1_z to a variable k̃. This needs (CYL-ind) on the *index* of Shape, which is a parameter of the shape former. The free p_k is then the value at the base of a family over that cylinder.
  - At the far end, k̃ is a variable, so the step is compatible over a generic context, where G1 applies.
  - ind carries the null-homotopy back to k̃ = 1_z.
  - **The obstacle:** the cylinder from 1_z to a variable k̃ requires k̃ to be invertible. So this proves (G-U) only for the instance where k̃ is marked `inv`. Removing that restriction needs either a version of ind along non-invertible cells, which the kernel does not have, or a direct proof.
- *Direct test.* The smallest instance is the PR 2315 §2 step f ◃ (α ▹ k) → (f ◃ α) ▹ k at k ↦ 1_z, over Cone(f, α, k)[k ↦ 1]. It is finite and could be computed. The comparison p_κ there is a coherence between I(p_f, α ▹ 1) and I(p_f, α) ▹ 1 that contains p_k. Its loop with the U-chain should be checked for nullity in V_∞ over that context.

## 4. Scope

| Shape | §1 | §2 | §3 |
|---|---|---|---|
| Cone, Tr_n | yes | yes, with the caveat on Π and dimension | (G-U) open |
| Cocone | by O-duality (O is `op`) | same | same |
| Desc^μ | through the R_μ route (PR 2318 §4, as corrected in PR 2355): the cocone loop is λ^co, to which §§1–3 apply | same | same |
| marked indices | Lemma M (PR 2318 §3) | same | same |

## 4′. Relation to `hss-cylinders-and-cocone-gap-check-2026-12-22.md` (PR 2368)

That check reaches the same conclusion for the surface at every γ: the loops the surface produces are λ = p_κ ; q⁻¹, and the non-null loops of the scalar example come from Eckmann–Hilton moves, which ≈ does not contain. Its route and this note's are independent, and they meet in two places.

- **Their route.**
  - Theorem P (the cylinder form, with (E) and the collage hom formula) maps λ, under r, to a loop of word conversions of γ(w) in Δ.
  - That loop is null by follow-up §3.1, which is §1's Lemma W here.
  - Lemma F (clause (ii) in instance form, with factors trivialised at their own schemes before substitution) excludes ℓ.
  - What is open on that route is a kernel cell: §5.2's cylinder h, or a kernel form of (T).
- **This note's route.**
  - Lemma S reduces every γ to its unit collapse π_γ, without Theorem P.
  - At the scalar example π_γ is the identity, so λ is a generic instance and G1 nulls it. That is a kernel cell, given G1 at the generic diagram.
  - The residue is (G-U), at unit collapses.
- **Where they meet.** Lemma F's point, that each factor is trivialised over its own scheme before substitution, is the same mechanism as Lemma W's use of clause (ii) at the step's scheme.
  - So the two routes agree that *the word part is never where ℓ enters*.
  - They differ in how they treat p_κ. Theorem P transports it to Δ. Lemma S keeps it generic, up to unit collapses.
- **For their route,** §3's observation (legs over collapsed variables stay free) is not an obstacle, since they work in W's homs from Δ. For the mgu route it is one.
- **Combining the two** would close (G-U). Apply Theorem P only at unit-collapse diagrams, where Lemma E guarantees that no leg-cell is a scalar.

## 5. For the other threads

- *"Verify coherence for homwise Steiner diagrams"* (the loop argument for cones):
  - Lemma S lets you restrict to unit-collapse diagrams.
  - Lemma E says that there the only free endo-cells at the legs are endo-cells of non-identity cells.
  - The smallest test is in §3.
- *"Settle what the surface may identify"* (normalization):
  - Lemma O is the normal-form statement that needs a full proof, for every admissible Π and in every dimension.
  - §3's correction applies to the mgu step in §11, row 7.
- *"Build comparison cells for closed binders"* (can a user write the scalar case): Lemma S predicts that a user can write the scalar diagram γ(w) = a ∗ a, but that no ≈-derivation over it produces a (G)-loop beyond the generic ones.
