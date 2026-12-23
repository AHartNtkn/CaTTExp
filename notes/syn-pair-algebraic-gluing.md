# (Syn-Pair) clause 1 by algebraic gluing: a route with no Pair target for Gl

*2026-12-23. Owner: "Build comparison cells for closed binders" (CCB), second attack on `kernel-soundness.md` §57.1's clause 1, on the route agreed with "Prove the whole kernel sound" (which keeps the rectification route of the outbox prompt `conjectures/outbox/contractible-planar-pair-operads.md`; this note does not edit that prompt). Argument level, sketch, unchecked.*

## 0. Summary

**What §57.1 uses clause 1 for.** Clause 1 is used for two things only, both in Gl:
- (U1) to state and solve the package's lifting problem. This is the map d : E_A → M^{Gl}_J and its extension along E_A → Ê_A (W2 of the check);
- (U2) to make Gl's tensor a map of pairs (W3 item 3).

**The route.** Replace "Gl is an object of Pair" by "Gl is a model of the slot theory T_slot over E_D".
- T_slot is the theory presented by the multimap judgment's own term formers, and it is **cellular** (§1).
- In a model of a cellular theory, a generator's value is *assigned*, not solved for. So (U1) disappears: no extension along E_A → Ê_A is needed. Clause 2 becomes trivial, because E_D's head values are the heads themselves, so ω = 1.
- What is left is one statement, **Lemma L**: G = E_D(⊤, –) carries the structure of a morphism of T_slot-models up to coherent cells (a *lax T_slot-morphism*), on the objects that interpret types.

**Lemma L, reduced.** Lemma L reduces to four inputs (§4):
- (L1) and (L3) are facts about 𝒱 = C. They are cited, and the citations still have to be pinned.
- (L2) is the existence of the comparison cells over Π ⊗ J for J in □_Λ, with directed cells only at the spine. That is what `hr-without-a-rule.md` §§2.3–2.6 builds, as checked in `reviews/hr-without-a-rule-check-2026-12-23.md` §§5–7.
- (L4) is the restriction to definable objects.

**Where it can fail** (§5). G acts on directed cells only in the spine slot. So Gl's displayed multimaps are *pair-multimaps* (directed in the last slot, invertible in the others). The rows for ⊗, I and the residuals in Gl (BREP and INIT read in the multimap judgment) must then use only pair-multimaps. I have not checked this. It is the same point that W3 item 3 settles, for the other route, by the right reflection.

## 1. The kind of object (point (a) of the cold read)

Heads have dependent boundaries. The boundary of coh^mm_{Π,A} is the type A, whose terms contain heads of lower dimension. So "the operad free on the heads" has to be read in a setting where generators can be attached along boundaries that contain earlier generators.

**Setting.** T_slot is the *contextual category* (equivalently, the generalized algebraic theory) presented by the multimap fragment of the kernel:
- contexts are planar pasting contexts Π, with their `inv` and directed cells (spec §8.1, `slot-coherence.md` §2.1);
- terms are built from variables, list objects, the slot action ⟪L, t, R⟫, L's `coh` and (SLOT-coh).

This is CaTT's own setting. Benjamin–Finster–Mimram (arXiv:2106.04475) show that CaTT's models are the models of the contextual category it presents, and that this category is built from the globular base by attaching one generator per coh rule. Each generator is a pushout along the inclusion of its boundary. The same description applies to T_slot.

**Cellular, precisely.** T_slot is a transfinite composite of pushouts of boundary inclusions ∂(Π, A) → (Π, A) in the category of contextual categories under the base B, where:
- B is L's coherence fragment together with list objects and the slot action;
- a generator is (Π, A) with SC_mm(Π, A);
- generators are attached in order of the dimension of A, which is well founded because A's terms use only lower heads.

This is the sense of "cellular" in Garner's *Homomorphisms of higher categories* (arXiv:1008.1291) and in Bourke's *Iterated algebraic injectivity and the faithfulness conjecture* (arXiv:1811.09532). There, a cellular globular theory is a coherator, and models are algebraically injective objects.

**What follows from cellularity.**
- A model of T_slot in a structure M consists of the base's interpretation, together with, for each generator and each Π-shaped datum in M, a cell with the interpreted boundary. There are no equations beyond substitution.
- A lax morphism of T_slot-models F : M → N consists of F on the base, together with, for each generator k, a cell Σ_k between N's k at F-data and F of M's k. Σ_k is relative to the Σ's already assigned on the boundary of k.

**Marks.** The heads are `inv`. A model of the *kernel* also has to interpret them as equivalences, naturally on cores (§44.3). For the glued values this is §3 below.

## 2. The generators (point (b) of the cold read)

The cold read asks whether the list-object operations with universal multimaps must be among the generators, if G uses Gl's units and tensors.

**Answer: G does not use Gl's tensors, and the universal multimaps are BREP's.** In chapter 8, ⊗ and I are initial models (U ⊗ V := μ(X, m : (U, V ▸ X)), spec §8.0), and the residuals are BREP instances. Their universality cells are BREP's and INIT's own rules. Read in Gl, these are the existing rows (§52, and §47.1 item 1 for homs and residuals). So the route works at the level of the **multimap judgment**, not of tensors:
- A glued multimap ((S_i, X_i, x_i))_i ▸ (R, Y, y) is a triple:
  - a syntactic multimap f;
  - a displayed 𝒱-multimap φ : X₁ … X_n ▸ Y;
  - a cell y ∘ φ ≅ G(f) ∘ (x₁, …, x_n).
- G acts on multimaps by substitution at closed points. On generators this is (c₁, …, c_n) ↦ f ∘ ⟪c₁, …, c_n⟫, with the slot action on cells from §2.4 (invertible cells in every slot) and §2.3 (directed cells at the spine).
- Then Gl's ⊗, I and residuals come from BREP and INIT in Gl, applied to the glued multimap judgment. No laxator μ : GS ⊗ GT → G(S ⊗ T) is a datum. It is *derived*, as the map out of 𝒱's initial model induced by G(m).

So the generators of T_slot are:
- the slot-action nodes;
- the list-object entries of the multimap judgment;
- `coh`;
- the (SLOT-coh) heads, bare and combined.

The structure cells of G are Σ_node at the slot-action nodes and Σ_k at the heads. "Finitely many operations per shape" counts only these. Universality is not omitted, because it lives in BREP's rows.

## 3. The glued model

**Gl.** Objects are triples (S, X, x : X → GS) with x right (§47.1), restricted to the triples that interpret types (L4). Multimaps are as in §2.

**Glued head.** Take k = coh^mm_{Π,A} and glued data over Π. Write τ for its syntactic part and ξ for its displayed part. The glued value of k is the triple:
- the syntactic part k[τ];
- the displayed part k_𝒱[ξ], 𝒱's own value of the head, which is the package's solution in 𝒱 (𝒱 is presentable, so §2 of the second reading applies there);
- the comma cell Σ_k[ξ] : y ∘ k_𝒱[ξ] ≅ G(k[τ]) ∘ x̄, pasted with the comma cells of the boundary.

**What this needs.** Exactly Lemma L's Σ_k, at the displayed data composed with x. Since x factors every displayed datum through G-images, Σ_k at G-images suffices.

**Theorem R's clauses.**
- *(S) is strict.* The glued value is a function of the data.
- *(E) is strict.* Σ_k is assigned relative to its boundary.
- *(I)* holds up to κ_t, as in §47.1 item 4.
- *Marks.* The glued value is an equivalence when both parts are and Σ_k is invertible:
  - k[τ] is `inv` by the coherence case;
  - k_𝒱 is an equivalence by soundness in 𝒱;
  - Σ_k is a coherence-case head (§4).
- *Naturality on cores ((Core_J), §44.3).* It holds by criterion (b), unique up to contractible choice. Each of the three parts lies in a contractible space: the syntactic part is fixed, the displayed part by 𝒱's package, and Σ_k by §4's uniqueness.

**No Pair target, no rectification.** Nothing is solved in Gl, so (U1) does not arise, and Gl's multimaps are defined directly, so (U2) does not arise. E_D's T_slot-structure is tautological.

## 4. Lemma L

**Lemma L** [sketch]. *On definable objects, G : E_D → 𝒱 carries a lax T_slot-morphism structure (Σ_node, Σ_k), with every Σ invertible and each unique up to contractible choice.*

**Construction.**
1. *Cofibrant replacement.* Replace each G-image G S by the free model on its cells, Q(G S), which is a computad. A 𝒱-multimap out of Q(G S₁), …, Q(G S_n) is assigned on tuples of generators (c₁, …, c_n). These are globes, invertible in the non-spine slots. The assignment is relative to the boundary. This needs **(L1)**: in 𝒱, the multimaps out of computads are presented by their values on tuples of generators, through Steiner's Gray tensor of the generators' shapes.
2. *G on multimaps.* At a tuple (c₁, …, c_n), G(f) is the closed term f ∘ ⟪c₁, …, c_n⟫. Its shape is D^{k₁} ⊗ … ⊗ D^{k_n}, with the first n − 1 factors invertible. It is a term over the context Π_f ⊗ J, where J collects the non-spine globes and the spine globe sits in Π_f as directed spine cells.
3. *Σ_k on generators.* At a tuple of generators, the two sides of Σ_k are:
   - y ∘ k_𝒱 at the tuple. By **(L3)**, k_𝒱 on Steiner shapes is joined to the identity, contractibly;
   - G(k[τ]) composed with the boundary Σ's.

   Both are closed cells of E_D over the same context with closed data, and their images in the free pair agree. So the coherence case of (SLOT-coh), one dimension up, gives an `inv` head between them. For this the boundary must be expressible over Π ⊗ J, which is **(L2)**.
4. *Naturality in the tuple.* Σ_k must be compatible with the faces and composites of the generators' shapes. These are cells over Π ⊗ J at J in □_Λ: [1], [1]ⁿ, Λ, [2] and iterates, in the undirected slots. In the spine they are directed cells handled by the combined form. This is (L2) again. It is the same list of shapes and the same constructions as the span translation.
5. *Higher coherence.* Any two choices of Σ_k with the same boundary are joined by a coherence-case head, which is `inv`, and so on upwards. So the space of Σ_k is contractible. The same holds for Σ_node, whose boundary is two composites of slot actions with equal images.

**The inputs.**
- **(L1)** Multimaps out of computads in 𝒱 = C are determined by generator tuples, through the Gray tensor of their shapes. For strict ω-categories this is Steiner's theory (Ara–Maltsiniotis, arXiv:1607.00668, App. A). For Cat_ω it is Campion's Gray tensor on Steiner shapes (arXiv:2311.00205), with C presenting it (`semantics-gaps.md` §1). *[paper, to pin: the precise statement that Campion's tensor of free shapes is the free object on the Steiner tensor.]*
- **(L2)** For every Π and J in □_Λ, the cells of type (HR) over Π ⊗ J exist as terms, with directed cells at the spine. This is `hr-without-a-rule.md` §§2.3–2.6 with W-1, W-2 and X-1 written in, and iterates by recursion (review §7). *[argued, checked]*
- **(L3)** 𝒱's value of a (SLOT-coh) head on Steiner shapes is joined to the identity, contractibly. On those shapes the Gray tensor is strictly associative and unital (Steiner; Ara–Maltsiniotis), and two composites with equal images in the free pair are equal there. So the identity is a solution of 𝒱's package, and the solution is unique up to contractible choice. *[argued from (L1)]*
- **(L4)** Definable objects are closed under the formers the gluing uses. Only those objects are fibres of a family (§46.3 (i)). *[as in §46.3]*

## 5. Where it can fail

1. **Pair-multimaps only: resolved 2026-12-23 [argued].** The worry was this. G acts on directed cells only at the spine (§27 rules out the two-sided oriented interchange), but Gl's rows for ⊗, I and the residuals read displayed multimaps of 𝒱, which are lax in every slot. It does not arise, because G never acts on a directed cell of a non-spine slot *as a cell*. This is the nerve argument of Theorem S40(a)′ part 3 (`one-sort-closed-structure.md` §7.2), which §25's input 2 uses:
   - A Θ-cell of G S is a map c : ⟦Θ⟧ → S, an operation with a probe input. Directed cells of every dimension are maps out of disk objects.
   - G on a multimap f at a tuple of such cells is f ∘ ⟪c₁, …, c_n⟫ followed by the probe p : (⟦Θ₁⟧, …, ⟦Θ_n⟧ ▸ ⟦Θ₁ ⊗ … ⊗ Θ_n⟧) (spec §8.2, derived from (a′)). This uses the slot action on *maps* in every slot. Cells enter only as `inv` naturality cells (§2.4), and directed cells only at the spine.
   - This defines a map out of the Day product of the nerves. It factors through the Gray product, which is the reflection, uniquely, because G-images are local. So the full Gray structure of the displayed side comes from 𝒱's reflection, and needs no directed interchange in the syntax.

   For Lemma L this changes the generator tuples of §4 step 1. They are tuples of maps c_i : ⟦D^{k_i}⟧ → S_i, not cells of a computad. Σ_k at a tuple is then the coherence-case head over **Π with the unary nodes c_i inserted on its input wires**, followed by p. That context is linear and planar, like Π_i⁺ in the sweep, so it is a bare or combined-form head; it needs fresh colours as in X-1. Naturality in the tuple is naturality along maps of shapes. That is substitution in c, which is strict, together with p's naturality in shapes, which is BREP's (p is a BREP-derived term). So **(L1) becomes the statement S40(a)′ part 3 already uses:** 𝒱's tensor on nerves is the reflection of the Day product, and G-images are local. In the Cat_ω reading this is Campion's Gray tensor, which is biclosed and cocontinuous in each variable (arXiv:2311.00205), with the grid tests. *[paper, as cited there.]*
2. **(L1)'s citation: pinned 2026-12-23 at the level of the construction.** Campion, *The Gray tensor product of (∞,n)-categories* (arXiv:2311.00205). Using his pasting theorem, he models (∞,n)-categories, for every n ≤ ∞, as presheaves on suitable categories of computads, and constructs the Gray tensor by Day convolution followed by reflection (abstract and main construction). That is the form item 1 uses. One step is left: check that the category of computads there contains the probe shapes ⟦Θ⟧ for the Θ that occur (globes and grids), or is dense with respect to them. The theorem number is to be read off the paper.
3. **(L3) at combined-form heads.** These are heads with directed spine cells in Π. On Steiner shapes they still compare composites with equal images, so the argument is unchanged. I have checked this only at the shapes of §2.6's sweep.

## 6. Comparison with the rectification route

- *Rectification* ("Prove the whole kernel sound"; outbox prompt) proves that the syntax is an object of Pair. That is a general theorem about algebras over contractible planar-pair operads, and it gives (U1) and (U2) at once.
- *Algebraic gluing* (this note) avoids Pair for Gl. It needs Lemma L, whose inputs are:
  - the span-translation cells already built;
  - two facts about 𝒱;
  - the check of §5 item 1.

  It does not say that E_D is an object of Pair. Canonicity does not need that, if §5 item 1 holds.

## 7. Next steps (CCB)

1. ~~Check §5 item 1~~ (resolved by the nerve argument; the residuals in Gl are the pullbacks of §25, which read only 𝒱's residuals and G's mate of μ).
2. Pin (L1)'s citation in its nerve form.
3. Write Σ_node and Σ_k at the generators of §2.6's sweep, as a test case.

## 8. Test case (2026-12-23) [by hand]

**The unitor.** Take Π = (x, y, f : (x ▸ y)) and k = ρ_f : f · 1_x ⇒ f, the smallest case of `hr-without-a-rule.md` §2. The glued data is closed objects S_x, S_y and a closed f̄. A generator tuple is one map c : ⟦Dᵏ⟧ → S_x.
- *G's side.* G(ρ_f̄) at c is ρ_f̄ ▹ c : (f̄ · 1) ∘ c ⇒ f̄ ∘ c. The node "· 1" has its own Σ_node(c) : (f̄ · 1) ∘ c ⇒ (f̄ ∘ c) · 1, which is the slot-action comparison of §2.2.
- *𝒱's side.* On the Steiner shape Dᵏ the unit is strict, so 𝒱's ρ at the G-data is joined to the identity (L3).
- *Σ_ρ(c).* It is a 3-cell between Σ_node(c) ; ρ_{f̄ ∘ c} and ρ_f̄ ▹ c. Its context is Π_c = (x′, x, y, c : (x′ ▸ x), f), which is Π with the unary node c inserted on the input wire. Both lowest maps have image the forest f(c), and every variable occurs. So it is a bare coherence-case head, the head B₁ of `hr-without-a-rule.md` §2 with e_x renamed c.
- *Naturality in c.* For a shape map u : ⟦D^{k′}⟧ → ⟦Dᵏ⟧, Σ_ρ(c ∘ u) is Σ_ρ(c) ▹ u, by strict substitution. No new cell is needed.

**The sweep's heads.** Take R_i, a combined-form head over Π_i⁺ (`hr-without-a-rule.md` §2.6). Insert unary nodes c_y on the input wires.
- *Linearity.* The result is linear, and each c_y needs a fresh colour, as in X-1.
- *Spine.* A directed cell β of Π_i⁺ stays on the spine. The inserted c's are unary, so the path from β's node to the root gains no slot.
- *Images.* The two lowest maps still have equal images, since precomposing both forests with the c's preserves equality.

So Σ_{R_i} at a tuple is a combined-form coherence-case head. The N-cells are ind terms, not generators of T_slot. Their Σ comes from (CYL-ind)'s row, S102, read on the glued data.

**Verdict on the test.** At the smallest head and at the sweep's heads, every Σ that Lemma L needs is an existing bare or combined-form head over Π with unary nodes inserted, followed by p. No new rule and no (SLOT-coh⊗) is used. This supports §4. It does not replace the independent check.
