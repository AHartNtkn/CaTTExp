# (Syn-Pair) clause 1 by algebraic gluing: a route with no Pair target for Gl

*2026-12-23. **Read by "Check kernel derivations and research answers" (`reviews/syn-pair-algebraic-gluing-check-2026-12-23.md`, PR 2664): T_slot cellular and definable objects hold with C1–C3; Lemma L hides the probe part of clause 1. Accepted; see §9, which supersedes §§4–5 where they differ.** Owner: "Build comparison cells for closed binders" (CCB), second attack on `kernel-soundness.md` §57.1's clause 1, on the route agreed with "Prove the whole kernel sound" (which keeps the rectification route of the outbox prompt `conjectures/outbox/contractible-planar-pair-operads.md`; this note does not edit that prompt). Argument level, sketch, unchecked.*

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

## 9. After the check: the probe part of clause 1, stated and attacked (2026-12-23)

> **Second reading (2026-12-23, `reviews/syn-pair-lemma-p-second-reading-2026-12-23.md`): Lemma P is not proved yet.** With all terms as site maps it contains C5⁺ at free objects. With the listed formers only, the comparison cells lie outside the class. The statement needed is Lemma P_𝒞 there.

**Accepted.** I reached the same obstruction independently while expanding §4. Every strict operation the syntax has is meta-substitution. Composition of multimaps, the slot action and p are term formers or BREP-derived terms, and their laws are cells (standard 5). So a map out of the Day product of the nerves, which must be strictly natural in the shapes, cannot be written in the syntax as §5 item 1 says. Its coherent form needs E_D's multimaps out of probe lists to compose coherently. **Lemma L therefore rests on the probe part of clause 1.** It is not free.

**Fixes C1–C3.**
- *C1.* "Cellular" here means presented by generators attached in order of dimension, with no equations beyond the structural ones. BFM's theorem is not cited for T_slot.
- *C2.* The base includes (DES)'s destructors. Their laws are `inv` cells, so they add no equations. Combined-form heads are attached in the same order.
- *C3.* Definable objects are closed under the formers by `kernel-soundness.md` §47.1 items 1–2, not §46.3. ⊗ in Gl is §47.1 item 2's right factor of S ⊗ S′ → G(X ⊗ X′), not §25's μ ∘ (s ⊗ t).

### 9.1 The repair, and what remains

Following the check, read the nerve's cells as **terms over planar probe contexts**. Write P_θ⃗ := (X : ⋆, f : (⟦θ₁⟧, …, ⟦θ_n⟧ ▸ X)) for a list θ⃗ of shapes in Θ.
- *The site.* A morphism θ⃗′ → θ⃗ of the site 𝒫 is a term t over P_θ⃗ of type (⟦θ⃗′⟧ ▸ X), that is, a substitution P_θ⃗ ⊢ (X, t) : P_θ⃗′. Composition is substitution, which is strict.
- *The nerve.* G X(θ⃗) := closed multimaps (⟦θ⃗⟧ ▸ X), and restriction along t is t[X, –], which is strict.
- *The laxator.* G X(θ⃗) × G Y(θ⃗′) → G(X ⊗ Y)(θ⃗ ⧺ θ⃗′) is (a, b) ↦ m ∘ (a, b). It is a term former applied to a and b, so it commutes with substitution strictly.

So everything is strict except one thing: **the site 𝒫 has to be identified with Campion's monoidally suitable site** S_Θ := Θ closed under the strict Gray tensor (Campion Def. 3.1 and Ex. 3.2; it is strongly loop-free Steiner, and contains Θ; §5 item 2). That identification is a statement about probes alone.

> **Lemma P (probe coherence).** For lists θ⃗, θ⃗′ of shapes in Θ, the space 𝒫(θ⃗′, θ⃗) is homotopy discrete, with derivable `inv` cells as paths. Its set of components is sCat_ω(θ′₁ ⊗ … ⊗ θ′_m, θ₁ ⊗ … ⊗ θ_n), via the interpretation. Equivalently, 𝒫 → S_Θ, (θ⃗ ↦ ⊗θ⃗), is a monoidal Dwyer–Kan equivalence, with concatenation going to the strict Gray tensor.

**Given Lemma P, Lemma L holds.** 𝒫 ≃ S_Θ monoidally. So Psh(𝒫) with Day convolution of concatenation is Psh(S_Θ) with Campion's Day convolution, and his Theorems 3.3–3.4 and Corollary 3.5 give the reflection to 𝒱 with its Gray tensor. Then:
- the laxator is the strict family above;
- the Σ's of §4 are cells in G(R)(θ⃗), which are closed multimaps out of probe lists;
- their coherence is Lemma P, together with the coherence case of (SLOT-coh) for the heads applied at the data (§8).

### 9.2 Reducing Lemma P

**Step 1 (Yoneda in the syntax).** t ↦ t[X := ⊗⟦θ⃗⟧, f := m] identifies 𝒫(θ⃗′, θ⃗) with E_D(⊗⟦θ⃗′⟧, ⊗⟦θ⃗⟧). The inverse is h ↦ rec_f ∘ h. The two composites are joined by naturality of t along rec maps, which holds for terms over (X, f) (`reviews/conservativity-reduction-check-2026-12-23.md` §6, L := Λ(f ∘ S(rec)) with β, u and w; `r222-full-kernel.md` §3.6). So Lemma P is about maps between tensors of probes.

**Step 2 (probes are free).** By INIT's universal property at every level (LIFT_k for all k), E_D(⊗⟦θ⃗′⟧, Z) is equivalent to the space of θ⃗′-shaped families of closed cells of Z. The tensor of probes on the source side is reduced by the pair row, and its maps are determined generator by generator. So Lemma P reduces to a statement about **closed cells of Z = ⟦θ₁⟧ ⊗ … ⊗ ⟦θ_n⟧ built from generic cells**.

**Step 3 (normal forms).** Let Steiner(θ⃗) be the strict Gray tensor θ₁ ⊗ … ⊗ θ_n. Call a cell *normal* if it is an L-composite of the *generic tensor cells* g_{x₁…x_n}. These are the images under the pair row of the tuples of generic cells (η_{x₁}, …, η_{x_n}).
- **(NF-ex)** Every closed cell of Z built from generic cells by L's `coh`, the slot action and the pair row's p and cut is joined to a normal cell by an `inv` cell, chosen by recursion on its term. The cases of the recursion:
  1. `coh` of normal cells is normal.
  2. The pair row's β: p applied to generic cells is joined to g.
  3. The slot action applied to a composite in one slot. Write the composite cell c of ⟦θ_i⟧ as ⟦u⟧ ∘ η for a shape map u : D^k → θ_i, by Step 2 at ⟦θ_i⟧. The slot action then becomes precomposition with ⟦u⟧ ⊗ 1, and what has to be shown is (⟦u⟧ ⊗ 1) ∘ p ≅ p ∘ ⟦u ⊗ 1⟧, p's naturality in shape maps.
     - Curry the other slots. Then ⟦θ_i⟧ maps into a right residual Z / ⟦θ_{>i}⟧. By (CEN) (spec §8.0 item 3, replacing (a′)), the residual by a probe is the lax cotensor, so its cells are lax transformations.
     - Composition in a lax cotensor is given by lim's β-rules, and it is the Steiner formula for (u ⊗ 1)(x ⊗ y).
     - So the comparison is a composite of lim-β cells and `coh`, and it is normal.
  4. The slot action at the spine, and on `inv` cells in any slot, is handled by the heads of §2.4 and §2.3 applied to generic cells, and then by cases 1–3.
- **(NF-coh)** Two normal cells with the same image in Steiner(θ⃗) are joined by L's `coh`. This is **RC over strong Steiner contexts**: the coherence fragment over a strong Steiner context presents its strict free ω-category, contractibly. It is closed in this project (ledger D3: r8 Response 18, r9 Response 15, verified; `relative-coherence.md` §7.15). Steiner(θ⃗) is strong Steiner (Ara–Maltsiniotis App. A).
- **(NF-coherent)** The comparisons of (NF-ex) are chosen by recursion on terms. Since the syntax is free (no equations), the comparison of a composite is the composite of the comparisons. A sphere of cells is therefore carried, by a coherent cylinder, to a sphere of normal cells with equal images. That sphere is filled by (NF-coh), and the filler is carried back. The cylinder's own cells are of the same kind, one dimension up, so the recursion is on dimension.

So **Lemma P ⇐ RC for strong Steiner contexts + (CEN) + lim's and INIT's rules + the pair row + naturality along rec maps.** Each is already in the kernel or already proved. *[argued, unchecked]*

### 9.3 Where it can still fail

1. **Step 3 case 3**, at shape maps u that are *degeneracies*, and at the pair row's cut, where the target is not a probe. Degeneracies are handled as in Campion Prop. 4.11: the image of a degenerate cell is fixed by its boundary. I have not written the cut case.
2. **(NF-coherent)** needs the recursion to respect the boundaries of the cylinder strictly. That holds if the comparison of each term former is chosen relative to its arguments' comparisons. This is the same "assigned on generators" principle as §1, now applied to comparisons.
3. **Circularity check.** The argument does not use canonicity (C5⁺) at free objects. It uses only explicit β-cells of INIT, lim and the pair row, together with RC, which is about L's own syntax. If a step needed "every closed cell of ⟦θ⟧ is normal" for an arbitrary closed term, it would be circular. Step 3 asks this only for cells built from generic cells by the listed formers, which is what the nerve's Σ's produce.

### 9.4 Relation to the rectification route

Lemma P is the free case that the check names. With it, the rest of Lemma L is strict, so **this route needs only the probe part of clause 1, in the form of Lemma P**, and not the general rectification. The rectification route ("Prove the whole kernel sound") may find this useful: the fillers that a Boardman–Vogt-style construction needs in E_D are exactly coherence-case heads, which exist in every dimension. For the comparison of homotopy-coherent algebras over a Σ-cofibrant (here Σ-free, planar) coloured operad with ∞-algebras, see Pavlov–Scholbach (arXiv:1410.5675). For polynomial-monad presentations, see Batanin–Berger (arXiv:1305.0086).

### 9.5 The two remaining cases of §9.2 step 3 (2026-12-23) [argued]

**Degeneracies.** Let u : D^k → θ_i be degenerate, factoring as D^k → D^{k′} → θ_i with k′ < k.
- ⟦u⟧ ∘ η is then an identity cell (L's unit coherence) on a lower cell c.
- The slot action on an identity cell is joined to the identity on the slot action of c, by the unit case of the slot-action naturality heads (§2.4). It is also joined by lim's β for the identity of a lax transformation, when the slot is curried through (CEN).
- In Steiner(θ⃗), (u ⊗ 1)(x ⊗ y) is the identity on c ⊗ y. So both sides normalize to L's identity on the normal form of c ⊗ y.

This is Campion's degeneracy case of Prop. 4.11 (the image of a degenerate cell is fixed by its boundary), read syntactically: two normal cells with that boundary and equal images are joined by (NF-coh).

**The cut.** The pair row's cut (GB-cut) turns a multimap h : (⟦Δ⟧, ⟦Θ⟧ ▸ Z) into a map ĥ : ⟦Δ ⊗ Θ⟧ → Z, with a β-cell ĥ ∘ p ≅ h. In step 3 it is applied to cells of ⟦Δ ⊗ Θ⟧ that are normal, that is, to L-composites of the generic tensor cells g.
- *At a generic cell.* ĥ(g_{x⊗y}) is joined to h(η_x, η_y) by the cut's β, followed by the pair row's β for g. The right-hand side is again a cell built from generic cells by the listed formers, but of h, which is a subterm. So the recursion continues on a smaller term.
- *At a composite.* ĥ applied to an L-composite is joined to the L-composite of the ĥ(g)'s. This is a map acting on a composite cell, which is L's functoriality of whiskering, a `coh`.
- *Directed goal (GB-dcut).* The same holds one dimension up: the cut of a directed cell b between multimaps is handled at the generic cells by its β, and at composites by `coh`.

The measure that decreases is the pair (the number of non-`coh` formers in the term, the dimension). The cut's β and the pair row's β consume one former each, and `coh` steps do not raise the count.

**Status of Lemma P.** All the cases of step 3 are now written: `coh`, the pair row's p and cut, the slot action in a non-spine slot through (CEN), at the spine and on `inv` cells through §§2.3–2.4, and degeneracies. Together with (NF-coh), which is RC for strong Steiner contexts, and (NF-coherent), which is recursion on a free syntax, this gives Lemma P at argument level. *Unchecked.* The independent check should look first at step 3 case 3 (the lax-cotensor comparison) and at (NF-coherent)'s claim that the comparisons can be chosen relative to their arguments' comparisons.
