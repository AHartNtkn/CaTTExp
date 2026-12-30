# (Syn-Pair) clause 1 by algebraic gluing: a route with no Pair target for Gl

*2026-12-23. **Read by "Check kernel derivations and research answers" (`reviews/syn-pair-algebraic-gluing-check-2026-12-23.md`, PR 2664): T_slot cellular and definable objects hold with C1–C3; Lemma L hides the probe part of clause 1. Accepted; see §9, which supersedes §§4–5 where they differ.** Owner: "Build comparison cells for closed binders" (CCB), second attack on `kernel-soundness.md` §57.1's clause 1, on the route agreed with "Prove the whole kernel sound" (which keeps the rectification route of the outbox prompt `archive/conjectures/retired/contractible-planar-pair-operads.md`; this note does not edit that prompt). Argument level, sketch, unchecked.*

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

This is the sense of "cellular" in Garner's *Homomorphisms of higher categories* (arXiv:0810.4450) and in Bourke's *Iterated algebraic injectivity and the faithfulness conjecture* (arXiv:1811.09532). There, a cellular globular theory is a coherator, and models are algebraically injective objects.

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
2. **(L1)'s citation: pinned 2026-12-23 at the level of the construction.** Campion, *The Gray tensor product of (∞,n)-categories* (arXiv:2311.00205). Using his pasting theorem, he models (∞,n)-categories, for every n ≤ ∞, as presheaves on suitable categories of computads, and constructs the Gray tensor by Day convolution followed by reflection (abstract and main construction). That is the form item 1 uses. One step is left: check that the category of computads there contains the probe shapes ⟦Θ⟧ for the Θ that occur (globes and grids), or is dense with respect to them. *Done 2026-12-30:* `strict-equals-weak-steiner.md`, Corollary 7, proves it with the finite strongly loop-free Steiner complexes as the category; these contain Θ, the globes and the grids.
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
- *Naturality in c* (corrected 2026-12-23, §10.8 N7). For a shape map u : ⟦D^{k′}⟧ → ⟦Dᵏ⟧, Σ_ρ(c ∘ u) and Σ_ρ(c) ▹ u are **different terms**. The laws of planar substitution are cells (spec §8.1), so u is a strict insertion only when it is a mere insertion. They are joined by a naturality cell, and its higher coherences exist and are unique, by Lemma P_𝒞(Π) (`probe-fragment.md` §5). Take Π := Π_c with generic nodes, and compare the two sides there as 𝒞-terms with equal images. Substituting the actual terms is strict. So a new cell is needed, but no new rule.

**The sweep's heads.** Take R_i, a combined-form head over Π_i⁺ (`hr-without-a-rule.md` §2.6). Insert unary nodes c_y on the input wires.
- *Linearity.* The result is linear, and each c_y needs a fresh colour, as in X-1.
- *Spine.* A directed cell β of Π_i⁺ stays on the spine. The inserted c's are unary, so the path from β's node to the root gains no slot.
- *Images.* The two lowest maps still have equal images, since precomposing both forests with the c's preserves equality.

So Σ_{R_i} at a tuple is a combined-form coherence-case head. The N-cells are ind terms, not generators of T_slot. Their Σ comes from (CYL-ind)'s row, S102, read on the glued data.

**Verdict on the test.** At the smallest head and at the sweep's heads, every Σ that Lemma L needs is an existing bare or combined-form head over Π with unary nodes inserted, followed by p. No new rule and no (SLOT-coh⊗) is used. This supports §4. It does not replace the independent check.

## 9. After the check: the probe part of clause 1, stated and attacked (2026-12-23)

> **Second reading (2026-12-23, `reviews/syn-pair-lemma-p-second-reading-2026-12-23.md`): Lemma P is not proved yet.** With all terms as site maps it contains C5⁺ at free objects. With the listed formers only, the comparison cells lie outside the class. The statement needed is Lemma P_𝒞 there. *Lemma P is withdrawn. §10 states Lemma P_𝒞, for a fragment 𝒞 that contains its own comparisons, and argues it (unchecked).*

**Accepted.** I reached the same obstruction independently while expanding §4. Every strict operation the syntax has is meta-substitution. Composition of multimaps, the slot action and p are term formers or BREP-derived terms, and their laws are cells (standard 5). So a map out of the Day product of the nerves, which must be strictly natural in the shapes, cannot be written in the syntax as §5 item 1 says. Its coherent form needs E_D's multimaps out of probe lists to compose coherently. **Lemma L therefore rests on the probe part of clause 1.** It is not free.

**Fixes C1–C3.**
- *C1.* "Cellular" here means presented by generators attached in order of dimension, with no equations beyond the structural ones. BFM's theorem is not cited for T_slot.
- *C2.* The base includes (DES)'s destructors. Their laws are `inv` cells, so they add no equations. Combined-form heads are attached in the same order.
- *C3.* Definable objects are closed under the formers by `kernel-soundness.md` §47.1 items 1–2, not §46.3. ⊗ in Gl is §47.1 item 2's right factor of S ⊗ S′ → G(X ⊗ X′), not §25's μ ∘ (s ⊗ t).

### 9.1 The repair, and what remains

Following the check, read the nerve's cells as **terms over planar probe contexts**. Write P_θ⃗ := (X : ⋆, f : (⟦θ₁⟧, …, ⟦θ_n⟧ ▸ X)) for a list θ⃗ of shapes in Θ.
- *The site.* A morphism θ⃗′ → θ⃗ of the site 𝒫 is a term t over P_θ⃗ of type (⟦θ⃗′⟧ ▸ X), that is, a substitution P_θ⃗ ⊢ (X, t) : P_θ⃗′. Composition is substitution, which is strict.
- *The nerve.* G X(θ⃗) := closed multimaps (⟦θ⃗⟧ ▸ X), and restriction along t is t[X, –], which is strict.
- *The laxator.* G X(θ⃗) × G Y(θ⃗′) → G(X ⊗ Y)(θ⃗ ⧺ θ⃗′) is (a, b) ↦ m ∘ (a, b). **It is not strictly natural** (corrected 2026-12-23; counterexample in `reviews/probe-fragment-check-2026-12-23.md` §3). Restricting along t gives m ∘ (t[X, a], b) on one side and (t ⧺ 1)[X ⊗ Y, m ∘ (a, b)] on the other. These are joined by a cell, not by an equality, already at t := f · 1. The naturality cells, with all higher coherences, come from Lemma P_𝒞(Π) at the node (X, Y ▸ R), followed by substitution of m, a and b, which is strict (`probe-fragment.md` §5). The same applies to G f and to the Σ's at site maps that are not mere insertions.

So everything is strict or natural by a coherent family of cells from Lemma P_𝒞(Π), except one thing: **the site 𝒫 has to be identified with Campion's monoidally suitable site** S_Θ := Θ closed under the strict Gray tensor (Campion Def. 3.1 and Ex. 3.2; it is strongly loop-free Steiner, and contains Θ; §5 item 2). That identification is a statement about probes alone.

> **Lemma P (probe coherence).** For lists θ⃗, θ⃗′ of shapes in Θ, the space 𝒫(θ⃗′, θ⃗) is homotopy discrete, with derivable `inv` cells as paths. Its set of components is sCat_ω(θ′₁ ⊗ … ⊗ θ′_m, θ₁ ⊗ … ⊗ θ_n), via the interpretation. Equivalently, 𝒫 → S_Θ, (θ⃗ ↦ ⊗θ⃗), is a monoidal Dwyer–Kan equivalence, with concatenation going to the strict Gray tensor.

**Given Lemma P, Lemma L holds.** 𝒫 ≃ S_Θ monoidally. So Psh(𝒫) with Day convolution of concatenation is Psh(S_Θ) with Campion's Day convolution, and his Theorems 3.3–3.4 and Corollary 3.5 give the reflection to 𝒱 with its Gray tensor. Then:
- the laxator is the family above, natural by Lemma P_𝒞(Π)'s cells;
- the Σ's of §4 are cells in G(R)(θ⃗), which are closed multimaps out of probe lists;
- their coherence is Lemma P, together with the coherence case of (SLOT-coh) for the heads applied at the data (§8).

### 9.2 Reducing Lemma P

**Step 1 (Yoneda in the syntax).** t ↦ t[X := ⊗⟦θ⃗⟧, f := m] identifies 𝒫(θ⃗′, θ⃗) with E_D(⊗⟦θ⃗′⟧, ⊗⟦θ⃗⟧). The inverse is h ↦ rec_f ∘ h. The two composites are joined by naturality of t along rec maps, which holds for terms over (X, f) (`reviews/conservativity-reduction-check-2026-12-22.md` §6, L := Λ(f ∘ S(rec)) with β, u and w; `r222-full-kernel.md` §3.6). So Lemma P is about maps between tensors of probes.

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

## 10. Lemma P_𝒞: a fragment that contains its own comparisons (2026-12-23) [argued; checked, not proved yet]

> **Checked 2026-12-23** (`reviews/lemma-p-normalization-check-2026-12-23.md`): the method is right and not circular, and no obstruction was found. But clause 4′ and the class 𝒪 are wrong as written, one critical pair is missing, and the laxator is not strict. Repairs N1–N7 are given there. **They are written in (§§10.8–10.9) and re-read (§7 of the review): no gap found, apart from two short cases, M1 and M2, that are given there. N2 and N3 are the reviewer's own arguments, so §10.9 and rows 3–5 of the list still need another reader.**

*This section answers both readings:*
- *`reviews/lemma-p-check-2026-12-23.md`, PR 2731, with its §6 addendum;*
- *`reviews/syn-pair-lemma-p-second-reading-2026-12-23.md`, PR 2734.*

*Lemma P as stated in §9.1 is withdrawn. It is the probe case of C5⁺, so it is circular. Restricting the maps to the listed terms does not help, because the comparison cells lie outside the list. Taking the full sub-∞-groupoid on the listed terms does not help either: its higher spheres are arbitrary E_D cells, and handling them needs C5⁺ again (addendum §6). The repair below has to meet three conditions:*
- *it defines the paths of the site, at every level, as the cells of one generated class;*
- *the class contains every comparison the proof uses;*
- *every former of the class has its case.*

### 10.1 The class and the statement

**Objects.** Let 𝒪 be the least class of closed objects that contains:
- the probes ⟦θ⟧ for θ ∈ Θ, and the unit I;
- X ⊗ Y for X, Y ∈ 𝒪;
- the residuals W/⟦θ⟧ and ⟦θ⟧\W for W ∈ 𝒪;
- the lims at shapes that (CEN) uses to present those residuals.

Every object of 𝒪 is computed from shapes. No object of an arbitrary signature occurs.

**Terms.** 𝒞 is the class of terms, of every dimension, generated over the probe contexts P_θ⃗ (and over closed 𝒪-contexts) by the following formers, taken at 𝒪-objects only.

| | Formers | Cells they contribute |
|---|---|---|
| (a) | variables, generic cells η_x, substitution | — |
| (b) | L's `coh`, at every dimension | cylinder composition, units, interchange |
| (c) | the pair row: p, the cut ĥ, (GB-dcut) | its β-cells; its uniqueness cells at every level n ≥ 1 |
| (d) | the unit row: tt; (A1) I ≃ ⊤ | its β- and uniqueness cells |
| (e) | the residual rows: Λ, ev | their β, η and uniqueness cells at every level |
| (f) | lim at shapes: legs, Λ | its β, η and uniqueness cells at every level |
| (g) | (CEN), and its inverse κ_n | the two `inv` composites |
| (h) | the (SLOT-coh) heads, bare and combined, with their naturality instances (§§2.3–2.4) | the heads themselves |
| (i) | (DES) destructors | the inverse cells, and their uniqueness |
| (j) | the shape-pair row ⊗⟦θ⃗⟧ ≃ ⟦θ₁ ⊗ … ⊗ θ_n⟧ | its β and uniqueness cells |

**This is the fragment of `probe-fragment.md` §1** ("Prove the whole kernel sound", PR 2744), items 1–8. That note's §2 shows that every comparison the proof uses is a 𝒞-term, and its §4 shows that 𝒫_𝒞 is a site without reference to E_D's homotopy. The table above matches its items as follows:
- (b), (h): item 1;
- the slot action: item 2, handled in clause 5;
- (i): item 3;
- (a), INIT: item 4;
- (c), (d), (e): item 5;
- (f): item 6;
- (g), (j): item 7 (iii), (iv);
- the cylinder actions: item 8, handled in clause 4′ below.

(A1) should be added to its item 5. Where the two lists differ, `probe-fragment.md` governs. This section is the other half of the repair: normalization inside 𝒞.

"Its uniqueness cells at every level" means the higher cuts of the row: LIFT_k for all k, and its analogues for the residual, lim and shape-pair rows. These are what make each universal property contractible, not merely unique up to a cell.

**The site.** 𝒫_𝒞 has lists θ⃗ as objects. Its maps θ⃗′ → θ⃗ are the 𝒞-terms over P_θ⃗ of type (⟦θ⃗′⟧ ▸ X). Its k-paths, for every k, are the `inv` 𝒞-cells of dimension k between them. So 𝒫_𝒞 is the ∞-groupoid-enriched category **generated** by 𝒞. Its higher cells are 𝒞-cells, never arbitrary E_D cells. This meets the addendum's condition.

> **Lemma P_𝒞.** The functor 𝒫_𝒞 → S_Θ, θ⃗ ↦ θ₁ ⊗ … ⊗ θ_n, induced by the strict interpretation, is a Dwyer–Kan equivalence, monoidal for concatenation and the strict Gray tensor. That is:
> 1. *(homotopy discreteness)* any two parallel 𝒞-cells of the same dimension with the same strict image are joined by an `inv` 𝒞-cell;
> 2. *(components)* every strict functor ⊗θ⃗′ → ⊗θ⃗ is the image of a 𝒞-map.

**Not circular.** At θ⃗ = (θ) and θ⃗′ = (Dᵏ), Lemma P_𝒞 says only that 𝒞-cells of ⟦θ⟧ are the strict cells of θ. 𝒞 excludes every former at an object outside 𝒪, and every opaque or signature constant. So this is a statement about a fixed, explicitly generated fragment. It is the statement "the free model of the theory 𝒞 on Θ is strict", and not C5⁺.

**What Lemma L needs (the second reading's §1).** The site needs:
- the generic cells, L's `coh`, p, m and tt, which are formers (a)–(d);
- closure under substitution and the rows' cuts, by construction.

The nerve G X(θ⃗) stays the space of all closed multimaps (⟦θ⃗⟧ ▸ X), restricted along 𝒫_𝒞. *(Corrected, N7.)* The laxator is not strict. What Lemma L needs is Lemma P_𝒞(Π) of `probe-fragment.md` §5, which follows from Lemma P_𝒞 by BREP's Λ at (Π; a⃗).

### 10.2 The normalization

**Tests and normal forms.** For an object W ∈ 𝒪, define its *tests*. Each test is an operation that sends a k-cell into W to a k-cell into a tensor of shapes:
- at a tensor of shapes, the identity;
- at W/⟦θ⟧, evaluation at the generic cell of ⟦θ⟧ in the last slot, followed by the tests of W;
- at ⟦θ⟧\W, the same in the first slot;
- at a lim, each leg, followed by the tests of its value.

At a tensor Z = ⟦θ₁⟧ ⊗ … ⊗ ⟦θ_n⟧, a cell is *normal* if it is an L-composite of generic tensor cells, taken through the shape-pair row (j). Then the generic cells are literally a substitution from the strong Steiner context Steiner(θ⃗) (second reading §3, the shape-pair point).

A cell into W is *normal* if each of its tests is normal and the cell is the Λ / lim-tuple of its tests. This is the second reading's definition by output object.

**The two functions.** By recursion on the term, define:
- N(T), a normal cell;
- c(T), an `inv` 𝒞-cylinder from T to N(T) whose sides are **literally** c(∂T). This is chosen relative to the arguments, as in the first reading's §2.

The cylinder is a term of the square type with those sides, so the boundaries match by typing.

**The measure.** Order terms by:
1. dimension;
2. then the multiset of sizes of the multimaps still to be evaluated at generic cells;
3. then the size of the term.

This is the second reading's §3 repair, with a tie-breaker. Every clause below calls N and c only on terms that are smaller in this order:
- boundaries have lower dimension;
- a cut at a composite of r generic cells replaces one multimap ĥ by r copies of the smaller h;
- β-steps remove a former.

**The clauses.** Let T be a 𝒞-cell into W ∈ 𝒪. Its arguments, and its boundaries, already carry N and c.
1. *W not a tensor of shapes.* N(T) is the Λ / lim-tuple of the N of its tests. c(T) is obtained by applying Λ / tupling to c(test(T)), and then precomposing with the row's η-cell at T. **So the η-cells of (e), (f) and (j) are fired by c at every non-tensor output, always.**
2. *T = `coh`[σ].* N(T) := `coh`[N(σ)]. c(T) := `coh`'s action on the cylinder c(σ). Its sides are c of the boundary, by typing (first reading §2).
3. *T = a generic cell, or a generic tensor cell.* T is normal, with c(T) = id.
4. *T a redex of a row, at generic arguments.* This covers:
   - ev(Λ t, η);
   - a leg of a lim-tuple;
   - ĥ(g_{x⃗});
   - p(η⃗);
   - tt at a list;
   - (CEN)∘κ_n;
   - a (DES) inverse composed with its cell;
   - an instance of a (SLOT-coh) head at generic data.

   Each has a fixed `inv` step cell e : T ≅ T′, with T′ smaller. Set N(T) := N(T′) and c(T) := c(T′) ∘ e. **So every β-step that c uses is fired at its source.**
4′. *(Superseded by §10.9, N2: the normal form below has the wrong boundary.)* *T a cylinder action, that is, a (CYL-ind) instance ind(d; e) (`probe-fragment.md` item 8), at an `inv` 𝒞-cylinder e.*
   - If e is refl, this is a redex of clause 4, and its step is comp.
   - Otherwise, take N(e) and c(e) by recursion, since e is smaller. N(e) is a normal `inv` cell, so its image is an identity. (NF-coh) joins it to the identity cylinder by a `coh` cell ζ.
   - So e is joined to refl by the `inv` 𝒞-cell ζ ∘ c(e). Apply ind's own action on that 2-cylinder, an instance of item 8 one dimension up, to get ind(d; e) ≅ ind(d; refl). Then comp gives ≅ d. Set N(T) := N(d), with c(T) that composite followed by c(d).
   - The boundaries are literal, because ind's action on the 2-cylinder has the actions on its sides as its boundary, by typing.
   - The measure decreases: d and e are proper subterms, and the action on the 2-cylinder is used only as a step, never normalized as a whole. Its own atom case is clause 6 (i).
   - Motives with p or the cut carry `mix`. They are admitted by `probe-fragment.md` §3 (b), through Lemma M. For the kernel without marks, there is no side condition at all (§10.6, F2).
5. *T a map applied to a composite or a whiskered cell.* This means F(… , coh[τ], …), for F a cut, ev, a leg, or a slot action. Move F inside by L's functoriality of whiskering, which is a `coh` (§9.5, "At a composite"), and recurse on the pieces.
   - For a slot action on a composite in slot i, use the second reading's §2 with the first reading's remark: curry the right-hand slots by (CEN) (F1: iterated, via Prop. P's reduction); combine the left-hand slots into one probe by the cut; and apply the directed form of (SLOT-coh) to the node cell c.
   - Degeneracies are as in §9.5.
6. *T itself one of the step cells of clause 4, or an η, uniqueness or (CEN) cell, as an atom of dimension k + 1.* This is what the addendum asks: the comparisons are in 𝒞, so they occur as terms, and each needs a case.
   - Let e : S ≅ S′ be such an atom. Then N(S) and N(S′) are normal with equal images, because every step cell is interpreted as an identity in the strict model. Set N(e) := the `coh` filler κ between them that (NF-coh) gives.
   - c(e) must fill the square whose top is e, whose sides are c(S) and c(S′), and whose bottom is κ. There are three cases:
     - *(i) e is a step that clause 4 fires at S.* Then c(S) = c(S′) ∘ e by definition, and N(S) = N(S′), so κ = id. The square is filled by L's `coh` with e and c(S′) as variables (unit and associativity).
     - *(ii) e is an η-cell at a non-tensor output.* Clause 1 fires it at S. Then c(S) is literally Λ(c(test S)) ∘ e. Its comparison with c(S′) is the comparison of two factorizations through the same universal object: Λ(c(test S)) against η_{S′} followed by Λ(c(test S′)) and the β-step of S′'s test. This is the triangle identity of the row. It is filled by the row's uniqueness cell at the next level, which is in 𝒞 as row (c), (e), (f) or (j).
     - *(iii) e is a step, at a non-generic argument, that clause 4 does not fire at S.* Example: a β-cell of the cut at a composite, where c(S) went through clause 5 instead. These are the **critical pairs**. §10.3 lists them.
7. *T a cylinder or square built by `coh` from atoms of clause 6.* This is clause 2 one dimension up.

### 10.3 The critical pairs

*Superseded by the completed list in §10.8, after N3 and the machine test of §10.10.* A critical pair is a term S at which two clauses could apply. One clause is fired by the recursion. The other occurs as an atom e in some 𝒞-cell, and c(e) then needs a filler. The pairs fall into four kinds.

| Kind | Example | Filler |
|---|---|---|
| **β against functoriality.** A β-step of a row, at an argument that is a composite | ĥ(coh[g⃗]) by the cut's β (fired after clause 5), against the cut's β at the composite | The two ways of computing ĥ on a composite: β first then whiskering, or the reverse. This is the cut's **naturality** cell, which the row's uniqueness cell at level 1 supplies (LIFT₁: two maps out of ⟦Δ ⊗ Θ⟧ agreeing on generic data are joined, coherently). In 𝒞, by (c) |
| **β against η of the same row** | ev(Λ t, η) inside clause 1's η-expansion | Triangle identities, and their higher coherences. Filled by the row's uniqueness cells at levels ≥ 1, as in clause 6 (ii). In 𝒞, by (e), (f), (j) |
| **Steps of different rows at disjoint positions** | the cut's β in slot 1 and the pair row's β in slot 2 | Interchange in L: a `coh` |
| **(CEN) against lim's β** | a cell of W/⟦θ⟧ read through κ_n, against its legs | (CEN) is an equivalence of universal objects. Its two composites are joined by the uniqueness cells of the lim at shapes and of the residual. In 𝒞, by (f), (g) |

**Why the list is complete.** A step cell of 𝒞 belongs to exactly one row, (c)–(j). Its source is either:
- a redex at generic arguments (clause 4, fired, case (i));
- an η-expansion site (clause 1, fired, case (ii));
- a redex at a composite (the first kind);
- a redex at the output of another redex of the same row (the second kind);
- a redex in a slot disjoint from another step (the third kind).

(CEN) is the only cell that relates two rows' universal objects (the fourth kind). The (SLOT-coh) heads and the (DES) inverses are steps of clause 4 at generic data. At non-generic data they reduce to generic data by clause 5, which is the first kind with the head's own naturality instance (h) as the filler. That naturality instance is a head by `slot-coherence.md` §2.4.

**The principle behind it.** Every filler is either a `coh`, or a uniqueness cell of a universal property that 𝒞 itself contains. That is the sense in which 𝒞 contains its own comparisons. The higher cells of 𝒫_𝒞 are generated by the same list, so no arbitrary E_D cell is ever needed.

### 10.4 Proof of Lemma P_𝒞 from §10.2–10.3

**Homotopy discreteness.** Let T, T′ be parallel 𝒞-cells with the same strict image.
- N(T) and N(T′) are normal and parallel up to the cylinders c(∂T). Their boundaries are the same normal cells, since c is literal on boundaries. They have equal image.
- (NF-coh), which is RC over the strong Steiner context Steiner(θ⃗) (ledger D3), gives a `coh` cell κ : N(T) ≅ N(T′) at a tensor output. At other outputs, apply it to the tests and then Λ / tuple.
- Then c(T′)⁻¹ ∘ κ ∘ c(T), composed in the cylinder by `coh`, is an `inv` 𝒞-cell T ≅ T′.

Every `inv` cell maps to an identity in Steiner(θ⃗), since Steiner complexes that are loop-free have no non-identity invertible cells. So two parallel joins J, J′ again have equal images, and the same argument applies one dimension up. Hence every sphere of 𝒫_𝒞 is filled in 𝒞.

**Components.** Let F : Steiner(θ⃗′) → Steiner(θ⃗) be a strict functor.
- Through the shape-pair row (j) on both sides, a 𝒞-map is a map out of ⟦θ′₁ ⊗ … ⊗ θ′_m⟧. By INIT at that probe, such a map is given by a value on each generator, with boundary the values on lower generators.
- Choose the values by induction on dimension, as L-terms over Steiner(θ⃗) whose image is F of that generator. RC gives existence relative to already chosen boundary terms: the coherence fragment presents the strict free ω-category *fully* in every dimension.
- The resulting map has image F. Injectivity on components is homotopy discreteness at dimension 0.

**Monoidality.** Concatenation goes to ⊗ by the pair row, and the unit to I ≃ ⊤ by (A1) and the unit row (L5 of the second reading).

### 10.5 The site S_Θ, and completeness (second reading §5)

- S_Θ is not a suitable site in Campion's Def. 2.1, because it is not closed under subcomplexes. Use instead S, the site of Ex. 3.2 (all strongly loop-free Steiner complexes), and S_Θ ⊂ S as a full monoidal subcategory.
- Cat_ω^f → Psh(S_Θ) is fully faithful, since S_Θ contains the dense Θ.
- For X in Cat_ω^f and s ∈ S_Θ, the internal hom from s to X in Psh(S_Θ) is θ ↦ Map(θ ⊗ s, X), with Campion's ⊗ by Cor. 3.5 (`strict-equals-weak-steiner.md`, Corollary 7). That is the nerve of the residual X/s, and the mirror case is the same.
- So Cat_ω^f is an exponential ideal in Psh(S_Θ), and the reflected Day product is Campion's. For complete ω-categories, which 𝒱 uses, cite also Cor. 3.15.
- Prop. 4.11 is a guide for §9.5's degeneracies, not a premise.

### 10.6 Other repairs

- **F1** (first reading): iterated right residuals are the lax cotensor by θ_{i+1} ⊗ … ⊗ θ_n, by §8.0 (iv) at general pasting shapes, via Prop. P's reduction in `chapter8-brep.md`. This is used in clause 5.
- **F2** (first reading: gap marks in motives that contain p or the cut). For the kernel without marks there is no side condition on `mix` in the motive of (ind) or (CYL-ind). It was removed by C1 of `reviews/kernel-without-marks-conservativity-check-2026-12-23.md`; see `kernel-without-marks-rules.md`, its table row "(Core) at A\ᵐC". The row for motives that mention `mix` through A\ᵐC is `canonicity-without-marks.md` §8 item 2, which is argued and unread (R12 of `canonicity-without-marks-assembled.md`). So for the kernel without marks, F2 is the reading of R12, and not a separate repair. For the marked kernel, F2 stands as the first reading states it: either PR 2649's label result, or (S-conj) together with Lemma M.
- **F3** (first reading): is not needed. Step 1 uses Λ with a list apex (second reading §1), not naturality along rec maps.
- **L5** (second reading): the unit row and (A1) are now formers (d).
- **G1**, a composite in a middle slot: closed by the second reading's §2, with the first reading's remark. Both readers agree. This is used in clause 5.

### 10.7 Status, and where it can fail

**Status.** Lemma P_𝒞 is argued at argument level, and **unchecked**. Until it is checked, Lemma P is open, and so is G1-b in `canonicity-without-marks-assembled.md`.

**Where a reader should look first:**
1. *The completeness of §10.3's list of critical pairs.* This is the step most like a confluence argument, and the one most likely to hide a missing case.
   - Check especially a (SLOT-coh) head at data that is itself the output of a cut.
   - Check also the combined-form heads, whose data mixes cells between multimaps with input cells.
2. *Clause 6 (ii).* It claims that the row's uniqueness cells, at all levels, are among the rules: LIFT_k for every k at INIT, and the analogues for residuals, lims at shapes and the shape-pair row. If any row has uniqueness only at level 1, the higher coherences of its triangle identities are missing.
3. *RC's relative existence,* used in §10.4's components: a term with given boundary terms and given image. This should be checked against the exact statement of `relative-coherence.md` §7.15.

**If it fails.** If §10.3 has a critical pair whose filler is not a `coh` or a uniqueness cell of a row in 𝒞, then the fragment cannot be closed this way. The obstruction is then a coherence between two rows that the kernel does not state. It would have to be added as a head, or the route falls back to rectification (G1-a). I have found no such pair.

### 10.8 Repairs after the normalization check (2026-12-23) [argued]

*This answers `reviews/lemma-p-normalization-check-2026-12-23.md` (PR 2773). The repairs N1–N7 are adopted as given there. Where this section and §§10.1–10.4 differ, this section governs.*

- **N1 (objects).** ⊗ is formed only between tensors of shapes. 𝒪 is then the closure of the tensors of shapes under residuals by shapes and lims at shapes, taken repeatedly. Every object therefore has tests ending in a tensor of shapes, and normality is defined everywhere.
- **N4 (measure).** Order by the *uncurried dimension*: the dimension of a cell, plus the dimensions of all shapes in its residual output. Then order by the size of the term without its tests.
  - Tests leave the uncurried dimension unchanged, and strictly shrink the residual part of the output.
  - Boundaries lower it.
  - So clause 1, T ↦ ev(T, η), decreases in the second component.
- **N5 (no η-clause).** At a non-tensor output, c(T) is the row's *relative cut* (spec §8.3: (GB-cut_{ρ,n}) for all n, (GB-dcut_{ρ,k}) for all k, LIFT_k, and lim's horn form). It takes the literal boundary c(∂T), with c(test T) as the cell below, and its ε says that its test is c(test T).
  - η is itself a cut at n = 1, so it falls under the same clause.
  - Clause 6 (ii), and the "β against η" kind of §10.3, are no longer needed.
- **N6 (table).** Add to the table of §10.1:
  - INIT at shapes, with its β and LIFT_k cuts at every level;
  - BREP's Λ at (X, f) and at (Π; a⃗), whose normal form is that of `probe-fragment-check-2026-12-23.md` §1 item 3.
- **The evaluation order.** Normalize the arguments first, then evaluate a multimap at generic cells. Then the first kind of §10.3 (β against functoriality) is filled by L alone: interchange of the step ε with c(s), then the functoriality coherence acting on ε. LIFT₁ is not needed for it.
- **N3 (the missing pair: composites in two slots).** Two evaluation orders meet at f ∘ (c, c′).
  - *Filler.* Curry the slots to the right of both. Read f ∘ (1, c′) in the hom out of ⟦θ₁⟧, and split it by the directed form of (SLOT-coh). Both orders are then L-composites over the chain ⊤ → ⟦θ₁⟧ → W with the same image, the Gray product of the two pastings. So `coh` joins them, at every dimension.
  - With slots in between or to the left, first combine the shapes by the cut, as in G1.
- **Fifth kind (a head against evaluation's rebracketing).** A (SLOT-coh) head k at the output of a cut gives a square between composites of slot actions with the same forest.
  - *Filler.* A (SLOT-coh) head one dimension up, over the context with the generic x inserted.
  - In the combined form, input cells are unary nodes, and directed cells stay on the spine.
- **The completed list of critical pairs**, replacing §10.3's table:

  | # | Pair | Filler |
  |---|---|---|
  | 1 | Two row steps at generic arguments, nested or disjoint | `coh` |
  | 2 | A row step against functoriality or interchange in L | `coh` (by the evaluation order) |
  | 3 | Functoriality or interchange against itself, including composites in two slots (N3) | RC, and the chain argument of N3 |
  | 4 | A (SLOT-coh) rebracketing against any of 1–3 (fifth kind) | a (SLOT-coh) head one dimension up |
  | 5 | A map applied to an inverse law: F(c⁻¹ · c) against F(id), found by the script in §10.10 | uniqueness of inverses, (DES) with `coh` |
  | 6 | comp, and (ind) at paths other than refl | §10.9 |

  (CEN) is an entry of 4. κ_n's inverse is built from the rows, so p and the shape-pair row unfold to steps of 1–3 (normalization check §3, "Completeness").
- **N7.** As corrected in §10.1, the target is Lemma P_𝒞(Π). The strictness claims of §§8 and 9.1 are replaced by naturality cells from it.
- **The site.** The site is an ∞-category through the path category of 𝒞-contexts (`probe-fragment.md` §4). This replaces "the ∞-groupoid-enriched category generated by 𝒞" in §10.1.
- **Gap marks.** No former of 𝒞 has the label `mix`. So neither R12 nor Lemma M is used here, and the F2 item of §10.6 is not needed for Lemma P_𝒞.
- **RC's relative existence** (§10.4, components) holds, by normalization check §5: take any term with the right image, and conjugate it by RC's cylinder between the boundaries.

### 10.9 (ind) at paths other than refl (2026-12-23) [argued; replaceable]

*This replaces clause 4′ (N2). It is kept as its own section because the rules for ≡ may be rebuilt as a coherence rule ("Rebuild invertible cells in CaTT style"). If they are, this section is replaced by one case of clause 2, a `coh` of that rule, and nothing else in §10 changes.*

**Setting.** Let T = ind(d; e), with e : a ≡ b, at a cell type u(b, c) ⇒ v(b, c).
- T has boundary u(b, e), v(b, e).
- d has boundary u(a, refl), v(a, refl).

**The clause.**
1. Let w_u := ind(refl; e) : u(a, refl) ≡ u(b, e), and define w_v in the same way. By (ind), T ≅ w_u⁻¹ · d · w_v.
2. Set N(T) := coh[N(w_u)⁻¹, N(d), N(w_v)]. It has the boundary N(u(b, e)), N(v(b, e)), as required.
3. N(w_u) is the `coh` cell between N(u(a, refl)) and N(u(b, e)) that RC gives. They have equal images, because e is `inv` and so has an identity as its image.
4. c(w_u) fills the square with top w_u, bottom N(w_u), and sides c(u(a, refl)) and c(u(b, e)). It is built by recursion on the open term u, in the environment (a, b, e, c(e)):
   - at the variable b, the square is c(e);
   - at a head, apply the head's action to the squares of its arguments;
   - where a and b have different normal forms, joined by κ, a map applied to κ is clause 5.
   - where a redex has its outer former in u and its inner former in a or b (for example ev(b, η) with b = Λt), the square needed is the test of c(e). It exists because c at a residual output is defined by its tests (N5). *(Added after the re-reading, §7 of the normalization check.)*
5. c(T) is the composite of the (ind) cell of step 1 with c(w_u)⁻¹, c(d) and c(w_v), formed by `coh`.

**Other motives (M2).**
- *Multimap type.* Objects do not depend on terms, so the type does not depend on (b, c). So T ≡ d by (ind), with N(T) := N(d), and c(T) is that (ind) cell followed by c(d).
- *Path type.* As for a cell type, with paths in place of cells. The normal forms of the paths w_u and w_v are given by M1 (§10.11).

**Termination.** The recursion in step 4 is on u, not on T, so it terminates, although w_u has the same dimension as T. This is the usual fundamental lemma, with squares in place of values, and it means c is defined on open terms in an environment of normalized cylinders.

**Atom case.** The (ind) cell of step 1 is itself a step cell. Its comparison is clause 6 (i), since the clause fires it at T.

**The case the script isolates** (§10.10, pairs ind-fun × des) is transport along e⁻¹ · e. It is joined to transport along refl by steps 1–5 applied to the composite path, together with uniqueness of inverses. So it needs (ind) and nothing else. If ≡ is rebuilt as a coherence rule, this becomes a `coh`.

### 10.10 Machine test of the list of critical pairs (2026-12-23)

`scripts/lemma-p/critical_pairs.py` models the fragment's steps as a first-order rewrite system of 45 rules:
- the β-steps of the rows (residual, lim, pair, shape-pair, unit);
- (CEN) and κ_n;
- the (DES) inverse laws, with the inverses of identities, composites and inverses;
- comp of (ind), and transport along composites;
- the (SLOT-coh) head at generic data;
- functoriality of every map (cut, ev, slot action, p, multimap application, substitution) on composites, identities and inverses;
- L's unit laws.

It computes every overlap of two rules by unification at every non-variable position. It then normalizes both sides of each, and classifies the pair as:
- **join**: same normal form;
- **interchange**: different normal forms with the same multiset of composite pieces, which L's `coh` joins as the same pasting;
- **open**: neither.

**Result (run of 2026-12-23):** 131 critical pairs, of which 115 join, 12 are interchanges and 4 are open.
- *Interchanges (12).* p, or a multimap, at composites or inverses in two slots at once. This is **N3**, which §10.3 missed, and which the reviewer found by hand. The script finds it independently.
- *Open (2): associativity.* comp(inv(A · B), A · B) against the rule for the inverse of a composite. They join modulo associativity, which the script treats as a binary symbol. Filler: `coh`.
- *Open (2): (ind) along c⁻¹ · c and c · c⁻¹.* Transport there and back, against transport along id. This is the (ind) case of §10.9, row 6 of the completed list.
- *Found while writing the rules.* Three rules had to be added for the system to close:
  - the cut at a generic *tensor* cell, cutap(H, g) → happ(H, gen, gen): the pair row's β against the shape-pair row's β (§9.5);
  - functoriality on inverses, F(c⁻¹) → F(c)⁻¹: row 5 of the completed list, which neither §10.3 nor the check lists;
  - the inverse of an identity.

  The first is covered by §9.5's cut case. The second is new: its filler is uniqueness of inverses ((DES) with `coh`), already in 𝒞 by `probe-fragment.md` item 3.

**What the script covers:** every first-order overlap of the listed steps, including overlaps between rows, and whether each one closes by rewriting.

**What it does not cover:**
1. *Comparisons between comparisons.* Two rewrite paths that join give two composites of step cells. The script does not check that the 2-cell between them, and the cells above that, are fillers of the stated kinds. That is the content of discreteness at higher dimensions. The argument for it is §10.4: fillers come from RC once both sides are normal.
2. *The η- and relative-cut steps.* Their sources are fixed by type, not by shape (N5), so they are not rewrite rules here.
3. *Types and boundaries.* The model is untyped. A typed overlap may fail to exist where the untyped one exists, which makes the list conservative. But a typed overlap that the first-order model cannot express would be missed. Examples: binders, the residual's direction, and the slot index of a head.
4. *Direction in the Gray tensor.* The "interchange" test compares multisets of pieces. So it treats two pastings with the same pieces as the same. In the lax Gray tensor this is right only when both orders type. N3's chain argument is what justifies it, not the script.
5. *The fifth kind.* Heads are modelled by one rule at generic data, so a head against rebracketing is not exercised.

**Conclusion.** Within these limits, the script confirms the completed list of §10.8. It finds N3 and the (ind) pair, and it adds row 5, which is filled by a cell that is already in 𝒞. It found no overlap whose filler lies outside 𝒞.

### 10.11 Inverses and paths as terms (M1) [argued]

*From §7 of `reviews/lemma-p-normalization-check-2026-12-23.md`. These clauses supplement clause 4, which treats an inverse only when it is composed with its cell.*

- **T = c⁻¹ alone,** with c : S ≅ S′.
  - N(T) is the `coh` cell from N(S′) to N(S) that RC gives.
  - c(T): take the square c(c), whose top is c and whose bottom is κ := N(c). Compose it with c⁻¹ and κ⁻¹, and use the inverse laws (row 5 of §10.8's list, the (DES) inverse laws, `coh`). The result is a square with top c⁻¹ and bottom κ⁻¹. Then κ⁻¹ is joined to N(T) by RC, since both are `coh` cells with the same boundary and image.
- **A path q : a ≡ b.**
  - N(q) := path(κ; coh), where κ is the `coh` cell from N(a) to N(b).
  - |q| is an `inv` cell, so it has its square to κ by the clauses for cells.
  - path° turns that square into a square of paths. This is saturation, Lemma 1 of `canonicity-without-marks.md`.
  - |path(t; w)| ≡ t is a step, and clause 4 fires it.
- **(ind) at path types** uses these normal forms (§10.9, M2).

**Status of Lemma P_𝒞 after the re-reading.** "Find unbiased rules for the kernel" finds no gap apart from M1 and M2, which are now written in. Lemma P_𝒞 is still not recorded as checked: N2 and N3 are that reader's own arguments. An independent reading of §10.9, of rows 3–5 of §10.8's list, and of M1 and M2 is under way by "Prove the whole kernel sound".

### 10.12 Final write-in after the second reading (2026-12-23) [argued; Q1–Q4 adopted]

*This section answers `reviews/lemma-p-normalization-second-reading-2026-12-23.md` (PRs 2798, 2808). Its Q1–Q4 are adopted as given there. Where this section and §§10.1–10.11 differ, this section governs.*

**Lemma OTS (the open-term square).** Let u(x⃗) be an open 𝒞-term, and let (e_i, c(e_i)) be a list of normalized cylinders, with e_i : a_i ≅ b_i. Then there is a 𝒞-square with:
- top u(e⃗);
- sides c(u(a⃗)) and c(u(b⃗));
- a normal cell as its bottom.

*Proof, by recursion on u.*
- *At a variable x_i:* the square is c(e_i).
- *At a head F,* including a step cell used as a head: apply F's action on squares to the squares of its arguments. That action is (CYL-ind) at the motive F(x), which is item 8 of `probe-fragment.md`. The bottom F(bottoms) is then normalized by clause 5. This is a term of the same uncurried dimension and residual depth, but of smaller size without tests, so the measure below covers it.
- *At a redex whose outer former is in u and whose inner former is in some a_i or b_i:* use the test of c(e_i). It exists by N5.

The recursion is on u and never calls clause 4′ or §10.9 on the w-cylinders. So it does not loop: second reading §1 (a).

**The measure (Q4, replacing N4 in §10.8).** Order terms by:
1. the uncurried dimension;
2. then the residual depth of the output;
3. then the size without tests.

**Clause 1, by pushing the test into the head (Q4).** Clause 1 never renormalizes T. Its test is pushed into T's head:
- Λt goes to t, by β;
- coh[σ] goes to the tests of the σ's;
- a cut ĥ(g) into a residual goes to the uncurried cut's β at (g, η), a step of row (c);
- a leg goes to lim's β;
- κ_n goes to (CEN)'s β.

Each of these lowers the residual depth, or keeps it and lowers the size without tests.

**Clause precedence (second reading §1 (b)).** Clause 1 fires before every other clause. So the conjugation of §10.9 is formed only at tensor outputs, where it is normal.

**Closed 𝒪-contexts are dropped.** §10.1 allowed terms over closed 𝒪-contexts. A variable x of residual type would have the test ev(x, η), which is not normal. Only the probe contexts P_θ⃗ and the contexts (Π; a⃗) of Lemma P_𝒞(Π) remain, and N7's route uses no others.

**Q1 (nested steps).** Let ε be a row's step at a non-generic argument a that is not a composite, as in ε[a] with a = ev(Λt, η). The atom ε[a] is compared with ε[N(a)] along c(a) by Lemma OTS applied to ε[x], in the environment (a, N(a), c(a)). It is not filled by `coh`. In row 1 of §10.8's list, read: "nested steps: Lemma OTS; disjoint steps: `coh`".

**Q2 (comp as an atom).** §10.9 has no refl sub-case. So comp is not fired at ind(d; refl), and comp as an atom needs a square.
- *Filler.* comp at J's motive gives J[refl] ≅ the unit `coh`. comp at w_u's motive gives w_u[refl] ≅ refl, so N(w_u) = id. What remains is `coh`'s unit law.
- This is part of row 6 of §10.8's list, and is as replaceable as §10.9.

**Q3 (the maps of clause 5).** Besides the cut, ev, legs and the slot action, clause 5 covers every former with a cell argument:
- p, where N3 applies too;
- the (DES) destructors;
- the shape-pair row's maps;
- ind at its argument d, that is, ind(coh[τ]; e).

Each has its functoriality-on-composites cell, which is a `coh` by §9.5's argument. Each first-kind pair (β against functoriality) is filled by the row's level-1 uniqueness cell. The exception is ind, which has no row: its pair is filled by Lemma OTS.

**N3, restated (second reading §2).** The two orders of evaluating f ∘ (c, c′), or p(c, c′), are compared as follows:
1. transport both composites along κ_n and the shape-pair row (j) to cells over the strong Steiner context Steiner(θ₁ ⊗ θ₂);
2. join them there by RC, since their images are the one cell c ⊗ c′ of the strict Gray tensor;
3. transport back.

The transport cells are rows (g) and (j), so the composite stays in 𝒞. With slots between or to the left, first combine them by the cut (G1). The "chain ⊤ → ⟦θ₁⟧ → W" of §10.8 is replaced by this.

**M1 and M2** are in §§10.11 and 10.9, read and accepted by the second reader (§6 there).

**The machine test, extended (Q3).** The script now also has these rules:
- functoriality, identities and inverses for the (DES) destructors and the shape-pair maps;
- ind at its d argument.

Run of 2026-12-23: 56 rules, 170 critical pairs. Of these, 154 join, 12 are interchanges, and 4 are open, the same 4 as in §10.10 (associativity, twice; transport along c⁻¹ · c and c · c⁻¹, the §10.9 case).
- Before the rule ind(c⁻¹; e) → ind(c; e)⁻¹ was added, it found 2 more: ind at d applied to an inverse law. This is row 5 for ind, filled by uniqueness of inverses through Lemma OTS.
- The output is in `scripts/lemma-p/critical_pairs.out`.

**Status.** Every part of §10 has been read by someone other than its author. Q1–Q4 are written in here. The second reader says that a re-reading of clause 1 and the measure is enough. **Lemma P_𝒞 holds at argument level, pending that re-reading** by "Find unbiased rules for the kernel". This is for the kernel without marks, with the present rules for ≡ (§10.9, Q2 and M1 are the parts that change if ≡ is rebuilt as a coherence rule).

### 10.13 The order of recursion: Lemma OTS as the definition of c (2026-12-23) [argued]

*This section answers §8 of `reviews/lemma-p-normalization-check-2026-12-23.md` (PR 2826). The repair is that reader's own, and it is adopted as given. It replaces the measure of §§10.8 and 10.12, which fails in two cases:*
- *ev(a, g), with g a face and a into a residual: "arguments first" calls N on a, which has larger uncurried dimension;*
- *ind(d; e), with e of higher dimension than the term.*

*The clauses, the critical pairs and their fillers (§§10.8–10.12) stay as they are. Only the order of recursion changes.*

**Normalized cylinders, by recursion on the object.**
- At a tensor of shapes, a normalized cylinder is an `inv` 𝒞-cylinder from a term to a normal cell, as in §10.2.
- At a residual W/⟦θ⟧ or ⟦θ⟧\W, or at a lim, it is the family of normalized cylinders of its tests: at every generic cell, at every face, and at every leg. Each of these is at an object of smaller residual or lim depth.

**Definition (the square of an open term).** For an open 𝒞-term u and an environment ρ that gives each free variable a normalized cylinder, define ⟦u⟧ρ, a normalized cylinder at u's output object, by recursion on the syntax of u. The indices of coherences are part of that syntax.
- *Variable:* ⟦x⟧ρ := ρ(x).
- *Λt:* the family, over the generic cells and faces θ of the residual's shape, of ⟦t⟧(ρ, x ↦ the identity cylinder at θ).
- *ev(S, a):* application, meaning the test of ⟦S⟧ρ at ⟦a⟧ρ. For a at a face or a generic cell, this is a member of the family. Otherwise it is the family composed with ⟦a⟧ρ by clause 5. So ev(a, g) at a face is a lookup, not a call on a, and the first failing case disappears.
- *coh_{Δ,A}[σ]:* `coh`'s action (clause 2) on the cylinders ⟦σ_v⟧ρ. The boundary of the result is A's terms evaluated in the environment given by σ. These terms are parts of the index, so the recursion decreases, and the boundary agrees literally with the square of the substituted boundary, because evaluation is compositional.
- *A composite argument coh[g⃗] of a body:* the body is evaluated once at each g_i, each time on the same smaller body.
- *A row step, a head, or (DES):* the clauses of §§10.2 and 10.12, applied to the cylinders of the arguments. They fire the step at the normalized arguments, with the critical-pair fillers of §10.8's list, and Lemma OTS's own head case (§10.12).
- *ind(d; e):* §10.9 with M2. Its argument e is a proper subterm whatever its dimension, so the second failing case disappears.
- *Other heads under clause 1 (§8 of the check).* At a non-tensor output, clause 1 now also pushes the test into:
  - ev(S, g), into the head of S;
  - a slot action, as the uncurried action at (·, η);
  - ind(d; e), which goes to ind(test of d; e), joined by (ind);
  - a lim-tuple, by its component;
  - a (DES) inverse, as the inverse of the test.

  Under the present definition these are the cases Λ and ev above, read at each head.

Put **c(T) := ⟦T⟧∅** and N(T) := its bottom. Then T is closed, and normal cells are fixed by the definition. This is the usual proof by computability (reducibility): the square is defined for every open term in every environment of normalized cylinders, by structural recursion, and no measure is needed.

**What the earlier sections now mean.**
- Lemma OTS (§10.12) is no longer a lemma proved after c. It is this definition.
- Clause 1 is the Λ and ev cases, at the object recursion.
- The measure of §§10.8 and 10.12 is withdrawn.
- §10.4's proof of homotopy discreteness and components is unchanged: it only uses that c(T) is an `inv` 𝒞-cylinder to a normal cell with literal boundaries.

**Status.** Lemma P_𝒞 is argued at argument level, and the normalization check (§8 there) knows of no remaining gap. The order of recursion is that reader's own argument, so **one more reading of §10.13 by someone else is needed** before Lemma P_𝒞 is recorded as checked.

If the coherence rule for ≡ of "Rebuild invertible cells in CaTT style" is adopted, `canonicity-one-coherence-rule.md` §4 lists what changes here: §10.11 and most of §10.9 go, and this definition stays.

### 10.14 Three points from the reading of §10.13 (2026-12-23) [argued; read]

*This section answers `reviews/lemma-p-ots-recursion-reading-2026-12-23.md` (PR 2850, by "Prove the whole kernel sound"). L1–L3 are adopted as given there. Where they differ, they govern §10.13.*

**L1 (boundary and substitution lemma, in the same induction).** The definition of §10.13 is stated together with the following lemma, and both are proved by one induction on u, for every case. The `coh` case at a later term uses the lemma at the earlier ones.

> ∂⟦u⟧ρ = ⟦∂u⟧ρ  and  ⟦u[σ]⟧ρ = ⟦u⟧(⟦σ⟧ρ),  literally.

For this, every clause is a function of the **environment's cylinders**, never of the syntax of the arguments. The ev clause of §10.13 is corrected to dispatch on the cylinder ⟦a⟧ρ:
- *If ⟦a⟧ρ is the identity cylinder at a generic cell or a face,* ⟦ev(S, a)⟧ρ is the member of the family ⟦S⟧ρ there (a lookup).
- *Otherwise,* it is ev(S, −)'s action on the cylinder ⟦a⟧ρ. Today that action is a 𝒞-cell by (CYL-ind); under the coherence rule it is a `coh`. It is followed by the family at N(a), and by clause 5.

With this, u = ev(S, x) at ρ(x) = id_g and u[x := g] both give the lookup, literally. The fillers of critical pairs are relative uniqueness cells or relative `coh` cells, chosen at the given boundary cylinders, so they are literal on boundaries too. L1 then follows by induction on u.

**L2 (families, and where they are assembled).**
1. *Families are assembled only at the top.* For a closed T at a non-tensor output, c(T) is the row's relative cut (N5) of the family ⟦T⟧∅, at the literal boundary. Inside the recursion, families stay families. This is what makes "ev at a face is a lookup" literal rather than true up to the cut's ε. §10.4 uses only the assembled c(T), which is a single `inv` 𝒞-cylinder, so §10.4 is unchanged.
2. *coh at a non-tensor output* acts on families componentwise, through ev's functoriality on `coh`, which is a clause-5 step. It belongs in the list of heads under clause 1 in §10.13. The first check's §1 and N4 had it.

**L3 (multimap terms).** Cuts ĥ, slot actions and multimap application take terms of multimap type, whose outputs are not cells of an 𝒪-object. A multimap term f : (⟦θ⃗⟧ ▸ X) is therefore evaluated as a function on environments for its inputs. This is the Λ case with several inputs.
- In a probe context the only variables are generic cells of shapes. So every multimap term there is built from formers, and the function is given by the recursion.
- ⟦ĥ(a⃗)⟧ρ is the cut's step at the normalized arguments, followed by h's body at ⟦a⃗⟧ρ. That call is structural on h.

**Status of Lemma P_𝒞.** With L1–L3, the reader of §10.13 knows of no gap. Every part of §10 has now been read by a thread other than its author:
- §§10.1–10.4 and the repairs N1–N7, by the normalization check (PRs 2773, 2791, 2797, 2826);
- N2, N3, rows 3–5, M1 and M2, by the second reading (PRs 2798, 2808);
- §10.13, the order of recursion, with these three points, by PR 2850.

**Lemma P_𝒞, and with it Lemma P_𝒞(Π) (`probe-fragment.md` §5, read in `reviews/probe-fragment-check-2026-12-23.md`), is checked at argument level.** This is for the present kernel without marks, with its rules for ≡ (refl, (path), (ind), comp). §10.9, Q2 and §10.11 are the parts tied to those rules. Under the coherence rule with (coh-β), they become coherence cases (`canonicity-new-kernel-assembled.md` §2.3).
