# Conservativity of the semistrict surface for 𝒦, reduced to one coherence statement

*SUB is no longer a rule (spec PR 2294, kernel K_A). This note's uses of SUB are a record of the kernel of its time; the replacements are in `groupoid-core.md` §1.30 and `kernel-soundness.md` §50.*

*Thread "Settle what the surface may identify" (SID), 2026-12-22. Ledger S66(c). Status: **sketch; first version checked and refuted as stated (box below); rewritten 2026-12-22 after the check, the rewrite is unchecked**. Builds on `r222-full-kernel.md` §§3.5, 4.2, 4.3, 4.8, 4.9 and on the spec after PRs 1650, 1731 and 1763 (η, naturality in W and the (cone) cells for Φ ≠ X_i are derived; the Fib data are half-adjoint; DESC's datum over v is one boundary identification).*

> **Checked 2026-12-22 (`reviews/conservativity-reduction-check-2026-12-22.md`): (GC) and Proposition L are false as stated, so Theorem R says nothing as it stands. Conservativity is not refuted.**
> - *(GC)* fails over (X, C, f : X → C, α : 1_f → 1_f): the self-braiding ℓ of α (`r222-full-kernel.md` §4.6) and the identity are parallel in 𝒞(u, u) and are not joined. With an `inv` α, the unary composite of α and the identity already do.
> - *Proposition L* fails for the word α ; α. Its steps 1–2 fail for (α ▹ 1_f) ; (1_f ◃ β) ≈ α ; β, even for cylinders that come from ≈-steps.
> - *Theorem R* needs only a chosen contractible family 𝒮 ⊆ 𝒞 closed under the constructions used, (GC\*) of the check's §4. For the labels L* this is condition 3 of `r222-full-kernel.md` §4.5 on pure terms, which is open.
> - *§2's list* lacks contexts whose boundary terms contain heads, bodies, computed shapes, and changes of the model argument σ.
> - *U1 and U2* hold for homwise strong Steiner Θ, by ELid (§5 of the check). This replaces the corollary of §3.

## 1. The theorem, restated with a chosen family

Write T for CaTT_G with marks, (DES) and the kernel's formers 𝒦, and T_≈ for T with conversion along ≈ (A, U, D₀ and clause (ii), closed under all formers, bodies and context parameters).

**(GC\*) (the check's §4).** For all ≈-related pure u, u′ over each finite context Θ, there is a set 𝒮(u, u′) of `inv` cylinders from u to u′ built from coherences, with the following properties.
- It is non-empty and contractible in every dimension.
- It contains the reflexivities.
- It is closed under composition, inverses and substitution, and under the naturality cells of coherences at cylinders in 𝒮.
Θ may have `inv`-marked variables. The candidate is the set of cells with identity label for L* (`r222-full-kernel.md` §4.6), for which (GC\*) is condition 3 of §4.5 on pure terms. Two natural choices fail: "identity 𝔉-image" contains ℓ, and "≈ 1" misses d(a) → d(b).

**Theorem R (conditional, sketch).** If (GC\*) holds, the abstraction step (A) of §3 holds, and 𝒮 is closed under the computed shapes (row C of §2; T1 of the second check), then T_≈ is conservative over T for 𝒦, in every finite context and degree.

*Proof outline.* Induct on T_≈-derivations. Translate each judgment into a T-judgment with comparison cylinders, taken in 𝒮 or built from 𝒮 by actions and lifts, from each raw expression to its translation. The cases:
- pure steps: R222;
- congruence inside a former: its coherent action. That is DES and FULL/SUB by lifts; BREP at θ or the body by §3.5; at Θ by §4.8; at Δ by §3.6 (general Φ, PR 1777); at the model argument σ by the cone cells (D below); DESC at γ and Γ by §4.9;
- chosen cells (lifts, (cone_Φ), half-adjoint data): unique up to derivable cells, by r6 (b);
- conversion: transport along a comparison;
- mark premises: a translated `inv` cell carries evidence by conjugation. The kernel's (DES) accepts linv(e) (spec), so evidence suffices.

When one expression is reached along two routes, the two comparisons must be joined, and so must the joins. §2 lists every place where this happens. Each reduces to (GC\*) in some context, after step (A). ∎ (sketch)

## 2. Where (GC\*) is used

| | Place | Context in which it is needed |
|---|---|---|
| U1 | §4.8: the choice of weak identity σ : Θ ⇝ Θ′ | BREP's diagram context Θ′ |
| U2 | §4.9: the choice of σ : Γ ⇝ Γ′ | DESC's index context Γ′ |
| U3 | Conversion: a raw type reached along two chains of ≈ steps | the ambient context, after (A) |
| U4 | Congruence: two cylinders on the same arguments, compared through an action's (C4) | the ambient context, after (A) |
| U5 | Changes of Δ: cylinders on the boundary terms of Δ | Δ, with its sorts as variables, through step (A), since Δ's entries mention fixed objects (T2) |
| **A** | Ambient contexts whose boundary terms contain heads (for instance a variable of type rec_σ ; g → k) | §3 |
| **B** | Bodies: Λ's body over Γ, Δ; FULL's over Γ, x; FULL's premise over Γ, w | the extended context, after (A) |
| **C** | Computed shapes: at Θ ≈ Θ′ the leg types change from P(u) to P(u′), which are pure but not ≈-related | P applied to a join Ξ over Θ. Needed: P(Ξ) ∈ 𝒮 for P's image, i.e. 𝒮 closed under P. The same for Tr_n and for the terms of Desc^μ on Q ⊗ D¹ |
| **D** | The model argument: π_σ, β_σ, cone_h at σ ≈ σ′ | the action is cone_m for the strong morphism m given by the cylinder. Coherence comes from the derived composite law. No (GC\*) beyond U4 |

## 3. Step (A): abstracting heads

Let Γ be an ambient context whose boundary terms contain head subterms. Form Γ⁺ as follows.
1. Replace each head subterm h[σ] that occurs in a boundary term, outermost first, by a fresh variable v_{h[σ]} of the translated type.
2. For each pair h[σ] ≈ h[σ′] that the derivation uses, add the action cylinder h̃[C] : v_{h[σ]} ⇝ v_{h[σ′]} as `inv`-marked cylinder variables, where C ∈ 𝒮 is the comparison of the arguments.

Then a loop in Γ that mixes coherences and action cells becomes a loop of pure terms over Γ⁺, whose variables include the action cells. Two action cells between the same two variables arise from two comparisons C, C′ of the arguments. They are joined by h̃ applied to the join of C and C′ in 𝒮, by (C4). Composites of action cells are joined to the action at the composite by (C3).

**Claim (A), sketch.** If 𝒮 exists over Γ⁺ for every such Γ, then every pair of U3, U4 and B over Γ is joined. The step that needs care is (DES): its action is a composite of lifts and not one cell. It enters Γ⁺ as that composite, and the composite is in 𝒮 because 𝒮 is closed under composition and contains the cells that (DES) produces. Here one uses that a lift with its comparison is unique (r6 (b)), so any two choices are joined by cells that can be added to 𝒮. The order of the reductions is the one in `r222-further-steps-check-2026-12-22.md` §2. *Not written out:* that adding the action cylinders as `inv` variables keeps (GC\*) available. Γ⁺ has `inv` variables, which is exactly where the check's counterexample 2 (d(α)) shows that the unrestricted family fails.

## 4. Where (GC\*) is known

- **Linearisable words, step-generated comparisons (sketch).** Let w = σ_w(w̄), with w̄ well typed over a pasting context Δ_w (the earlier "Proposition L", corrected). The comparisons generated by A, U and D₀ steps at positions of w are σ_w-instances of steps of w̄, because every identity written in w at a position of the redex is also written in w̄ (not merely the image under σ_w of a variable) (T3). Over Δ_w any two parallel cells with identity image are joined by a coherence. So the step-generated family is contractible. The check's example (α ▹ 1_f) ; (1_f ◃ β) is **not** linearisable: the shared boundary would force b ; 1 = 1 ; c. α ; α is linearisable, and its step family is trivial, since there are no redexes. ℓ is not step-generated.
- **Homwise strong Steiner Θ (the check's §5).** For Θ that passes the HSS test, ELid(Θ) joins any two cells of 𝒞(u, u′) with equal image, in every dimension (Theorem HSS, `unified-engine.md`). So 𝒮 := 𝒞 works there. This covers U1 and U2 for spans, squares, simplices and their composites. **The HSS test forces an acyclic endpoint graph**, so Θ may have no loop f : x → x, and no cell on identities.

## 5. A smaller surface that could be proved outright

**Definition (S♭).** Allow conversion along ≈ only in judgments whose ambient context Γ⁺ (after (A)), whose bodies (B), and whose BREP and DESC context parameters (U1, U2, U5) are all homwise strong Steiner.

**Conservativity of S♭ (route).** Use Theorem R with 𝒮 := 𝒞, which is legitimate there by §4's second item. That leaves (A) restricted to HSS contexts, and C, for which P of an HSS context's join is a join on the cone shape. Cone shapes over HSS Θ are homwise strong Steiner (§3.4 of r222 for pasting Θ; to extend). So S♭ is provable *if* adding action cylinders keeps the HSS property, which has to be checked. I have not shown it.

**What a user loses (examples).**
1. *Any endomorphism with structure.* A monoid object has μ : M × M → M and a unit cell λ : μ ∘ (η × 1) ⇒ 1_M. After (A), μ ∘ (η × 1) is a loop on M, so Γ⁺ has a cyclic endpoint graph and is not HSS. So no rebracketing is automatic in any proof about monoids, monads (μ : TT ⇒ T on T : x → x), comonads or endo-adjunctions.
2. *Eckmann–Hilton and all scalar reasoning.* Contexts with α : 1_x → 1_x are excluded. These are exactly where the braiding ℓ lives, so this loss is forced for any provable surface that uses HSS.
3. *Fixed points and recursion.* rec into X with s : X → X, as for ℕ, gives a loop X → X.
4. *Still covered:* diagrams on acyclic shapes, cones and limits over them, descent over acyclic index contexts, the pasting-context work in the vignettes, and products and pullbacks of non-endo maps.

**Assessment.** S♭ is safe, and it can plausibly be proved with known tools. But item 1 rules out the algebraic structures that motivate semistrictness in the first place: monads, monoids and rewriting with endomorphisms. A user would notice at once, because ≈ would fail exactly when they write μ ∘ (μ × 1). So S♭ is worth proving as a floor, not as the surface. A larger provable surface needs (GC\*) on contexts with 1-cell loops but no scalars. The check notes that dimension-1 loops are harmless ("homs discrete up to equivalence"). The natural next class is contexts whose cells of dimension ≥ 2 have no identity in their boundaries, with loops allowed. HSS's acyclicity is a convenience of its proof there, not an obstruction. Whether Theorem HSS's proof extends to that class is the next question.

> **Superseded as a route to a conversion surface (2026-12-22, §7).** Two independent readings (`reviews/conservativity-reduction-5second-5third-fresh-reading-2026-12-22.md`, PR 1836; `reviews/conservativity-restricted-relation-check-2026-12-22.md`, PRs 1837, 1839) found F1–F5, and the second showed that once the surface has conversion, ≈ᵣ on words is the full ≈ (Proposition 7.1). So no repair of (S) alone excludes the scalar case. Lemmas T, U and CR stay true (brute-forced over 8490 prefixes, PR 1836) and are reused in §7.3. The sections below are kept as the record.

## 5′. Restricting the relation instead of the contexts (2026-12-22) [argued, unchecked]

> **Checked 2026-12-22 (`reviews/conservativity-restricted-relation-check-2026-12-22.md`): the route of §§5′–5‴ does not avoid (GC\*). Conservativity of ≈ᵣ is open, not refuted.**
> - *V1.* With (S), α ; β ≈ᵣ (α ▹ 1_f) ; (1_f ◃ β): both substitutions are well typed and agree pointwise, with z ↦ 1_f and z ↦ 1_f ; 1_f. On words, ≈ᵣ = ≈. So the case that §5′ calls excluded is included.
> - *V2.* The two sides move z by ρ and by λ. The loop at z is not contracted by the context J of §5‴ Step 3.
> - *V3, V4.* Lifted steps have no common pasting context in general (δ ; (δ ▹ T)), and (ii-P) creates and deletes coherence atoms.
> - *Floor:* contexts in which no cell of dimension ≥ 2 has an identity in its boundary, with 1-dimensional loops allowed (§4 of the check, a plan).

*At the coordinator's suggestion: keep every context, but let ≈ rewrite only whole words, by instances of rewrites typed over a pasting context, with no congruence through the arguments of a coherence.*

**Definition (≈ᵣ).** ≈ᵣ is the least equivalence relation, closed under congruence for arrow types, heads and binders (bodies and parameters included), but **not** for the arguments of a coherence, that contains:
- (P) w̄[τ] ≈ᵣ w̄′[τ], for every pasting context Δ, every pair of words w̄ ≈ w̄′ over Δ that are related by A, U and D₀ steps **through words typed over Δ**, and every substitution τ into the ambient context, with arbitrary terms as values;
- (ii-P) coh_{Δ, w̄ → w̄′}[τ] ≈ᵣ 1_{w̄[τ]} for the same data;
- **(S) congruence inside words** (added after the second check, E1): w̄[τ] ≈ᵣ w̄[τ′] for every word w̄ over a pasting context Δ and substitutions τ, τ′ into the ambient context that agree up to ≈ᵣ pointwise, including at the boundary variables. *Why it is needed:* composition and whiskering are coherences, so without (S), h[σ] ≈ᵣ h[σ′] would not give h[σ] ; g ≈ᵣ h[σ′] ; g, and heads almost always sit inside words. *Why it does not readmit the excluded case:* (α ▹ 1_f) ; (1_f ◃ β) ≈ α ; β would need one boundary variable of Δ with two values. The comparison of an (S) step is the naturality cell of w̄ over Cyl(Δ) at the pointwise cylinders.

A word over Δ is built from Δ's variables, identities, composition and whiskering. Its rewrites may act at any position inside it, so inner rebracketing such as f ; ((g ; h) ; k) ≈ᵣ f ; (g ; (h ; k)) is one instance of (P). Recognising the *presentation* of a step is decidable: linearise the occurrences of the word as distinct variables and type-check over the pasting scheme. Checking w̄ ≈ w̄′ over Δ needs normal forms for A, U and D₀, whose confluence is checked only up to size 7 (D1). Deciding ≈ᵣ itself needs Lemma CR together with that confluence.

**Comparisons.** Each (P)-step carries the σ-instance of the comparison over Δ. Over Δ, any two parallel cells built from these comparisons have identity 𝔉-image and use every variable, so the coherence rule joins them, in every dimension. That is §4's first item, which needs no linearisability of the ambient word, because the step is given together with its pasting presentation.

**Which cases break, exactly.** A step fails to be an instance of (P) exactly when the composability of the redex inside the surrounding word uses a coincidence of non-variable boundary terms that the pasting scheme cannot have:
- *Excluded:* (α ▹ 1_f) ; (1_f ◃ β) ≈ α ; β for α, β : 1_f → 1_f. The scheme would need t(ā) ; 1 = 1 ; s(b̄) over Δ, which forces identities into the boundary of ā (the check's §2). The two U steps can only happen inside the composite, and the intermediate α ; (1_f ◃ β) is not typed. More generally, a unit step is excluded when the identity it deletes is what makes two neighbouring factors composable, which needs cells whose boundary contains an identity, so dimension ≥ 2 on identities.
- *Not a problem:* α ; α itself. It has no redex, so ≈ᵣ never moves it. The check's failure of Proposition L on α ; α used ℓ conjugated by unit coherences, which is not a step-generated comparison. ℓ is never produced, since steps keep the order of top-dimensional occurrences along each cut (the check's §4).
- *Answer to "is it enough to stop unit steps from acting on identity boundaries of 2-cells and above?"* That is the right picture, but the decidable criterion is (P) itself. A unit step on such a boundary is still allowed when it is an instance of (P), for instance 1_x ∗₀ α ≈ᵣ α on its own. It is excluded only when the surrounding composite's typing needs the identity.

**What the user keeps.**
- Every rebracketing of composites of arbitrary terms (heads, coherences, variables), at any depth inside a word, in any context. Loops are fine: (f ; f) ; f ≈ᵣ f ; (f ; f) for f : x → x is an instance of the 3-chain.
- Unit laws 1 ∗ₖ x ≈ᵣ x and whisker distribution, whenever they are instances of (P). That is every case without the identity-boundary coincidence above.
- Congruence inside heads and binders. So monoids, monads (μ : TT ⇒ T and its rebracketings), comonads and recursion into s : X → X all keep their semistrict rebracketing.

**What the user loses (examples they would notice).**
1. *≈ inside the arguments of explicit coherence cells.* An associator applied to (f ; 1, g, h) is not ≈ᵣ to the associator at (f, g, h). The user writes the comparison cell, or rewrites before applying the coherence.
2. *Unit steps that make composability work through identity boundaries.* The (α ▹ 1_f) ; (1_f ◃ β) family: scalar reasoning, as in Eckmann–Hilton manipulations of 2-loops. Here the user must insert the unitor cylinders by hand.
3. Clause (ii) only in its instance form, which is no loss in practice, since every coherence has a pasting context.

**Conservativity of ≈ᵣ: route and what it needs.** Theorem R, with 𝒮 the step-generated comparisons, needs the following.
- **Lemma CR (common refinement).** Two (P)-presentations w̄₁[τ₁] = w̄₂[τ₂] of one word have a common refinement over a pasting context, compatibly with their comparisons. *Idea:* refine each presentation by replacing each top variable a of Δ_i by the pasting scheme of τ_i(a) when that is a word, glued along the boundary variables of Δ_i. The variables mapped to identities stay variables, so the scalar coincidence never has to be linearised. Then take the coarsest common refinement of the two. Not proved. This is the one new lemma.
- Step (A) of §3, with action cylinders as `inv` variables. Under ≈ᵣ the loops it must kill are step-generated, which avoids the check's counterexample 2, since d(α) is not a step.
- C (computed shapes). P applied to an instance of a comparison over Δ is an instance over Cone(Δ; c), which is homwise strong Steiner for pasting Δ. So ELid joins there.

If Lemma CR holds, ≈ᵣ is conservative by Theorem R, without (GC\*) in general. So this is a provable surface that keeps the algebra.

## 5″. Lemma CR and step (A) for ≈ᵣ (2026-12-22) [argued, unchecked]

Throughout, w is a word over the ambient Γ, read as a tree: its internal nodes are compositions ∗ₖ, whiskerings and identities, and its leaves are *atoms*, the maximal subterms that are none of these. A **presentation** of w is (Δ, w̄, τ) with Δ pasting, w̄ a word over Δ and w̄[τ] = w. The nodes of w̄ form a **prefix** P of w's tree: a set of nodes closed under ancestors. Each leaf of w̄ is a variable of Δ, sent by τ to the subtree below it.

**Lemma T (typability of a prefix).** A prefix P underlies a presentation iff at every composition node of P the two boundary prefixes agree. These are the prefixes of the shared boundary term that the two children induce, each computed leaf by leaf from P. The presentation is then unique up to renaming: take a fresh variable for each leaf, with boundary variables glued along the agreed boundary prefixes. The result is a pasting context, since it is a composite of disks along matching boundaries.
*Proof of the converse (2026-12-22).* Pasting contexts are Finster–Mimram's (`spec/01-core-syntax.md` §1), so they are Batanin trees, and the k-source and k-target of a tree are the same tree, its truncation at height k. Prove by induction on the node n of P that P below n gives a pasting context Δₙ. Also prove that the term at n, as a word over Δₙ, is *full*: it uses every variable, and its j-boundaries are full words over ∂^±_j Δₙ.
- *Leaf.* Δₙ is a disk, and its boundaries are full.
- *Identity 1_t.* Δₙ = Δ_t. The boundaries of 1_t are t, which is full by induction.
- *Composition a ∗ₖ b, whiskering included.* The agreed boundary prefix identifies ∂⁺ₖΔ_a with ∂⁻ₖΔ_b, as the context of that shared prefix, which is full on both sides. Gluing two trees along a common height-k truncation is a tree, namely the grafting. For j < k the boundaries are those of a or of b. For j > k, s_j(a ∗ₖ b) = s_j(a) ∗ₖ s_j(b), a glue of full words, which is full.

Linearity holds by construction, since distinct positions give distinct variables, and gluing identifies only the shared k-boundary. So no variable meets itself, and the outer boundary variables stay distinct even when τ sends them to the same cell, as with an endomorphism. ∎
*Forward direction.* If the two boundary prefixes at a node differ, the composite over Δ needs a variable equal to a non-variable word, which no pasting context has. This is exactly the check's (α ▹ 1_f) ; (1_f ◃ β): the left child exposes t(α) ; 1_f, while the right child, cut at its leaf, offers a variable. Conversely, agreeing prefixes glue.

**Lemma U (union).** If P₁ and P₂ underlie presentations, so does P₁ ∪ P₂.
*Sketch.* The boundary prefix that a child induces is computed locally: each leaf contributes its own boundary, and a deeper cut at one leaf changes only that leaf's contribution. So the map from cuts to boundary prefixes preserves unions. At a composition node n of P₁ ∪ P₂, n lies in P₁ or in P₂, and in fact in both whenever either is cut below n, because prefixes contain ancestors. The two sides' boundary prefixes in the union are the unions of the sides' prefixes in P₁ and in P₂. These agree, because they agree in each Pᵢ where n ∈ Pᵢ. Where n ∉ Pⱼ, neither child is refined by Pⱼ, so Pⱼ contributes nothing below n. ∎

**Lemma CR (positional; corrected after the second check, M).** Any finite set of presentations of w, each read with its map from leaves to **positions** of w, has a common refinement that respects positions: a presentation (Δ₃, w̄₃, τ₃) with word substitutions ρᵢ : Δᵢ → Δ₃ such that w̄ᵢ[ρᵢ] = w̄₃ and τ₃ ∘ ρᵢ = τᵢ.
*Proof.* Take P₁ ∪ … ∪ P_n, which underlies a presentation by Lemma U. ρᵢ sends a leaf of P_i to the word of the union prefix below it. ∎

**Paths live over one pasting context.**
1. *Steps refine.* A step over Δ (A, U or D₀ at a position) stays a step after a word substitution ρ. Composites and whiskerings are preserved. U's pattern 1_t matches 1_{ρ(t)} for any t, and so do 1_{a ∗ b} = 1_a ∗ 1_b and D₀.
2. *Steps push presentations forward.* A step from w̄ to w̄′ over Δ presents w′ = w̄′[τ] over the same Δ.
3. *A path over one context.* Let w = w₀ → w₁ → … → w_m be a path of (P)-steps, each with its own presentation. By induction along the path, take at w_j the common refinement (Lemma CR) of the pushed-forward presentation and the next step's. Then refine the earlier steps along ρ by item 1. After m steps the whole path lies over one pasting Δ.
4. *Two paths.* For two paths with the same ends, apply Lemma CR at w to their starting presentations, and redo item 3 for both from that common start. Joins between the ends' presentations are refinements again.
5. *Loops return occurrences to their positions (M).* A pairwise refinement is not enough. Around a loop, the start and end words over the final Δ could differ by relabelling two variables with equal τ-values, and that is how ℓ arises: it exchanges the two occurrences of α. Steps induce maps on occurrences: A and U preserve the left-to-right order of top-dimensional occurrences along each cut, and D₀ duplicates or merges a lower-dimensional factor in order (the first check's §4). So along a loop from w to w, the induced map on the occurrences of w is an order-preserving bijection, hence the identity, and the loop's two ends are the same word over Δ, position by position. (S) steps change values, not positions.

**Corollary (contractibility for ≈ᵣ on words).** Any two parallel cells built from (P)-step comparisons between words over any Γ are joined, in every dimension. By the above they are σ-instances of cells over one pasting context Δ with identity 𝔉-image that use every variable, and the coherence rule joins those there. *Clause (ii-P)* is the same: its instances are coherences over a pasting context, and refinement substitutes into them.

**Step (A) for ≈ᵣ (sketch).** Paths may also change a head atom h[σ] into h[σ′], by the action cell h̃[C]. Abstract each head atom as a variable of Γ⁺, and each action cell as an `inv` cylinder variable between two such variables.
- A path is then a path of (P)-steps over Γ⁺, interleaved with replacements of a leaf v by v′ along a cylinder variable.
- A (P)-step and a replacement at different leaves commute. The square is the naturality filler of the step's comparison, a coherence over Δ, along the cylinder at that leaf (Lemma F, `mark-schemes.md` §9.6). It lives over Δ with an `inv` cylinder attached at one leaf.
- Contractibility over such a context: adding a pair (v′, cylinder) marked `inv` is a contraction of the free algebra onto that of Δ. This is the method of `r222-full-kernel.md` §3.5, checked there for cones. So the fibre of cells with given ends is contractible.
- Two cylinder variables between the same pair, coming from two argument comparisons C and C′, are joined by h̃ applied to the join of C and C′, by (C4). Composites are joined by (C3).
- (DES) enters as the composite of its lifts, unique by r6 (b).

**Several cylinders, and cylinders that move boundaries.** (S) replaces several leaves at once, and σ ≈ σ′ may move a leaf's type. Both are one case. The data of an (S) step is a cylinder on every variable of Δ, boundary variables included, agreeing on shared boundaries: a map Cyl(Δ) → Γ⁺ restricting to τ at end 0 and τ′ at end 1. Attach Cyl(Δ) to Δ at end 0 and add its pairs (x′, x̃) in order of dimension, each x̃ marked `inv`. Each addition is an elementary marked anodyne extension, as in §3.5 ("adding the pairs (h¹, h̃) in order of dimension contracts A(J) onto A(Cone(Θ; c))"), with Δ in place of the cone. So A(Δ) → A(Δ ∪ Cyl(Δ)) is a trivial cofibration. Cells over the glued context with given ends then form a contractible fibre, because they are cells over Δ, by the retraction, joined there by the coherence rule. Shared boundaries are what make the cylinders one map from Cyl(Δ), so a single attachment handles them. Moving types is the case where the cylinders on the boundary variables are not reflexivities. [sketch; it rests on §3.5's model structure on marked algebras]

**Status.** If Lemmas T and U hold as sketched, ≈ᵣ has a contractible family of step-generated comparisons in every context. With step (A) and C (§5′), Theorem R then gives **conservativity of ≈ᵣ over T for 𝒦**, without the general (GC\*). Lemma T's converse is now proved (by grafting trees), and the multi-cylinder case of (A) reduces to the §3.5 contraction. The weakest points are Lemma U's locality claim, the order-preservation argument in item 5, and the reliance of (A) on the model structure on marked algebras.

## 5‴. Item C for ≈ᵣ: computed shapes (2026-12-22) [argued, unchecked]

Row C of §2 needs the comparisons at a change Θ ≈ᵣ Θ′ to be available, and joined, inside the computed shapes: the leg types P(u), Tr_n, and the terms of Desc^μ. For ≈ᵣ this does not need ELid over cone contexts, which are not pasting.

**Lemma N (every node is a pasting node).** Let a ∗ₖ b be a composite (whiskering included) of an m-cell and an n-cell sharing a k-boundary c. Then a ∗ₖ b = (x₁ ∗ₖ x₂)[τ] over the context D(m, n; k), two disks glued along a k-disk, with τ(x₁) = a, τ(x₂) = b, and τ sending the glued k-disk to c. D(m, n; k) is a Batanin tree, so it is a pasting context, and the presentation always type-checks.
*Proof.* The glued disk is a common height-k truncation, so grafting applies as in Lemma T's converse. ∎

**Corollary (congruence at any position).** If u ≈ᵣ u′ by a comparison Ξ, and u occurs at any position of a term t built by composition, whiskering and identities, then t ≈ᵣ t[u′/u]. The comparison is the composite, along the path from the root to that position, of the (S)-comparisons at each node, over D(m, n; k). When Ξ moves u's boundary, the node's other argument must move too. The k-disk variable then carries a cylinder, and the other argument's cylinder is its own comparison. In leg types that argument is a leg, so this is the transport cylinder of §3.5, an `inv` variable after step (A).

This is the point E1 raised, settled at full generality: with (S), ≈ᵣ is congruent through every composition node. The excluded (α ▹ 1_f) ; (1_f ◃ β) ≈ α ; β stays excluded, because it is a *step* whose pattern does not type over a pasting context, not a congruence.

**Application to C.**
- *P(u).* A leg type is built from legs and faces by composition and whiskering. Its outer boundary may contain written composites, such as (p_x ▹ α) ; p_g ⇛ p_f, so it is not a word over a pasting context. The Corollary does not need it to be. A change of a face inside it is a composite of (S)-comparisons, one at each node above that face.
- *Tr_n* iterates the cone's cylinder (`r222-full-kernel.md`, "Tr_n and Desc^μ"), so it is built from P's shapes and cylinders. Same argument.
- *Desc^μ* starts from Γ ⊗ D¹, which is literally functorial in substitutions (spec §5.3), then substitutes γ and adds marks. Substitution carries (S)-comparisons to (S)-comparisons. Marks do not change terms.

So every comparison that C needs is step-generated, made of (P)- and (S)-comparisons. Its joins are those of §5″, the Corollary there together with step (A).

**Open point (R): (S) under refinement.** §5″ item 3 refines presentations along a path. An (S) step carries a cylinder c_v : τ(v) ⇝ τ′(v) at a leaf v. If a later step refines v into a word over Δ_v, item 3 needs c_v expressed as cylinders on Δ_v's variables. That holds when c_v is itself node-wise, as above, by the Corollary. It may fail when c_v is an action cylinder h̃[C] at a head atom. A head atom is a leaf of every presentation, since the prefix never enters a head, so a head atom is never refined. The remaining case is a non-head word leaf whose cylinder came from a deeper (S) step. Proposal, unproved: normalise every (S)-comparison to node-wise form, pushing cylinders down to atoms by the Corollary, before refining. Then the refinement only ever meets cylinders at atoms.

*First attempt at the proposal (2026-12-22).* It fails as stated. A refinement of v at the end of an (S) step presents τ′(v) = w̄_v[τ′_v], but τ(v) need not have the shape w̄_v. The step then has no presentation over the refined context, so in general no single Δ carries the path.
*What does hold: (R₁), one cylinder with a free end.* Abstract the step's cylinders as `inv` variables, so they form one Cyl(Δ) as in §5″. Then glue the next step's refined presentation at end 1. The variables at end 0 are free, so adding the pairs (x, c_x) in order of dimension, contracted toward end 1, is the §3.5 contraction run the other way. So the glued context contracts onto the refined pasting context, and coherence there gives the joins.
*Still open: (R₂), zigzags.* Along a longer path, a cylinder can have both ends glued to refined words, when an earlier step refined its start and a later one refines its end. Neither end is then free. What is needed is contractibility of a zigzag of pasting contexts joined by `inv` cylinders at words. A plausible route is a positional version of Cyl, a cylinder on the occurrence tree of w and not on any one presentation. This is the one remaining gap in the ≈ᵣ route.
*(R₂) closed (2026-12-22) [argued, unchecked; supersedes the level-shift route written first].*

**Step 1, pushing cylinders to atoms.** Use induction on the derivation of τ(v) ≈ᵣ τ′(v), which is finite. If c_v is a (P)-step at a position p inside τ(v), lift it through the nodes above p by Lemma N. The other argument and the shared k-disk stay fixed, because a step relates parallel words. If c_v is a composite c¹ ; c², the naturality cell of w̄ along c_v is joined to the composite of the naturality cells along c¹ and c². That join is a coherence over Δ with two `inv` cylinders stacked, each with a free end, so (R₁) gives it. If c_v is itself an (S) step, apply the induction hypothesis to its leaves. If c_v is an action cylinder at a head atom, it already sits at an atom. After Step 1, every cylinder sits at an atom or at a boundary variable of one.

**Step 2, atoms and their boundaries are never refined.** Prefixes never enter atoms. An atom leaf contributes its boundary as variables, so by Lemma T's agreement condition every neighbour is cut there too. So the moving variables S, meaning the atoms with non-reflexive cylinders together with their moving boundary variables, are variables of every presentation along the path.

**Step 3, one context for the whole path.** By §5″ items 3 and 4, the (P)-steps lie over one positional refinement Δ*, and that refinement never touches S, by Step 2. S is upward closed in Δ*: a variable with a moving variable in its boundary has a moving type, so it carries a cylinder too, which is the "other argument" of Lemma N's Corollary. Form J = Δ* together with the pairs (x′, c_x) for x ∈ S, added in order of dimension, with each c_x marked `inv`. Then J contains Δ* (end 0) and its copy with S renamed (end 1).
- J contracts onto end 0, because each x′ is new when it is added.
- J contracts onto end 1, by adding the pairs (x, c_x⁻¹) to end 1 instead. Each c_x is `inv`, so it has an inverse, by (INV-fac) or (DES).
- So both ends include into J as weak equivalences, as in §3.5's Step 3. Cells over J with identity image therefore form a contractible family in every dimension, joined by the coherence rule over Δ*.

**Conclusion.** Every pair of parallel ≈ᵣ-comparisons in Γ⁺ lies over such a J, and so it is joined, in every dimension. Together with §5″ and §5‴, this removes the last listed gap in the ≈ᵣ route.
*Weakest points:*
- Step 1's claim that the naturality cell along a lifted step is joined to the lifted step. It is a coherence over Δ with one step context attached at v, which needs Lemma U for the step's prefix inside τ(v).
- Upward closure of S, when a moving boundary is shared by a head atom and a word leaf.

## 7. Conversion collapses ≈ᵣ; two ways out (2026-12-22)

### 7.1 The collapse [argued; agrees with both readings]

**Proposition 7.1.** In T with conversion along ≈ᵣ, any (S) that is a congruence through composition at pasting presentations, the one-map Cyl(Δ) → Γ⁺ form of PR 1836 §6 included, makes ≈ᵣ on words equal to ≈.
*Sketch.*
- ≈ is the congruence closure of the substitution instances of the generic A, U and D₀ instances. Each generic instance lies over its own linear pattern, which is a pasting context. So every substitution instance is a (P)-instance.
- What ≈ᵣ was meant to lose is congruence through intermediate terms that are ill-typed without conversion. Example: from A ; B to α ; B, where t(α) = 1_f but s(B) = 1_f ∗₁ 1_f.
- With conversion those terms type, because the boundaries agree up to ≈ᵣ in lower dimension, which is the induction hypothesis on dimension. A ; B then types at z ↦ 1_f, with A converted along ρ and B along λ. The node ;₂ then carries a reflexive cylinder at z, so one map Cyl(D³ ∨₂ D³) exists, and A ; B ≈ᵣ α ; β follows.
- The alternative, a relation that sees which conversion was used, is not a congruence (`conservativity-restricted-relation-check` §2). ∎

So the scalar case cannot be excluded by restricting the relation while the surface keeps global conversion. That leaves two ways out.

### 7.2 Way X: restrict contexts

**Rule.** Global conversion along the full ≈, but only in contexts where no variable or head type of dimension ≥ 2 has an identity in its boundary. Loops of dimension 1, such as t : x → x, are allowed.
- **Keeps:** associativity data and non-unital structure: semigroups, non-unital monads (t, μ), and associativity of composites in any context; the naturals' successor and recursion; loops t : x → x, through the route of one variable per occurrence with composite boundaries (`conservativity-restricted-relation-check` §4, Theorem HSS in place of the coherence rule; HSS alone needs an acyclic endpoint graph, so the loops go through the unfolding).
- **Loses:** every unit cell. The monad unit η : 1_x ⇒ t, the monoid unit u : 1 ⇒ m (in the one-object presentation of a monoidal category), adjunction units and counits η : 1 ⇒ g ∘ f, and every scalar α : 1_f ⇛ 1_f. A context with a monad cannot be written at all.
- **Still to prove:** conservativity in the restricted contexts. This is the HSS route, which is unwritten.

### 7.3 Way E: elaboration, with no global conversion

*Corrected 2026-12-22.* The first version of this section said that Anthony chose this surface on 2026-12-14 (Q0.3). That was wrong: Q0.3 is open, the remark was conditional and was made over uniform L (quotes in `spec/00-principles.md` Q0.3), and the comparison is redone on evidence in §9. What follows describes Way E as built (`surface-producers.md`). A term is accepted when, at each type mismatch, the fixed filler inserts a kernel cell:
1. the identity;
2. one coherence head over T₁'s generalisation, which gives each occurrence its own variable;
3. RC;
4. a named head.

Otherwise the hole is reported. Every accepted term is a kernel term, re-checked by the kernel (S62), so conservativity holds trivially.

**Tested (`checker/vignettes/32-elab-scalars.ktt`, 23 items, all as expected):**

| Hole | Result |
|---|---|
| Monad unit law: t ⇒ 1_x ; t before (η ▹ t) ; μ | filled, inverse unitor |
| Monad associativity: t ; (t ; t) ⇒ (t ; t) ; t before (μ ▹ t) ; μ | filled, associator |
| Scalar: (α ▹ 1) ; (1 ◃ β) ⇛ (α ; β) ▹ 1 over (X, C, f, α, β : 1_f ⇛ 1_f) | **reported**: "a boundary in its support is a composite, so the support is not a pasting context. No strict normal form: al : id2(f) -> id2(f) has a composite or identity boundary" |
| Scalar braiding: (α ▹ 1) ; (1 ◃ β) ⇛ (1 ◃ β) ; (α ▹ 1) | **reported**, same message |
| Control: the braiding shape with distinct 2-cells p : f ⇒ g and q : g ⇒ h in place of 1_f | filled |

**Corrected after the check (`reviews/conservativity-ways-out-check-2026-12-22.md`, PR 1854).** The first version of this paragraph said the elaborator refuses exactly the scalar case. That is false. It also refuses holes in contexts with no scalar: a rewrite next to a generator whose boundary is a composite or an identity, such as μ : t ; t ⇒ t, δ : s ⇒ t ; t or η : 1_x ⇒ t. These holes are not choices, since the cell is a pasting coherence whiskered by the generator. Measured in `checker/vignettes/33-elab-congruence.ktt` (the check's) and `34-monad-holes.ktt` (10 bare holes from monad proofs):
- filled: rebracketing 1-cells before (μ ▹ t) ; μ, the unitor before (η ▹ t) ; μ, associativity of 2-cell chains that end in μ or start at η or δ, and units and associativity away from generators;
- **refused:** (6) distribution of a whisker over a ; b before μ; (10) the same, with associativity inside the whisker; (7) the unit vcomp(id2(t ; t), μ) ⇒ μ.

So the refusal criterion is not "a generator with an identity or composite boundary in the support", in either direction. What is refused is a hole whose whole word has no pasting presentation even though the part that changes has one. That is V3 of `reviews/conservativity-restricted-relation-check-2026-12-22.md`. Two producer repairs close these cases, both routed to "Build a runnable kernel checker and dogfood proofs":
- **(c) a congruence step** (the check's §3): when both ends are the same composition head and differ in one argument by parallel values, fill between the values and whisker the result. This fills 6, 10, the check's three, and its stability pair. It does not fill the scalar holes of vignette 32, whose differing arguments are not parallel.
- **(d) opaque boundaries:** in T₁'s generalisation, treat a composite boundary of an atom as one opaque cell when neither end looks inside it, for example μ's source t ; t as p : x → x. Then 7 is the unit coherence over (p, t, m : p ⇒ t), which is pasting.

> **Checked 2026-12-22 (`reviews/conservativity-ways-out-check-2026-12-22.md`, `checker/vignettes/33-elab-congruence.ktt`):** Proposition 7.1 holds, and Way E stands, but the elaborator does not refuse exactly the scalar case. It also refuses a whisker distribution next to μ, δ or η, with no scalar in the context, although the cell is the distribution coherence whiskered. So (I3) is false as claimed, and (I2) fails for the current filler. Repair: a congruence step in the filler, for one differing argument with parallel values. (I2) should be stated for steps between parallel words.

**What has to be proved instead of conservativity: insertion is coherent enough to go unnoticed.**
- **(I1) Determinism.** The filler is a fixed procedure, so it is a function. This is true by construction.
- **(I2) Stability, restated (after PR 1854).** Suppose t is accepted, and t′ differs from t by a step **between parallel words** at any position. Then, with (c) and (d) in the filler, t′ is accepted and the two elaborations are joined by a kernel cell. *Route:* at the changing factor, its pasting presentation and Lemma CR, which needs no common presentation of the whole word; above it, the naturality of each composition node, by Lemma N; and the interchange of fillers at different factors, a coherence over D(m, n; k). **Boundary-moving steps**, such as α ▹ 1_f against α, are a separate statement (I2′). They need the neighbours to move too, and they have their own refusals, the scalar holes among them. For the current filler, without (c), (I2) is false: see vignette 33's stability pair.
- **(I3) The refusal set, measured (2026-12-22).** `kcheck --hole-sweep` over all 36 vignettes 01–32 found 537 sites:
  - 305 filled with the item still checking: 298 by one head, identity or read off, 6 by a named coherence, and 1 by the inverse of a one-head fill;
  - 217 with no type at the hole, of which 192 are in a `let` without a declared type and 25 have a type the arguments do not fix;
  - 15 filled, but the item no longer checks;
  - **0 refused**.

  So nowhere in the vignettes does the filler refuse a typed hole, but they contain no bare rewrite next to μ, δ or η. Vignettes 33 and 34 do, and they give 6 refusals out of 21 holes in all. Once (c) and (d) are built, the measurement to repeat is vignettes 33, 34 and the sweep, before and after.
- **(I2) is not automatic: the 15 "filled, item fails" sites (vignettes 18, 28, 29, 31).** In each, the filler inserts a parallel coherence, such as `ins[…]`, where the author wrote `assoc` or `assoc'`. A later step then names the author's cell in its type. The kernel has no conversion, so it reports "argument mismatch" between two parallel coherences, which are joined but not equal. This is (I2) failing at term level: users *do* notice the insertion when a later cell depends on which coherence was chosen. Two repairs, both producer-side:
  - **(a) canonical choice:** when a named coherence in scope has the hole's type, return it, so these 15 sites would get `assoc` or `assoc'` back;
  - **(b) insertion at argument mismatches:** two parallel coherences over one pasting presentation are joined by one coherence (the coherence rule, over the common refinement given by Lemma CR), and the elaborator inserts that join where the mismatch occurs. This is the "automatic insertion" of Q0.3 applied at argument positions, as Q8.3 already does for currying.

  (a) is cheap and fixes the corpus. (b) is what (I2) needs in general.
- **After repairs (a), (c) and (d) (2026-12-22, "Build a runnable kernel checker and dogfood proofs", local branch, sweep over vignettes 01–47 except 40, 531 → 532 sites).**

  | | before | after |
  |---|---|---|
  | filled: one head, identity or read off | 385 | 152 |
  | filled: named coherence | 1 | 254 |
  | filled: inverse of a one-head fill | 4 | 1 |
  | **filled, but the item fails** | 12 | **0** |
  | not filled | 3 | 2 (43-slot-coh: nests over multimap composites, SLOT-coh's, outside the filler) |
  | no type known at the hole | 32 | 29 |
  | `let` without a declared type | 94 | 94 |

  Vignette 33's four refused items and all ten holes of vignette 34 are now filled. So, on the corpus, (I2) at term level and the (I3) refusals next to μ, δ and η are closed by (a), (c) and (d).
- **Repair (b), the construction (sent to the checker thread).** At an argument mismatch, an argument x whose type has faces c₁, d₁ where the head expects c₂, d₂, with cᵢ parallel and equal in V_∞, replace x by vcomp(?₁, x, ?₂). Here ?₁ : c₂ ⇝ c₁ and ?₂ : d₁ ⇝ d₂ are holes, filled by the ordinary filler, including (a), (c) and (d). Lower faces are handled recursively, by whiskering. The fills are A/U/D₀ cells, so by §8 (follow-up §3.1) any two choices are joined. Interchange-type mismatches are not inserted, because their direction matters. They are reported as now.
- **(I2) for repair (b), sketch (2026-12-22) [argued, unchecked].**
  - *Setting.* Let c₁ = coh_{Δ₁}[τ₁] and c₂ = coh_{Δ₂}[τ₂] be two inserted cells u ⇝ v, for example the author's `assoc` and the filler's `ins[…]`. Each Δᵢ presents the **pair** (u, v): a prefix of u and a prefix of v that expose the same boundary, with each occurrence its own variable (T₁'s generalisation).
  - *Lemma U for pairs.* Treat (u, v) as one tree under a virtual node whose two children must agree on their whole boundary. Then the locality argument of PR 1836 §1 applies verbatim, since producers of exposed nodes are still unique. So Δ₁ ∪ Δ₂ is typable, and Lemma CR gives Δ₃ with positional ρᵢ.
  - *The join.* cᵢ[ρᵢ] are cells over Δ₃ with identity 𝔉-image, so they are coherence instances over a pasting context. Hence they are joined by coh_{Δ₃}. The join's own boundary is the pair (c₁[ρ₁], c₂[ρ₂]), which again has a pasting presentation, namely Δ₃. So joins of joins work the same way, in every dimension.
  - *Why ℓ stays out.* T₁ gives every occurrence its own variable, so ρᵢ respect positions. A loop of insertions therefore returns each occurrence to its position (§5″ item 5).
  - *To check.* First, Lemma U for pairs by brute force: extend `prefixes.py` with the virtual node. Second, that T₁'s retry, which keeps maximal common subterms whole, still yields a typable pair-prefix. It yields a coarser one, so Lemma U applies.

**Surface features of the spec under Way E.** All of them survive, because none needs global conversion:
- holes and the filler tactics (Q5.1 C, Q9.4 B);
- lifts by pattern matching with β inserted (Q7.2 B);
- families by recursion (Q9.3 B);
- implicit currying (Q8.3 B);
- marks on declarations (Q3.1);
- the BREP formers.

What does not exist is the T_≈ reading, in which ≈-equal terms are *the same* term. Under Way E they are joined by inserted cells.

### 7.4 Comparison

| | Way X | Way E |
|---|---|---|
| Monads, monoids, adjunctions | cannot be written | written. Unit and associativity holes are filled (vignettes 32, 34). Whiskered rewrites next to μ, δ or η are refused until repairs (c) and (d) (vignettes 33, 34) |
| Scalars α : 1_f ⇛ 1_f | excluded from contexts | allowed; holes among them are reported, and the user writes the cell |
| ≈-equal terms | identical | joined by an inserted cell |
| Proof obligation | conservativity in restricted contexts (HSS route, unwritten) | (I2) stability, from Lemma CR (verified); it needs the producer repairs (a) and (b) above, since 15 corpus sites show it failing at term level; (I3) measured: 0 refusals at typed holes |
| Status | not built | built (`surface-producers.md`); not adopted (Q0.3 is open) |

**Between X and E (corrected 2026-12-22).** E beats X: it keeps everything X keeps and adds every unit. The earlier sentence here also leaned on E being "adopted", and that is withdrawn. X is not the alternative that matters, either. Over two-tier L the live alternative to E is strictness that is **always on** (§9), and Way X was a restriction of it that nobody needs.

## 8. The r6 response, and what survives §7 (2026-12-22)

The response is filed as `conjectures/answered/semistrict-surface-heads-r6-2026-12-22.md` (prompt), `-analysis-` and `-followup-` (response). Its checks pass on rerun: `.ktt` with 11 items, the follow-up `.ktt` with 21, and `check.py`. It was written against this note at 0c9945a1 and 795adc98, before §7.

**Q1 is false (analysis §§1–3, 5).** The two counterexamples have rule guards that require **one** witness s at two types, for instance s : h ⇒ h and s : h ; 1_B ⇒ h. The types are different raw but equal after conversion. Raw typing is unique, so the raw theory never meets the guard, and poset models certify that the lift is missing. I checked §§1, 3 and 5 by hand, and the separation is right.

*Does any rule of 𝒦 or of the elaborator have a guard of this kind?* **No.**
- Every premise in spec chapters 3, 6 and 9 is a telescope of separate entries, or a mark judgment on one term at its one type: FULL-uni's premise in Γ, w; SUB's component tests; "bare or by evidence", where the evidence is (g, l, r) with separate entries; DES; (INV-fac) and (PS-fac).
- No variable or witness is required at two types. With unique raw typing such a premise would force the two types to be literally equal.
- The elaborator checks premises on kernel terms only, since each accepted term is re-checked (S62).

So the counterexamples bound the general Q1 and do not touch 𝒦. §4B's class, independent witnesses and paths of maps, describes the kernel's premises. It truncates above dimension 2, though, so it is not the kernel.

**What survives §7.**
- *§6.1 and follow-up §4.3* agree with what this note already records: (GC) is false, and ≈ᵣ does not exclude the scalar case (Proposition 7.1, with the same simultaneous substitution).
- *Follow-up §4.1–4.2* (the union proof, and stabilisation around loops) agree with Lemmas U and CR, which PR 1836 brute-forced.
- *The ≈ᵣ route* is superseded by §7, so these parts are confirmation, not new obligations.
- *Q2 (T_≈ for 𝒦)* stays open, and it is **the main question of this line** (corrected 2026-12-22). It decides whether strictness that is always on is sound in the elaboration sense, and that is a live option (§9). The earlier "research question only" is withdrawn.

> **Checked 2026-12-22 (`reviews/semistrict-surface-heads-r6-response-check-2026-12-22.md`).** The weak equivalence HD → UV_∞D holds relative to its inputs, which are paper results. The least-checked one is the D₀ resolution. The use of follow-up §5.3 below does not go through as cited, because its closing case needs HG → 𝔉(G) to be a weak equivalence, which is not known with μ or η among the generators. For insertions that are A, U or D₀ steps, §3.1 alone is enough: both cells are identities in V_∞G (check, §4). Interchange and RC insertions are not covered.

**Does the pure result help Way E? Yes, for (I2).** Follow-up §1 claims that e : HD → UV_∞D is a weak equivalence for **every** finite pure computad D. It is conditional on the AU inputs, and on WD for D₀.
- §3.1 then makes decorated comparisons contractible and stable under substitution.
- *Corrected after the check (PR 1876, §4).* §5.3's closing case does not apply here, because it needs HG → 𝔉(G) to be a weak equivalence, which is unknown with μ or η in G and false with scalars. It is not needed. An A, U or D₀ insertion is a literal identity in V_∞G, so by §3.1 any two such insertions for the same hole lie in one contractible fibre. They are joined, joins of joins exist, and all of this is stable under substitution, faces that move included.
- This covers repairs (c) and (d) and the regrouping cases, such as (x ; y) ; μ against x ; (y ; μ) with a change inside x, with no common pasting presentation.
- **Not covered:** interchange fills and RC (operation-case) fills, which are not identities in V_∞G.
- ℓ stays out, because it is not an identity in V_∞ (follow-up §3.2, "Scope").

So the plan for (I2) is:
1. for A, U and D₀ insertions, use follow-up §3.1, which is checked relative to its inputs (the least-checked input is the D₀ resolution);
2. at a changing factor with a pasting presentation, Lemma CR (checked) gives the same result directly;
3. interchange and RC fills are open. Their insertions are directed and not identities in V_∞, so (I2) for them must compare the chosen interchanger with the other one, as in the Gray side condition.

§5.2, the target W for transported shape comparisons, is not needed for Way E, since the elaborator inserts no index changes. It matters only for Q2.

## 9. Q0.3 over two-tier L: strictness always on, or insertion (2026-12-22)

**The record.** Q0.3 is open. Quotes and context are in `stated-preferences.md`. They include, from 2026-11-18, before any kernel was chosen: "'Strict by default?' at the end, but not from the beginning. I agree on the ergonomics, but that means this is not an immediate concern."
- Anthony's 2026-12-14 remark on insertion was conditional ("if that can be done everywhere"). It was made over uniform L, where proper semistrictness had been disproved, "which is why this question even came up".
- On opt-in (2026-12-22): "Yes, if it is opt-in, that is bad. That completely undermines the point." Opt-in existed only because of uniform L.

So the two live options are these.
- **(S) Strictness always on.** The surface types terms up to the full ≈: A, U, D₀ and clause (ii). By §7.1, any conversion surface is conversion along the full ≈, in every context, with no restriction on contexts. Strict interchange is excluded, since it is refuted over two-tier L (`surface-conservativity.md` Prop. 4.6).
- **(E) Insertion.** No conversion. The elaborator inserts kernel cells at mismatches.

**One theorem decides both.** Under S62 both options hand the kernel kernel terms.
- Under (S), every conversion used must be elaborated to a kernel cell.
- Under (E), "insertion works everywhere", which is Anthony's condition, means that every ≈-gap has a kernel cell that the inserter finds.
- In both cases the existence half is exactly **conservativity of T_≈ over the two-tier kernel 𝒦, in every finite context and degree**. That is r6 Q2, in the elaboration sense.
- The finding half is computable once existence is known, by complete proof enumeration (the coherence-insertion answer, Q1). The fast local filler (§7.3) is a heuristic in front of it.

So the options differ only in what the user writes and sees:
- (S) lets α ; β stand where (α ▹ 1_f) ; (1_f ◃ β) is expected.
- (E) makes the user write a hole there, or the cell.

If Q2 holds, both always succeed. If Q2 fails at some context, (S) accepts a surface derivation that cannot be elaborated, and (E) reports the hole.

**Worked examples, over two-tier L.**

| | (S) always on | (E) insertion, current filler | (E) with complete search |
|---|---|---|---|
| Monad unit law: (η ▹ t) ; μ against 1_t | sources t and 1_x ; t are the same type | filled (vignette 32) | filled |
| Rewrite next to μ: whiskR(a ; b, t) ; μ | the same term as its distributed form | refused until repair (c) (vignettes 33, 34) | filled: the cell exists by the pure result |
| Scalars over (X, C, f, α, β : 1_f ⇛ 1_f): A ; B against α ; β | the same type, A ; B ≈ α ; β | refused (vignette 32) | filled: the cell exists (unitor naturality), and either choice will do |
| The braiding α ; β against β ; α | not ≈-related (no interchange), so a cell must be written | refused | the interchanger composite ℓ, one of several non-joined choices |
| Kernel heads and binders (BREP's β, FULL, DESC) | needs Q2 | holes filled where the generalisation is pasting | needs Q2 for completeness |

**Where Q2 stands, and its exact remaining step.**
- *The pure part is known.* Inhabitation conservativity holds in every finite context:
  - wide A,U by the AU answer (`wide-au-surface.md`, verified at construction level);
  - D₀ by WD (construction level);
  - clause (ii) included in V_∞.
- *The r6 follow-up* (§8; conditional, check in progress) upgrades the pure part to a weak equivalence HD → UV_∞D. That gives decorated comparisons, stable under substitution, and step (A) for head actions (follow-up §3.3).
- *What is left (follow-up §5.3), call it (MIX):* where a computed change of a binder's shape (P, Tr_n, Desc^μ, a body at a model) and a word conversion both compare the same readouts, their two paths must be homotopic relative to the ends. §5.3 closes this when both paths come from one generic pure computad G such that HG → U𝔉(G) is a weak equivalence and 𝔉(G) has discrete cores at the tested boundaries.

**Attempt at (MIX), generator by generator [argued, unchecked].** Every computed shape of 𝒦 is defined one generator of the index at a time, over a disk:
- P's recursion over Θ commutes with substitution (analysis §7.2), and its value at a generator of dimension k is a term over the cone shape J_n(k) over **one disk**, which is homwise strong Steiner (`r222-full-kernel.md` §3.5, step 1). *(Corrected after the r7 test, PR 1901 §2: this does not extend to cones over every finite Θ. A loop f : x → x makes the endpoint graph cyclic, and α : f → f gives a hom that is not loop-free. §3.5's extension to every finite Θ goes through a retraction and proves an equivalence on cones, not that H → 𝔉 is an equivalence on the shape.)*
- Tr_n iterates the cone's cylinder, so its shapes are again of the form J_n(k).
- Desc^μ's datum at a generator v of dimension d lives over D^d ⊗ D¹, with one boundary identification over ∂D^d ⊗ D¹ (PR 1671). These are Gray tensors of strong Steiner complexes, hence strong Steiner. *(This covers D^d ⊗ D¹ before the identification and without marks, `reviews/hss-pasting-inputs-check-2026-12-22.md` §4.)*

For such G:
- HG → U𝔉(G) is a weak equivalence. This is ELid on homwise strong Steiner contexts, Theorem HSS (§4).
- 𝔉(G) has discrete cores, since the only invertible cells of a free strict ω-category on a loop-free Steiner complex are identities.

So the hypothesis of §5.3 holds at each generator's shape. The whole shape is then a gluing by substitution, and §3.1 pushes decorations along substitutions. *Two gaps remain:*
- **(MIX-glue).** The pushes at two generators sharing a face must agree on that face. They do if the decorations on faces are chosen first and the higher ones relative to them, by the relative version (4) of follow-up §3.1. This is to be written out.
- **(MIX-body).** A body of Λ (BREP) or of FULL, evaluated at two presentations of the computed output telescope. The telescope is again glued from the J_n(k), but the body is an arbitrary term over Γ, Δ, so its generic computad is Γ, Δ itself, which need not be homotopical. Here the route must be step (A) (follow-up §3.3): abstract the body as a head with an action, not as a pure term.

**Lifting, added after the check (PR 1876, §5).** Joins come from ELid. Essential surjectivity also needs every cell of 𝔉(G) to lift. Take a raw composite of generators with the right image, then fit its faces by ELid joins, one dimension at a time. So HG → U𝔉(G) is a weak equivalence for G satisfying **all** of Theorem HSS's hypotheses: homs strong Steiner, an acyclic endpoint graph, and face tables equal to atom tables. The 25-variable context shows that the first alone is not enough (PR 1901 §2).

**(MIX-glue), written (2026-12-22) [argued, unchecked].**
- Order the generators of the index by dimension. At a generator v, the faces' shapes form a subcomputad I_v ⊆ G_v: the cone over ∂D^k inside J_n(k), and ∂D^d ⊗ D¹ inside D^d ⊗ D¹. Their decorations are already fixed by the earlier generators.
- I_v is again a cone over, or a Gray cylinder on, a finite Θ, so it is homwise strong Steiner by the same citations. So the relative map (4) of follow-up §3.1, A(G_v) → A(I_v) ×_{Q(I_v)} Q(G_v), is a weak equivalence. Its fibre over the fixed face decorations is contractible.
- Choose v's decoration in that fibre. Two choices are joined relative to the faces, and so on in every dimension.
- Generators that share a face then agree on it by construction, and the glued shape carries one decoration, pushed along the gluing substitutions by §3.1.

- *Corrected after the check (PR 1876, §5).* A **compound** face of v is decorated by several lower generators. So the comparison must be made in a computad containing the whole face, the shape over the closure of that face, and not in the disk's shape. That computad must satisfy HG ≃ U𝔉(G). The closure is a computad with composite boundaries, possibly with loops, so HSS does not apply in general. **(MIX-glue) is open for Cone, Tr_n and Desc^μ alike over a general index** (PR 1901 §3.1). It holds where every closure satisfies HSS's hypotheses. In (MIX), the change must also be one that a ≈-derivation produces, that is, one whose comparisons are identities in V_∞. Otherwise ℓ refutes it (PR 1901 §3.2).

So (MIX) reduces to (MIX-glue) at general indices and to (MIX-body). Both are open.

**Attempt at (MIX-body) through follow-up §3.3 (2026-12-22) [argued, unchecked; not closed].**
- Abstract the body b over Γ, Δ as a head. Its argument is the assignment of the output telescope.
- By follow-up §5.1, the decorated changes between two presentations of that telescope form a contractible record K, and the BREP or FULL action of §7.2 (r6 analysis) runs along each.
- The evaluation K × hofib → Map(HJ, M) has a contractible source (follow-up §3.3). The computed change p is a path in the K factor, and a word conversion q inside b is a path in the hofib factor.
- **Where it stops.** p and q have the same two raw ends, but their lifts to the source can have different ends: two decorated presentations of one raw readout. The comparison then needs the loop they form downstairs to be null.
  - In V_∞, q is constant, because word conversions are equalities there.
  - p is the action along a change whose V_∞-image is an identity. It is null if the weak reflexivity (C2′) of the action is carried along e, that is, if the binder's action evaluated after e at an identity-valued change is homotopic to the identity, relative to its ends.
  - (C2′) holds in T. What is missing is that the action is natural in e, which is follow-up §5.2's triangle r_j F(a) ≃ r_i applied to binders, not only to pure shapes. The trouble is that binder outputs do not live in V_∞.
- So (B) reduces to **(B′): (C2′) of the body actions is compatible with e.** This is exactly r7 Q3 (B), and nothing here makes it easier. The attempt is recorded so that the prompt's question is not answered by this route twice.

**From the check of Q1 and Q3 (PR 1876, §§2–3).**
- The second counterexample is valid, and the check gives a variant that meets (a) on its strictest reading. The first is doubtful on (b).
- With the added hypothesis "every rule's premises, hidden witnesses included, form a telescope with each entry at one type", Q1 is open. 𝒦 satisfies that hypothesis (§8), and any r7 must state it.
- Criterion A is correct, but its hypotheses hold the difficulty. Class B is correct for inhabitation and contains no former of 𝒦.
- New in the check: pure conservativity holds for whole telescopes, not only for single types (its §3, corollary).

**Opaque arguments (2026-12-22; from `kernel-soundness.md` §42.1, ledger E22) [decided on the evidence below; §42 checked in PR 1917, with corrections taken in].**
- *The problem.* An opaque definition o (spec §1.6) has only (op) and (opq-mark). So it is the generic head of `r222-full-kernel.md` Theorem 2.1. Under full congruence, o[a, d, (f;g);k] ≈ o[a, d, f;(g;k)], and the identity inhabits B := o[a, d, (f;g);k] → o[a, d, f;(g;k)] in T_≈. The binder kernel has no inhabitant (Theorem 2.1, and kcheck at `tools/researcher-checks/opaque-congruence-2026-12-22/opq.ktt`). This hits both options of Q0.3: (S) would accept B, and (E) finds no cell to insert at B.
- *Rule adopted, for (S) and (E) alike: (O-i).* ≈ does not relate o[σ] and o[σ′] unless σ and σ′ are identical. Conversion in the **type** B_o[σ] of o[σ] stays, because that type is a template and its ≈-changes are carried by coherences. It adds no identification (check, PR 1917 §1). It is not sound outright: Lemma 3.3 does not apply as cited, because BREP, FULL, SUB and DESC stay congruent, and an opaque application on bound variables of a body moves under β's σ. So (O-i) reduces conservativity to Q2 for the kernel with rigid heads allowed inside bodies, and r7 asks exactly that. The reason to prefer it over (O-ii) stands: it needs nothing beyond Q2 itself, while (O-ii) adds a trusted rule whose soundness is a further case of Q2.
- *What a user sees.*
  - **Proofs are unaffected.** An opaque lemma `assoc-lemma : P(f ; (g ; k))` is used at `P((f ; g) ; k)` without a written cell, since only its type is compared.
  - **Constructions are affected.** Take an opaque object `Paths(x, y, f)`, defined in a block as some limit built from f. A term p : Paths[a, d, (f;g);k], used where Paths[a, d, f;(g;k)] is expected, is refused: "the arguments of the opaque `Paths` differ, (f;g);k against f;(g;k); opaque arguments are compared literally". The fixes are to use one bracketing throughout, to make `Paths` transparent, or to export with it, from inside its block, a transport `Paths-tr : (e : f ⇒ f′)^inv → Paths[x, y, f] → Paths[x, y, f′]`. The transport is the definition's own action, written by hand.
- *The other repair, (O-ii), stays open.* It is a rule (opq-act) that exports the body's action, so that opaque arguments convert as transparent ones do. With (O-ii), the `Paths` example is accepted with no transport written. Its soundness is part of Q2: an opaque definition with (opq-act) is a head with a coherent action (property (e)). r7 asks for this. If Q2 holds, (O-ii) can be added as an extension, and no development written under (O-i) changes.

**Plan.** Q2 has priority over the insertion proofs.
1. Write (MIX-glue).
2. Attempt (MIX-body) through follow-up §3.3.
3. If (MIX-body) does not clearly progress, write r7: one general prompt for conservativity of T_≈ over the whole two-tier kernel, reduced to (MIX-body) and stated generally for binders with template result types.

*Done (2026-12-22).* r7 (`archive/conjectures/retired/semistrict-surface-heads-r7.md`) is now that prompt, revised once after both tests. It states the whole kernel inline, with opaque arguments rigid. Following `kernel-soundness.md` §42.3 (Proposition M), (MIX-body) reduces to (FU) for each former, plus one compatibility: the check (PR 1917 §2) found that p and q need lifts with the same ends, which is (B′) above. So the remaining steps r7 names are (FU) where unknown (BREP at changes of Δ, companions, nested μ, FULL and SUB at changes of parameters, planar substitution), (B′), and (G) over looped indices.

(I2) and repairs (c)/(d) continue in parallel, since they bear on (E)'s "everywhere".

**(FU) for FULL and SUB at changes of their parameters (2026-12-22) [argued, unchecked; asked of r7 Q2 (iii)].** This follows the check of `kernel-soundness.md` §42 (PR 1917 §3), which found FULL's (FU) correct only at fixed L and c, and SUB's only at levels 0–1.

*Step 1: the premise transfers along `inv` cells.* Let e : h ⇒ h′ be an `inv` cell between maps W → L, and suppose c(w ; h) ms over Γ, w : ⊤ → W.
- w ▹ e : w ; h ⇒ w ; h′ is `inv` by (INV-fac). It is a cylinder on the one variable x of c's context Γ, x : ⊤ → L, with the identity on Γ.
- c is built from formers. By its action along that cylinder (item 6 of r7's §4, argued at supplied changes, and this change is supplied), there is an `inv` cylinder c̃[w ▹ e] : c(w ; h) ⇝ c(w ; h′).
- Every m ∈ ms moves along it. For `inv` and `ps`, by conjugation evidence. For a property scheme, by (S-conj). For an object mark, the datum is carried by the action on the object c(−) and the cylinder's `inv` comparison. For a gap mark, by its conj form.
- So c(w ; h′) ms holds by evidence. This is the "premise invariance along `inv` paths" that the check asked for, in place of invariance under ≈. *It needs c's action.* If c applies an opaque definition to x, there is none. Then the premise transfers only along changes that are constant on o's arguments, as in r7 §4 item 8. The question is then whether FULL at such a c is still conservative, which is O3 of `kernel-soundness.md` §42 (owned there).

*Step 2: Full at a change of L and c.* Let a : L ≃ L′ be an equivalence (`inv` maps both ways with `inv` comparisons), and c ⇝ c′ a body cylinder over the change of x along a, that is, an `inv` cylinder between c(x) and c′(x ; a) over Γ, x : ⊤ → L.
- *Forward map.* F := ⟨ι ; a⟩ : Full(L; c) → Full(L′; c′). Its premise is c′(w ; ι ; a) ms. It comes from c(w ; ι) ms (FULL-mark) moved along the body cylinder at x := w ; ι, by Step 1's mark transport.
- *Backward map.* G := ⟨ι′ ; a⁻⟩, in the same way with the inverse cylinder.
- *Composites.* ι ∘ (G ∘ F) ≅ ι ; a ; a⁻ ≅ ι, by the two ε cells and a's comparison. The composite is `inv`, so (FULL-lift) at k = 1 lifts it to G ∘ F ⇒ 1, and (LIFT-inv) makes the lift `inv`. The same holds for F ∘ G.
- *Coherence (C3)–(C5).* Each cell is a lift through ι of a cell that the action of the change on L provides. Two lifts with the same projection are joined by (FULL-lift) one level up, with its `inv` comparison. So the relative filling argument of the r6 analysis §7.1 applies to the pair (lift, comparison), and all higher cells follow.
- *(FU).* An output over the change consists of F, the triangle ι′ ∘ F ≅ ι ; a, and their higher data. Any two are joined by lifting the composite of their triangles. That is (FULL-lift) at k = 1, and at k + 1 for their joins. This gives (FU) at changes of L and c, given Step 1.

*SUB, levels ≥ 2.* By Proposition H (`groupoid-core.md` §2.2, checked with fixes), every higher lift of SUB whose premise is β `inv` reduces to (SUB-cons). An output comparison over an `inv` change is always `inv`, so injectivity at levels ≥ 2 is (SUB-cons) at the comparison cell, with its `inv` mark, and one level up. Changes of L and π: π is a finite profile, compared literally, since ≈ does not act on it. L changes as for FULL. The premises "h ∘ α ms_j" transfer along a ⊗ the generic cells by conjugation. For ms_j = inv this is evidence. *For a profile entry other than `inv` this needs the mark to be replete under conjugation, which the check flagged.* Every SUB profile in the kernel has entries in {∅, inv} (spec §6.9), so the condition holds.

*What is left of (FU) for these two formers:* only Step 1's dependence on c's action, which reduces to the action of the formers inside c (item 6), and the opaque case O3.

*Checked 2026-12-22 (`reviews/fu-full-sub-parameters-check-2026-12-22.md`, PR 1977, by hand): correct with fixes, conclusion stands.*
- **SUB at levels ≥ 2 is repaired.** Proposition H also needs SUB-uni at W ⊗ Dᵏ, and no mark rule derives those premises. Proposition U of the check replaces it: apply (SUB-cons) to the two projections of the pseudo pullback Sub ×_L Sub, then take Gray cells. That gives uniqueness of lifts at every level, without Lemma L.
- FULL needs only (C1) of c's action, since FULL-lift has no premise.
- The premises of F and G use Step 1 once more, for an associator inside c′. This also fails for an opaque c′.
- The lifts called k = 1 above are k = 0 in the spec's indexing.
- (FU) covers ⟨h⟩, ε, ᾱ, E and the projections from FULL-mark as well. The check writes these out.
- Conjugation for a gap mark works only at fixed inputs and output.
- *Left:* planar substitution inside c, gap marks along a moving profile, and O3. r7 Q2 (iii) and §4 item 7 were updated to match.

> **Checked 2026-12-22 (`reviews/looped-index-gluing-check-2026-12-22.md`).** The pasting-level choices and their gluing hold, with the choices indexed by elementary steps. The "second route" narrowing below is not exhaustive. Both test cases are computed and harmless. The review's §4 argues that (G) holds for Cone and Tr₁ over every finite unmarked index, whatever the Π's (needs a second reading). Left: Tr_n for n ≥ 2, Desc^μ, marked indices.

**(G) over looped indices: a reduction (2026-12-22) [argued; checked, see the box].** (G) asks whether the generator-by-generator comparison of two ≈-related presentations of an index is well defined up to contractible choice, when the index Γ has loops or identity-boundary cells.

*Make every choice at the pasting level.* The chosen terms of Cone, Tr_n and Desc^μ are indexed by accepted pairs (Q, B), Q a pasting context, and enter the shape over Γ only by the substitution Cone(γ). So the comparisons can be chosen in the same way, once per pair of ≈-related heads (Q, B) ≈ (Q, B′), as a decorated path between Π(Q, B) and Π(Q, B′) in V_∞(Cone(Q; c)). Order the choices by the dimension of c₀, and choose each relative to the already chosen paths on P(∂c₀).
- *The choice is contractible.* Cone(Q; c) is homwise strong Steiner, with an acyclic endpoint graph and face tables equal to atom tables (Theorem HSS, §4). So H → U𝔉 is a weak equivalence there, and so is H → UV_∞ (follow-up §1, conditional on the D₀ input). Hence V_∞ → 𝔉 is a weak equivalence on Cone(Q; c), and 𝔉 has discrete cores. The two Π's have the same 𝔉-image, so the space of paths between them, relative to the chosen face paths, is contractible (follow-up §3.1, relative version (4)).
- *Gluing is then automatic.* Substitution carries decorations on the nose (follow-up §3.1). A generator of the shape over Γ is either a variable p_v, whose change is the transport of a free generator with one free end (contractible), or a substitution instance of a pasting-level choice. Two generators that share a face get, on that face, the substitution image of one pasting-level choice. The closure of a compound face in Γ is never used. This removes the gap of the 2026-12-22 correction above, which compared at the closure.

*What this proves, and what it does not.* Let p be the change produced by the shape's action and q a word conversion between the same two values.
- **Upstairs case.** Suppose the ≈-steps that relate the two values are substitution instances of ≈-steps between terms over Cone(Q; c). Then p and q form a loop already over Cone(Q; c). Its image in 𝔉 is constant, 𝔉 has discrete cores there, and V_∞ → 𝔉 is an equivalence, so the loop is null upstairs. The null-homotopy is carried by substitution. **So (G) holds in this case, for every index Γ, looped or not.**
- **Downstairs case (open). The first version of this paragraph claimed that it never arises. That claim is withdrawn, for the reason below.**
  - Every elementary ≈-step is a substitution instance of the same step over a pasting context R, its word's pasting scheme. A (U) step on f ; 1_y over a loop f : x → x, for instance, is the instance at y ↦ x of the step over (x, y, f : x → y).
  - The shape's action along that step compares P(w) with P(w′) over Cone(R; c), and pushes the comparison down by Cone(ρ). Upstairs, P(w) and P(w′) have the same 𝔉-image, but they can be **V_∞-distinct**, because they are built from different chosen Π's. So the upstairs comparison is a path between two different points, not a loop, and contractibility upstairs says nothing about the loop it forms downstairs with a word conversion.
  - That loop exists only if P(w)[Cone ρ] ≈ P(w′)[Cone ρ] downstairs, that is, if the substitution makes two V_∞-distinct cone terms V_∞-equal. This does happen in V_∞ for words. A ; B and B ; A of the braid example are V_∞-distinct over the pasting context where α, β are separate cells with distinct boundaries, and V_∞-equal over (X, C, f, α : 1_f → 1_f), since there A ≈ α ≈ B by (U). The interchange path between them pushes down to ℓ, which is not null.
  - So the question is whether cone values P(w), P(w′) can be identified downstairs in the same way, with the upstairs comparison pushing down to an ℓ-like loop. If yes, (G) fails for some admissible choice of the Π's unless the choices are constrained. If no, (G) holds.
- *Input for the upstairs half.* Cone(Q; c), Tr_n(Q; c) and Q ⊗ D¹ must satisfy Theorem HSS for **every pasting** Q, not only for one disk. `unified-engine.md` §5.3 ('Consequences', after Theorem HSS) gives that for Cone and Tr_n over pasting bases, at argument level. *Checked 2026-12-22 (`reviews/hss-pasting-inputs-check-2026-12-22.md`): all three hold for every pasting Q. Q ⊗ D¹ was not covered by the cited paragraph, and the check proves it. The marked and identified shape of Desc^μ is not covered.*

*Checked 2026-12-22 (`reviews/looped-index-gluing-check-2026-12-22.md`), with these corrections taken in.*
- **Choices are indexed by elementary steps,** not only by pairs of heads. An A, U or D₀ step w → w′ over its pasting scheme R needs its own choice between P(w) and P(w′) over Cone(R; c), contractible by the same proof. Two chains of steps from u to u′ are compared at the index by the decorated join of follow-up §5.1, which P carries to the shapes, since P is defined on all raw terms.
- **The "narrowing to a second route" is withdrawn.** Composite values (γ(q) = a ; b, rebracketed with its surroundings), zigzags through terms that are not cone values, and D₀ on P(γ(q)) are further routes, so the downstairs class is larger than the two routes first listed.
- **Test cases.** Test 1 (P(A ; B) against P(B ; A) over α : 1_f → 1_f) cannot be decided in the S² model, where the cone kills α. The directed computation shows that the space of values is a line on which ℓ acts by one step. So the interchange route and the unit route differ by ℓ only because the two *index* changes differ by ℓ, and over one index change there is one comparison (`tools/cone_scalar_births.py`). Test 2 (Π(D¹ ∨ D¹, comp) at g := 1_y against p_f) is a real downstairs equality, but its pasting scheme is D¹, so it is the upstairs case and its loop is null (`checker/vignettes/35-cone-value-at-identity.ktt`, 25 items).
- **New: Proposition G1 (check §4) [second reading: step 3 and its use are right, steps 1–2 have a gap at nested composites, `reviews/looped-index-gluing-second-reading-2026-12-22.md` (PRs 1992, 1996); repaired in `reviews/looped-index-gluing-k-mark-2026-12-22.md`, which needs a reading].** Over a finite unmarked pure Γ, invertible loops at a cone value P(u), with its type fixed, form a contractible space. The proof cones Cone(Γ; c) once more and contracts back by a substitution m. So the shape's comparison along a ≈-produced index change and any word conversion with the same values are joined. **(G) then holds for Cone and Tr₁ over every finite unmarked index, for every admissible choice of the Π's,** with no list of routes. Tr₁ uses a support lemma: an invertible cell in a free raw algebra without marks uses the same variables as its source.
- **The gap in G1 (second reading).** Take v = coh[γ] with some γ(r) not a variable, such as (f;g);h or 1_{f;g}. Then m ∘ Cone(Cone γ) and Cone(γ) ∘ m_R are not equal on the nose. So K_v = P′(Π_R)[ρ] has computed K's where m_R had chosen cells u_r. The HSS evidence over Cone(R) does not transfer, and "transport along faces" needs joins, not only invertibility. Boundaries whose arguments are variables, such as α : 1_f → 1_f, are fine, and the gap has nothing to do with loops. *Repair (K-mark):* P′(Π)[κ] is invertible over Cone(R; c) extended by fresh `inv` variables k_r in place of the legs at p_r, and the generator types are inhabited there; then substitute k_r ↦ K. This needs a marked HSS or a localized-𝔉 computation. **Answered 2026-12-22 at argument level (`reviews/looped-index-gluing-k-mark-2026-12-22.md`).** The first half holds for every pasting context and every admissible Π, from ordinary HSS over single cones: every top cell of P′(Π) has a component at a cone cell p_s as a factor, so it is invertible once the k's are. The second half is false for free k's (k_f and k_g at α : f ⇒ g must agree). It is replaced by an induction on the generators of Γ, in which G1 for the smaller index supplies the joins. **Read and confirmed** (`reviews/looped-index-gluing-second-reading-2026-12-22.md` §7, PR 2018). Step 1's joins come from G1 for the smaller index Γ₀ (y₀⁻ ; y₁ is an invertible loop at Z = P(χ(s)) whiskered by invertible K's), with no circularity. **So (G) holds for Cone and for every Tr_n over every finite unmarked index, for every admissible choice of cone terms.** The inputs are HSS over Cone(R; c) and Tr_n(R; c) for pasting R, which is now checked: Q ⊗ D¹ meets the hypotheses of Theorem HSS for every pasting Q in every dimension (`reviews/hss-pasting-inputs-check-2026-12-22.md` §3, independently read in §8, PR 2035). The other inputs are the follow-up's §1 and (T2). (T1) is not needed; spec §5.4.3 keeps it as a harmless convention.
- **Open in (G):** Desc^μ, whose shape has no apex, so the contraction does not apply; indices with marked generators.
- **(G) for Desc^μ at μ = ∅: a proposed reduction to Cone (2026-12-22) [argued sketch, unchecked].** A point of Desc^∅(Γ; γ) is a lax cone with apex ⊤ over the diagram Fib(γ(−)) of fibrations, which is the lax limit that DESC presents. Here E_x is the leg at x, and E_v is the component at v: a map B_v ×_{γ(x)} E_x → E_y over γ(v), with one `inv` cell to the boundary datum E_{∂v}. E_{∂v} is assembled from the lower data, with a composite face read as the pasting of its data. That is the same recursion that gives the cone component P(v) its type from P′-images of its faces.
  - So Desc^∅'s computed shape should be Cone(Γ; ⊤)'s shape read in the indexed setting. Cones become fibrations over the γ(x), and composition becomes composition of maps over γ composed with base change.
  - If that identification holds literally, including the choice of pastings (as (T2) does for Tr_n), then G1's contraction applies with apex ⊤. Cone the shape once more and contract by m.
  - What must be checked:
    - (a) The literal match of the two recursions, in particular how base change along γ(v) enters the pasting of composite faces.
    - (b) That "cone twice" makes sense in the indexed setting. The second cone is over the Grothendieck construction, and its contraction m must be a substitution of descent data.
    - (c) That the HSS inputs (`reviews/hss-pasting-inputs-check-2026-12-22.md`) transfer to the fibred homs. Their homs are fibred homs of E, not homs of one object.
- **Marked indices: the obstacle.** G1's support lemma fails with marks, because an invertible cell can use variables that its source does not. Replacing a marked generator by explicit inverse data does not give a finite unmarked index, since `inv` is a coinductive tower. At μ ≠ ∅ the components at marked v are pseudo, and κ_v is `inv`. A route that may work is to run G1 in the localized 𝔉 at the marked generators. There, invertible loops at a cone value should still be contractible, because localizing at a set of generators of a free computad gives the free (∞,ω)-category on the marked computad (to be checked against `notes/invertibility-markings.md`). Not attempted yet.

**(G) for Tr_n, n ≥ 2 (2026-12-22) [second reading: right given (K-mark) and conventions (T1), (T2) below; same review].** It uses the same plan as the check's Tr₁ case: contract onto the minus cone, use G1 where the contraction cell is invertible, and use the support lemma elsewhere.

*The strict cone of Dⁿ from its first pole.* Write the cells of Dⁿ as k⁻, k⁺ for k < n and the top n. The lax cone with vertex 0⁻ (orientation p_t : p_{τt} → p_{σt} ∗ … ∗ t) has the components
- p_{0⁻} = 1;
- p_{k⁻} = 1 for 0 < k < n, since its type is k⁻ → k⁻;
- p_{k⁺} = (k+1)⁻ : k⁻ → k⁺ for k < n − 1, and p_{(n−1)⁺} = n;
- p_n = 1, since its type is n → n.

The types check by induction on k. p_{k⁺} goes from p_{(k−1)⁺} = k⁻ to p_{(k−1)⁻} ∗ k⁺ = k⁺. So Dⁿ contracts onto 0⁻ by a strict lax cone whose components are identities or generators.

*The contraction m for Tr_n(Γ; c).* Cone Tr_n(Γ; c) once more, with apex c′. Send c′ ↦ c, p′_c ↦ 1_c, and p′ at the variable over (l, t) to the variable over (p_l, t) when p_l is a generator, or to a cell with identity image when p_l = 1. The cell is chosen over pasting contexts and transported at composite boundaries, as in G1, step 1. Then the contraction cell K at the value over (l, u) is invertible whenever p_l = 1, that is, at the minus cells k⁻ and at the top n. **G1's cancellation applies there.**

*The other cells, k⁺.* The value over (k⁺, u) uses only the variables over cells in the closure of k⁺, a copy of Dᵏ with k⁺ as its top. The type of the variable over (l, t) depends only on l's closure, so that subcontext is Tr_k(Γ; c) up to renaming. By the support lemma (check §4, Tr₁), an invertible loop at that value lies in this subcontext. There k⁺ is the top, where the contraction cell is invertible. **So G1 applies, by induction on n.**

*What must be verified.*
- (a) In Gray, not only strictly, m is type-correct at every generator: the cells p′_{(l,t)} ↦ (variable over (p_l, t)) need the Gray orientation of Dⁿ ⊗ (c ⋆ Θ) to agree with the lax cone's. For n = 1 the check verified it (it is Tr₁'s m_f).
- (b) The subcontext over the closure of k⁺ is Tr_k literally, not only up to equivalence.
- (c) Marked indices are still excluded, as in G1.

*Verdicts (second reading).* The strict cone from 0⁻ is right: at the minus cells and at the top, the iterated sources are minus cells, so every K in step 3 is invertible.
- (a) The orientation agrees at chain level with the Ara–Maltsiniotis join, ∂(pt ⋆ y) = y − pt ⋆ ∂y, and with the Gray sign (−1)^{|a|}. m is typed literally only if Tr_n's boundary terms are the P′-images. Otherwise m must be conjugated by comparisons, which brings back the gap of G1.
- (b) Tr_k is a literal subcontext, provided Tr_n's choice at (l, t) depends only on closure(l) and t.
- (c) The unmarked restriction is needed, because the support lemma fails with marks.

*Conventions adopted.* Both are choices inside the definition of Tr_n, which already makes its choices one elementary step at a time and glues them by substitution. Neither changes the type that Tr_n classifies.
- (T1) The boundary terms of Tr_n(Γ; c) are the P′-images of the cone's boundaries.
- (T2) The term chosen over (l, t) depends only on the closure of l and on t.

With them, (a) and (b) hold, so (G) for Tr_n over unmarked indices reduces to (K-mark), as Cone and Tr₁ do. `reviews/looped-index-gluing-k-mark-2026-12-22.md` §5 carries the repair to Tr_n. It needs (T2) but not (T1). Desc^μ marks its transversals, so it needs the marked form of the argument anyway: a marked support lemma, or a route through (K-mark)'s localized 𝔉.

If (a)–(c) hold, **(G) holds for Tr_n at every n**, over every finite unmarked index. That leaves Desc^μ and marked indices.

**Neutral proof-relevant eliminations (2026-12-22, from the r7 response) [the counterexample is checked correct, `reviews/semistrict-surface-heads-r7-analysis-check-2026-12-22.md` (PR 1994), which recommends the same rule: congruent where the conclusion is a property, rigid otherwise; its repair of the conjugated-evidence step (translate R-evidence to the intro of its projected field) is taken in].**

*The fact.* The researchers' answer to r7 (`conjectures/answered/semistrict-surface-heads-r7-analysis-2026-12-22.md`) refutes Q1 in dimension 1, for ≈ and for ≈_{AU}.
- A user scheme P(f) has a universal clause "∀δ : Π, f carries R", whose parameter telescope Π has an entry marked by a scheme Q, and whose result R is proof-relevant.
- Take a P-marked variable f. Consider the two instances inst(e, δᵢ), where δᵢ carries (S-coh′) evidence at a₀ = coh_{D, w→w}[…] (generic face a binary composite) and at a₁ = 1_d (generic face a variable).
- a₀ ≈ a₁ by clause (ii), and ≈ is a congruence in the evidence and in (S-∀) and (S-proj). So the projections Z₀, Z₁ of the two instances are ≈, and 1_{Z₀} inhabits Z₀ → Z₁ in T_≈.
- In T the instances are separated: an interpretation reads which kind of (S-coh′) evidence each δᵢ carries.

*Mechanism.* It is the opaque-head mechanism of `kernel-soundness.md` §42.1 again. A term former is congruent for ≈ in an argument where it has no action: inst(e, −) at a neutral e is a family of witnesses with nothing that relates its values at two parameters.

*Search for the same failure elsewhere.* The question is where a neutral output that is proof-relevant (not unique up to derivable `inv` cells) depends on an argument or evidence that ≈ can change. The kernel's sources of neutral evidence and opaque outputs are:

| Source | Proof-relevant? | Depends on a convertible argument? | Verdict |
|---|---|---|---|
| opaque definition o[σ] | yes | σ | the same failure; rigid under (O-i) |
| (S-∀) instance inst(e, δ) at neutral e | yes, if the result scheme is not a property | δ, evidence included | **the r7 counterexample** |
| (S-proj) π(t; e) at neutral e | yes, for a proof-relevant scheme | t, e | e neutral: t is a variable, or e is an instance (row above) |
| inst and π at the evidence that (opq-mark) gives for o[σ] | yes, if M_o contains a proof-relevant user scheme | δ, evidence included | **the r7 counterexample again** (o with arity (x, y, f : (x → y)^P), body f, mark P; unfolding o gives the variable case). So (opq-mark) evidence counts as neutral |
| (DES) t⁻ˡ, t⁻ʳ, λ_t, ρ_t | no: `inv` is a property scheme with contractible inverse data | t, e | safe: (FU) holds for DES |
| diagram marks in Cone/Tr_n, and leg marks of BREP | no: diagram variables may be marked `inv` only (spec §6.1) | θ, σ | safe. r7's "marked variables of Θ give marked p_t" is corrected to say `inv` |
| entries of positive contexts | no: the mark table allows inv, ps, mix, grpd_k, ⋆^{≤n}, linv_p only | the model | safe |
| FULL premise marks | no: property schemes only (spec §6.8, derivably unique) | h, c | safe |
| SUB profiles, gap marks, object marks | no: properties | — | safe |
| DESC, LOC-fib, truncation fillers (operation symbols) | outputs with (FU) | their premises | safe given (FU) (r7 Q2 (iii)) |

So the only places are opaque definitions and neutral eliminations of user schemes with proof-relevant results.

*The three restrictions, compared.*
- **(N1) Universal clauses only with property-scheme results.**
  - *Cost:* a user cannot declare a structure such as "every cell of this shape has a chosen adjoint" as a ∀-clause. It must be a property, or be stated as data in a context.
  - *Coverage:* it blocks this example. But it leaves the opaque case to a separate rule, and existential projections at neutral evidence still need to depend on a variable only.
- **(N2) Arguments of a former without an action are rigid for ≈, evidence included.** This means opaque definitions, and neutral eliminations of proof-relevant schemes (inst(e, δ) and π(t; e) with e neutral and the scheme not a property). Neutral evidence is that of a marked variable, of (opq-mark) or of (FULL-mark) (property schemes only), and instances and projections of neutral evidence. At a conjugation or a certificate, inst and π are computed (`mark-schemes.md` §9.6), not primitive.
  - *Cost:* the surface refuses a conversion inside such an argument. The user writes the transport, which for a declared scheme is (S-conj) along the comparison, followed by the scheme's own universal clause at the new parameter. Proofs that only use the *types* of these terms are unaffected, as for opaque definitions.
  - *Coverage:* one rule covers both known failures. It is the most general of the three, since it keeps all user schemes. Like (O-i), it reduces conservativity to Q1 with rigid formers allowed inside bodies, which is what r7 asks.
- **(N3) A coherent action on neutral eliminations,** supplied with the scheme declaration as naturality data, as (O-ii) supplies one for opaque definitions.
  - *Cost:* a new trusted rule per scheme, and its soundness is itself a case of the open Q1.
  - *Coverage:* it would lift the restriction where it holds.

*Decision: (N2),* stated as one rule with (O-i): **≈ is a congruence only in arguments where the former has a coherent action, and the arguments of a former without one are compared literally, evidence included.** The reasons: it covers both failures; it is the most general restriction (standard 4); and it needs nothing beyond the question already asked. (N1) is a special case of the effect of (N2) on schemes. (N3), like (O-ii), stays an open extension. r7 is revised in place to state the fact, this rule, and the general question for the restricted relation.

**Erased boundaries (2026-12-22, from the answer to the revised r7) [counterexample checked correct at argument level, `reviews/semistrict-surface-heads-r7-revised-analysis-check-2026-12-22.md`].**

*The fact.* The researchers' answer is filed as `conjectures/answered/semistrict-surface-heads-r7-revised-analysis-2026-12-22.md`. It refutes Q1 again in dimension 1, for ≈ and for ≈_{AU}, using only the right unit law at one arrow. No two distinct rigid applications are identified. The construction:
- A rigid application O[⊤, F_a, j, j, 1_j; b] depends on a 2-cell a only through the body of F_a = Full(⊤; y. a H). *(Since ledger S93 / PR 2444, FULL-form requires y to occur in the body.)*
  - **The counterexample survives with the body y ; a [in-house, 2026-12-23, argued].** Take the telescope Π = (k, u : ⊤ → k, a : (u ⇒ u)^H), so that a is a 2-cell between points. The body y ; a whiskers a by the bound point y : ⊤ → ⊤, so y occurs and FULL-form accepts it. Instantiate at a₀ : f ; 1 ⇒ f, with f : ⊤ → Y a point. That is still typed u ⇒ u only by the right unit law at one arrow.
  - The type of the body y ; a₀ is **inferred**, as y ; f ; 1 ⇒ y ; f, and is not displayed. So ingredient (b) below holds unchanged, and so do (a) and (c).
  - The raw interpretation reads a₀ off the body syntactically, so it still separates the two sides.
  - The constant body was never used beyond "a occurs in an undisplayed body". So **nothing changes in what the surface may identify**. The cure is still (D): FULL's body is written with its type, y. y ; a₀ : (y ; f ⇒ y ; f) H.
- A FULL body's type is inferred, not written, so the a in that body carries no record of its faces.
- A universal clause with telescope Π = (i, k, u : i → k, a : (u ⇒ u)^H) is instantiated at a₀ : f ; 1_y ⇒ f, which has type u ⇒ u only by conversion.
- Its result Z(a₀, e₀) no longer mentions u. So the result is a T-type, and its rigid arguments match literally, although the substitution that produced it is illegal in T.
- A raw interpretation reads the evidence constructors and separates the two sides.

*What it needs.*
- (a) A rigid former, either an opaque definition or a neutral elimination, applied to arguments that depend on a parameter. If the former had an action, the transported instance would give the result.
- (b) A term argument whose boundary is not displayed, here FULL's body. This is what lets the result of an illegal substitution be a T-expression.
- (c) An instance computed by substitution into a template, at a substitution typed only by conversion. A universal clause is one source, and it is not essential. The check (`reviews/semistrict-surface-heads-r7-revised-analysis-check-2026-12-22.md`, PR 2081) replaces it by an opaque map q : ⊤ → Z(a, hyp_a) over the same telescope, with body 1_⊤, in one block with O. That variant also refutes O2 of `kernel-soundness.md` §42.1. A BREP leg π_σ has the same form.
- (S-coh′) is not needed (the answer's §4.1).

*The candidate conditions, compared.*
- **(D) Displayed boundaries.** Every term argument of a former is written together with its boundary, as the arguments of a coherence already are. FULL's body is written x. c : A ms; a destructor of t : u → v displays u and v; and so on. Rigid applications compare these boundaries literally.
  - *Cost to the user:* none. The surface elaborates the boundaries, and T has unique typing, so in T the displayed boundary is determined, and terms with and without display correspond bijectively.
  - *Evidence displays its subject too (2026-12-22, `reviews/semistrict-surface-heads-r7-final-reading-2026-12-22.md`).* Evidence is written with the cell it is about and that cell's type, as spec §1.1's table already says. Without this, Q1 fails again in dimension 1: inst(hyp_α, δ) does not say at which type α is used.
  - *General form (2026-12-22, `reviews/semistrict-surface-heads-r7-general-condition-2026-12-22.md`).* An expression names the rule that builds it, with scheme, clause and certificate, and records every premise as a complete judgment. Then every judgment recorded in a T-expression holds in T. Leaving out the scheme alone already refutes Q1 in dimension 1.
  - *Why it covers the class:* in T_≈, a term typed by conversion now carries the boundary at which it was used. In the example, with the S93 body, the type becomes Full(⊤; y. y ; a₀ : (y ; f ⇒ y ; f) H) inside O. That is ≈ to the T-type's Full(⊤; y. y ; a₀ : (y ; f ; 1 ⇒ y ; f) H), by congruence of FULL. But O is rigid, so the two Z's are not ≈, and the surface no longer reaches a T-type.
  - *The display lemma (argued; corrected 2026-12-22, `reviews/semistrict-surface-heads-r7-displayed-boundaries-2026-12-22.md`):* under (D), if B is a type over Π and B[δ′] is a T-type, then the part of δ′ that B mentions *outside projections and instances that are computed under δ′* is typed in T, with marks forgotten. (The restriction in italics was added by the final reading: a projection at (S-intro) evidence is replaced by the supplied cell and drops its subject.) It gives nothing for the components and evidence that B does not mention: replacing those is Q1 itself for the rest of the telescope. An earlier version claimed a T-typed substitution into all of Π, which is equivalent to Q1.
  - This is the standard situation for conservativity translations. Winterhalter–Sozeau–Tabareau, "Eliminating reflection from type theory" (CPP 2019), need annotated syntax for the same reason.
- **(S) Universal clauses stable on their telescopes,** i.e. the clause term depends on Π only through formers with actions.
  - *Cost:* opaque definitions and neutral eliminations cannot be applied to Π-variables in clause terms.
  - *Coverage:* it does not cover (c)'s other sources. The check's opaque-map variant refutes Q1 with no universal clause at all. Requiring substitutions into rigid formers to be typed in T does not help either: it blocks that variant, but not the clause instance, which is not rigid.
- **(E) Elaboration with transports at each instance.** This is the shape of a conservativity proof rather than a restriction. It fails exactly at a rigid former that depends on the parameter, so it needs (D) or (S) anyway.

*Decision: (D)*, together with the rigidity rule. The check independently proposes the same repair: compare rigid arguments together with the types they are used at, with every subterm's type displayed, under binders and in evidence. Its limit is that the separation reads O's evidence argument, so it uses r7's convention that evidence is part of the term. It is the only one of the three that is uniform over every source in (c). It costs the user nothing, and it changes T only up to a bijection of terms.

*Should the kernel write the boundaries?* Yes. It is CaTT's own style, where coh_{Δ,A}[σ] passes every face through σ, and T loses nothing by it. The spec should state (D) as the raw syntax of FULL's body and of the destructors and lifts. That is a spec edit for the thread that owns the kernel's syntax. r7 is revised in place to state (D), to give this failure as a known fact, and to ask Q1 with (D).

**Design after the fourth answer: faithfulness modulo unfolding (2026-12-22) [design proposal, from the coordinator's suggestion; the (S-∀-nat) rule is unchecked].**

*The fourth answer* (`conjectures/answered/semistrict-surface-heads-r7-display-analysis-2026-12-22.md`, under check by "Review the Rocq port") refutes Q1 as quantified, using a further pure mark rule of its own design. The rule has a generic premise over f : W → W, and uses its specialization f := 1_W in a second premise, where i ; f and f ; i become literally equal. The case of the fixed kernel stays open.
- No kernel rule has that shape: a generic premise, its specialization at an identity in another premise, and a conclusion that records neither. (FULL-uni) and (FULL-mark) specialize FULL's body, but their evidence displays the body (D). The derived comparisons of (FIB-tr), (G-abs)'s β_t, (GLB), (GRPD-intro-rel) and (INV-pt) either display the generic premise or have no specialization.
- **Correction (check by "Review the Rocq port", `reviews/semistrict-surface-heads-r7-display-analysis-check-2026-12-22.md` §5, PR 2148).** The statement above, that no kernel rule has that shape, is wrong. BREP/INIT has it. A bound body c over Δ is checked generically, its specialization c[σ] at a model appears in the cone cell, and c itself is not recorded there. The check's example puts an opaque head K inside the body and fills its argument by conversion. At the model (B, b, 1_B, ru_b·ℓ) the conversion's two sides become literally equal. So Q1 fails for r7 as written with no further rules.
- **Under the unfolding design** that example's conclusion becomes trivial, because K unfolds to its body. But the mechanism does not need opaque heads: a generic premise checked by conversion, followed by a specialization that erases the conversion. The step the proof needs is that the elaborator can carry the transport through such a specialization:
  - The elaborated body is c′ = c ∘ κ, where κ = coh_{Δ, w → w′}[τ] is the A/U/D₀ comparison that the conversion used. Its specialization is c′[σ] = c[σ] ∘ κ[σ].
  - **Collapse lemma (argued, unchecked).** If w ≈ w′ by A, U and D₀ and w[σ] = w′[σ] literally, then κ[σ] is joined to the identity by a coherence cell of T.
    - Reason: A never collapses, since bracketing survives substitution. A U- or D₀-difference collapses only where σ sends the variables at the difference to identities 1_t.
    - So κ[σ] is a pure coherence applied to the disks of those t, which is a pasting context. There any two parallel coherence terms are joined, by contractibility of the free ω-category on a pasting context.
  - With that, c′[σ] ⇝ c[σ] is an invertible cell. Every former downstream has an action, since nothing is rigid in the unfolding design. So the transport goes through INIT's and BREP's specialized premises: the cone cell, and β at a model.
  - **Checked** (`reviews/collapse-lemma-check-2026-12-22.md`, PR 2162): the lemma holds in every dimension for **pure** conversions, by a sharper proof.
    - Every unifier factors through the most general unifier π. So loops and formers sit in the remainder and cannot cause a collapse.
    - π sends each disagreement variable to an identity. A and D₀ never collapse, because their sides have distinct coh heads at the disagreement. Pure U fails the occurs check.
    - P/π is again a pasting context, and there a variable-form coherence joins coh_P[π] to the identity.
    - Step 2 is tested (same review §3, PR 2188). 643 convertible pairs in dimensions 1–2 were enumerated, and 104 of them unify. The wording is corrected: moved cells go to unit words (empty normal form), not to identities, because f ↦ 1;1 occurs. With that wording and identification of faces, no pair falls outside. Proposition U1 proves dimension 1 and is ready for Rocq. Dimension ≥ 2 is argued, and repeated whisker words are still open.
  - **Not covered, added to what is left:**
    - (a) a conversion under a former, where the elaborated comparison is the former's action along κ, and collapsing it needs (C2′) compatible with the join, which is (B′);
    - (b) conversions in the subjects of proof-relevant evidence, which need conj(κ[σ]; e) ≅ e when κ[σ] ≅ 1. That is reflexivity of (S-conj)'s transport, which spec §3.9 does not state. Property schemes and `inv` are fine.

*What every counterexample used as a generic head.*

| Round | Head that reads convertible data | Removed by unfolding? |
|---|---|---|
| (O-i) motivation, o[(f;g);k] vs o[f;(g;k)] | opaque o | yes: the body's action transports |
| 1 (neutral instances) | inst(hyp_f, δ) at a P-marked **variable** f, proof-relevant R | **no**: no opaque definition is involved |
| 2 (erased boundaries) and its opaque-map variant | opaque O (body ⊤), reading evidence labels | yes: O unfolds to ⊤ |
| 3 (unnamed schemes) | opaque O reading an instance | yes |
| 4 (specialization) | opaque O (body ⊤) reading evidence constructors | yes, and its further rule is dropped anyway |

*The statement.* If the surface derives Γ ⊢ t : A, the kernel derives |Γ| ⊢ t′ : |A| for some t′, where |−| unfolds opaque definitions. Then opaque applications need not be rigid: ≈ is a congruence in their arguments, and elaboration transports along the body's action. That action exists because every actual body is a kernel term.

*What opacity keeps and loses.*
- The surface typing of a client does not read bodies, since ≈ is syntactic. So a client is accepted for every body, and only its elaborated kernel term depends on the body. Changing a body cannot make a client fail, provided every former that a body can contain has an action. Neutral instances (round 1) are the one exception, which the next rule removes.
- What is lost is kernel-level opacity. The kernel term of a client is checked against the unfolded body, so the kernel cannot check a client once and reuse it for all bodies. The surface-level refactoring guarantee of `opaque-definitions.md` (vignette 20) is kept.

*The remaining generic head: neutral instances of user schemes.* A marked variable has no body to unfold. Quantifying over its actual instances would be a statement about closed substitutions only, which is far weaker than conservativity. Instead, give the instance an action:
- **(S-∀-nat)** For a universal clause ∀ δ : Π, s carries R, and a cylinder δ ⇝ δ′ in Π (with evidence for its marked entries), there is a cylinder inst(e, δ) ⇝ inst(e, δ′) of R-evidence over s's action, given as a lift in (FULL-lift)'s pattern.
- *Soundness (argued):* a universal clause is interpreted as a section of R over the ∞-category of substitutions into Π, so it is functorial in δ.
- Round 1 then fails. δ₀ ⇝ δ₁ is a cylinder in T, because both evidences are (S-coh′) at coherences related by coherence cells. So Z₀ → Z₁ is inhabited in T.
- With (S-∀-nat), no rigid former is left.

*Compared with the alternatives.*
- *Property evidence compared only by subject and scheme* removes the separations of rounds 2–4. But it keeps opaque applications rigid, so the surface would still not be strict inside them, and (O-i)'s motivation stays. It is a partial fix.
- *Literal comparison* is what the user sees now: strictness stops at opaque arguments and at neutral instances. Four rounds were spent on its edges.
- *Unfolding plus (S-∀-nat)* gives the user strictness everywhere. The proof then needs only actions (item 6, now including (S-∀-nat)), (FU), (B′) and the remaining cases of (G).

*Independent check* (`reviews/faithfulness-modulo-unfolding-check-2026-12-22.md`, PR 2149): the design is right, under four conditions, which are adopted.
- **C1.** (S-∀-nat) is stated for invertible cylinders only, with (S-conj)'s scope of soundness. Along a lax change the R-structures need not be related. Add a canonicity list: at (S-coh′), certificates, conjugations, DES forms and Trunc fillers it reduces by a comparison cell. It is a new rule, not derivable now, since (S-∀) instances are syntactic.
- **C2.** Gap marks and the bare object atom do not move along changes, so (opq-mark) exports of them, and arguments carrying them, need separate handling.
- **C3.** No lemma name is a rigid head. The fillers of (T-init) and (T-hom-pt) are terms and not operation symbols of the kernel. Where one is exported as an opaque definition, unfold it.
- **C4.** The kernel has no user mark rules; certificates are derivations.
- **Attack on the design** (`reviews/faithfulness-modulo-unfolding-attack-2026-12-22.md`, PRs 2152, 2157). No counterexample was found for the fixed kernel without opaque definitions or neutral proof-relevant instances. That was a search, not a proof, and (B′) is the likeliest place for one. On (S-∀-nat):
  - (1) The cylinder of parameters must also compare the evidence at proof-relevant marked entries of Π, not only give `inv` cells. The spec draft requires this.
  - (2) One level is not enough. It needs (C1)–(C5) in every dimension, a block per dimension, and (C4) is the hard case.
  - (3) mark-schemes Theorem 9.5 reads the ∀-component as a plain product over instances, which does not validate the rule. The tower semantics and the Agda towers need a *natural* ∀-component.
- **Collapse lemma, attack:** it holds for a single coherence, by unifying w and w′ over Δ first. If the unifier's context is again pasting, κ is trivial there, and loops in the substituted terms do not matter. For 1-cells with A and U, the unifier sends letters only to closed trees of identities (29,023 pairs tested). Open: the unifier claim in dimension ≥ 2 with D₀, and conversions made of several coherences with formers in between, which is (B′).
- **New obligation (E-act):** the formers' actions along changes of evidence. *Status (in-house, 2026-12-22, argued):* evidence enters a former in one of two ways. (1) As the evidence of a marked argument, where a change of evidence is a conjugation (S-conj) or an (S-∀-nat) comparison. (2) As the premise of a lifting rule, where FULL-uni, SUB-uni and (tr-cc) read a mark judgment, not its evidence. For property schemes the two pieces of evidence are joined by the property's uniqueness, so the former's lifting rules transport along the join, as at a change of a term argument. For a proof-relevant scheme, a change of evidence comes only from (S-conj) or (S-∀-nat), and the action is the lift at the conjugated input. Open: writing this out for BREP at a marked entry of Θ (only `inv` is allowed there, so (1) with a property) and for DESC's κ_v (`inv`, a property). Both cases reduce to property evidence, so (E-act) is expected to follow from (FU) for those formers.
- Every filed counterexample, from r1 through the fourth answer, is blocked or out of scope (its §3 table). The only opaque-free variant is a neutral instance inside a BREP body. (S-∀-nat) blocks it, so unfolding alone is not enough, but unfolding plus (S-∀-nat) is. "Accepted for every body" restates conservativity of the unfolded kernel and is not an extra fact.

*Recommendation.* Adopt faithfulness modulo unfolding and (S-∀-nat). Remove rigidity, and with it the literal-comparison parts of (D). Keep (D) itself, since it costs nothing. State Q1 for the fixed kernel. Before any new request, attempt the remaining steps in-house.

## 11. What is left for faithfulness of the surface, after (CYL-ind) (2026-12-22)

> **Superseded as the statement of the result by `surface-faithfulness.md` (2026-12-23),** which has the theorem, the proof outline, every input with its reader and status, and what is open. This section is kept as the record. Three rows below have changed. Row 2: the collapse lemma follows from follow-up §3.1 without a unifier (§3.1 there, unread). Row 3: (CYL-ind) covers only changes of parameters, and changes under binders and of index contexts are separate (§3.2 there). Row 8: moot, since S97.

**The theorem.** For A, U, D₀ and clause (ii), over the whole two-tier kernel T with opaque definitions unfolded (design-decisions §19; `rocq/Kernel/Names.v` kernel_conservative), take a ≈-derivation. Elaborating it by inserting `inv` cells gives a T-derivation, and any two elaborations are joined. So T_≈ adds no inhabitant and no identification.

**Since (CYL-ind) is in the spec** (spec §3.9, PR 2256), the actions of formers along `inv` cylinders are rules. So are their higher laws, (C1)–(C5), and the naturality of ∀-instances. Several steps below change status because of this.

| # | Step | Status | Within reach here, or open? |
|---|---|---|---|
| 1 | **Pure inhabitation** (A, U, D₀, clause (ii)) in every finite context | known: AU answer (`wide-au-surface.md`), WD, clause (ii) in V_∞ (§9) | done |
| 2 | **Collapse lemma** (one step whose ends become literally equal), plus follow-up §3.1 for loops of pure conversions (contractible pure comparisons, with its conditions) | **dimension 1 complete**. Proposition U1 is machine-checked for every signature with no axioms (`rocq/UnifierCollapse.v`, PR 2276). The repeated-whisker sub-case is closed when a surviving generator lies below it. Step 3 is corrected: P′ is the substituted context Γ′, not a sub-context. In dimension ≥ 2, that Γ′ is pasting is argued and tested on every enumerated context (`reviews/collapse-lemma-check-2026-12-22.md` §4), but not proved for fully collapsed subtrees, identity arguments or boundary slots | within reach: prove Γ′ pasting in those three cases |
| 3 | **Actions of formers along `inv` cylinders**, old item 6 and (E-act) | now a rule, (CYL-ind). Its soundness: gluing case `kernel-soundness.md` §46.3 (checked, PR 2230 and the final-text check); naturality on cores §46.4 for BREP with an open body and for ∀-clauses (argument, resting on Theorem R) | depends on **Theorem R** (§14), a sketch being written out by "Prove the whole kernel sound" |
| 4 | **(B′)**: conversions under a former; the collapse lemma's case (a) | **reduced** to (CYL-ind) at level 2 (argued here, below) | within reach: write out and have checked |
| 5 | Reflexivity of (S-conj) transport; the collapse lemma's case (b) | **closed**: conj(1; e) ≈₁ e is comp | done |
| 6 | **(FU) at changes of parameters** (BREP at changes of Δ, companions, nested μ, FULL and SUB at changes of L, c, π) | **reduced** to (FU) at fixed parameters (argued here, below). Fixed-parameter (FU) is each former's universal property: initiality for BREP and μ, (FULL-lift), (SUB-cons) with Proposition U, contractible (DES) data | within reach: check the reduction; list fixed-parameter (FU) per former with citations Also **(TR-coh)**, which is fixed-parameter (FU) for the lift structure of Fib(S). Any two parallel invertible cells between pastings of transports, over joined base cells, are joined, because cocartesian lifts are unique (PR 2318 §4). |
| 6′ | (FU) for **planar substitution and gap marks along a moving profile** | not covered by ind, since (CYL-ind)'s side condition excludes gap marks at moving positions | **open**; next in-house attempt: through `mix` being replete (spec §3.9, ind carries `mix`) |
| 7 | **(G)**: comparisons of computed shapes over looped indices | **Settled at generic γ** for Cone, Tr_n and Desc^μ at every μ: by G1 for Cone and Tr_n over unmarked indices, given (K-mark), (T1) and (T2); by the cocone route for Desc^μ (PR 2318 §4, checked in `reviews/desc-cocone-route-check-2026-12-22.md`, PR 2343, where (TR-coh) is an instance of (tr-lift) and the transport choice is not needed); and by Lemma M for marked indices. **Open at other γ**, for all three formers. G1 is proved over Cone(Γ; c) with γ the identity. At γ(w) = a ∗ a, with a a 3-cell scalar, there are invertible loops at p_w that are not null. So the argument must be about the one loop p_κ ; q⁻¹, not about every loop. (G) is not refuted. **Update (PR 2368):** the counterexample is confirmed: at γ(w) = a ∗ a, the invertible loops at a cone value include π₂(ℝP²) = ℤ. But the surface only produces loops p_κ ; q⁻¹. For Desc^μ, Theorem P with Lemma F (checked, holds) reduces those to loops of word conversions of γ(w), which follow-up §3.1 makes null. The non-null classes come from Eckmann–Hilton moves, which ≈ excludes. So for Desc^μ, (G) at arbitrary γ is **argued in the models but not derived in the kernel**: a kernel form of (T), §5.2's cylinder h, is missing for the spec's pullback form. **Update (PR 2426, `cylinder-contraction.md`, argued, unchecked):** Theorem K builds §5.2's cylinder h in the kernel, over any finite index, from terms of W. So for data in the **cylinder form**, (G) at arbitrary γ is argued in the kernel, with no input (E). What remains is (T), the passage to the spec's **pullback form** (§3 there). | **Owners at arbitrary γ** (settled by SID, 2026-12-22): the loop argument for Cone and Tr_n, and then the kernel form for Desc^μ, belong to "Verify coherence for homwise Steiner diagrams". The cylinder route's own inputs belong to "Find unbiased rules for the kernel". As of PR 2426, the kernel cylinder h (Theorem K) is done there, argued and awaiting a check, and (E) is no longer needed. Still open there: (T) for the pullback form, and Lemma F as stated for cylinders. That thread does **not** also carry Lemma F over to cones, so the work is not duplicated. The normalization argument (N1)–(N3) belongs to SID. Whether a user can write the non-null scalar case: "Build comparison cells for closed binders" |
| 8 | Neutral proof-relevant ∀-instances (round 1) | blocked by (S-coh₁) plus Theorem 9 (PR 2233) | Theorem 9's full check, S89(f), owned by "Find unbiased rules for the kernel" |
| 9 | Rounds 2–4 (erased boundaries, unnamed schemes, BREP/INIT shape) | no counterexample in the fixed kernel (attack, PRs 2152, 2157). They are instances of the theorem, not separate steps | covered once 2, 4, 6 and 7 are done |
| 10 | **Assembly**: elaboration plus coherence gives the theorem | not written | within reach once 2, 4, 6 and 7 are done |

**Step 4, (B′), reduced to (CYL-ind) [argued, unchecked].**
- A conversion κ inside the argument of a former F is elaborated as F's action along κ, namely ind(A_F; 1; …, κ, …).
- When a loop of such conversions collapses, the collapse lemma gives an `inv` 2-cell Θ : κ ⇒ 1 between cylinders.
- (CYL-ind) one level up, at the type of comparisons between the actions along κ and along 1, compares F's action along κ with F's action along 1 over Θ. Its base point is the identity.
- F's action along 1 is joined to the identity by comp.
- So the compatibility of (C2′) with the join, which is what (B′) asked for, is ind at level 2 followed by comp. No new property of bodies is used. The gap that r7 Q3 (B) named came from actions being computed from bodies. Under (CYL-ind) they are not computed from bodies.

**Step 6, (FU) at changes, reduced to fixed parameters [argued, unchecked].**
- Let x and y be two outputs of F over a change c of its parameters. If both are terms over the variable cylinder, that is, outputs given uniformly in (δ′, c, q⃗), take A := (x → y) over E_δ.
- Its base is a cell x[δ, 1, refl⃗] → y[δ, 1, refl⃗]. That cell is (FU) at fixed parameters.
- (CYL-ind) then gives the comparison over every c, and its higher data come from ind at the next levels. Uniqueness up to contractible choice follows the same way, by ind on comparisons of comparisons.
- Outputs that are only defined at literal changes, and not uniformly, are the computed shapes of step 7.

**Step 7, (G), possibly bypassed [proposal, to check first].**
- (G) arose because a conversion in Cone's, Tr_n's or Desc^μ's index argument γ was elaborated by the **computed** change of the shape, generator by generator. That computed change has to be glued over loops.
- Instead, elaborate it by the former's action along the cylinder γ ⇝ γ′, which is ind, uniform and needs no gluing. Then (G) is needed only if ≈ also relates parts of the computed shape that are not substitution instances of conversions in γ. That is the "downstairs" case of the (G) reduction above, an ℓ-like identification.
- So the first question is whether ≈ on Cone(Γ; γ) can relate terms across generators other than by conversions of γ. If it cannot, (G) is unnecessary. If it can, those identifications are the real content of (G) for Desc^μ and marked indices.

> **Checked 2026-12-22 (`reviews/computed-shape-case-split-check-2026-12-22.md`): the case split below does not remove (G).** Two kinds of conversion are missing: in the presentation of the index itself, and under a former inside the shape (both repairable). More importantly, the split sorts single steps, while (G) is about loops that go out by an index conversion and back by a word conversion. Steps 2 and 3 do not cover such a mixed loop, and it occurs already at associativity. ≈ does relate a chosen head to a non-head (P(f ; 1_y) ≈ p_f), which is harmless once Π is unfolded. So (G) stays: settled for Cone and Tr_n over unmarked indices, **open for Desc^μ and marked indices**, where it reduces to index steps of dimension ≥ 2 such as (D₀) (that reduction is unchecked).

**Step 7, first in-house attempt (2026-12-22) [argued; checked, see the box].** A computed shape value, such as Cone(Γ; γ), is a term built from three things: coherences, the former's own chosen heads Π(Q, B) applied to substitution instances, and the terms of γ. So a ≈-step inside such a value is one of three kinds.
- (i) A conversion inside a term of γ. This is elaborated by ind along the cylinder γ ⇝ γ′ (step 3).
- (ii) A pure conversion among the coherences, including the "downstairs" identifications across generators that (G) worried about. A loop of these is null by the collapse lemma (step 2). That lemma is about pure conversions in any context, so loops and identity boundaries in Γ are inside its scope, as the most general unifier argument shows.
- (iii) A conversion in the arguments of a chosen head Π(Q, B). This is again a conversion in a substitution instance, so it is (i) or (ii) at a smaller term.

If this case split is complete, **(G) is not a separate step**. It reduces to steps 2 and 3 for Cone, Tr_n and Desc^μ alike, over every finite index. The one place that needs care is marked indices, where a chosen head's argument can carry evidence. That is (i) with a comparison q, given by refl and (S-coh₁).

*What to check.* Whether ≈ can relate a chosen head Π(Q, B) to a term that is not itself a Π application. The surface's clause (ii) and the (G) reduction's "upstairs case" suggest not. If it can, that step is the real content of (G).

> **Checked 2026-12-22 (`reviews/shape-unifier-reduction-check-2026-12-22.md`): right in outline for one step at a time, but (G) for Desc^μ does not yet reduce to the one statement below.** Missing: (1) chains of steps whose ends agree while no single step is compatible, where R/π need not be pasting; (2) chains with no common pasting scheme (scalars), which need a replacement for G1 and not HSS; (3) with marks, "HSS" has to be restated, since discrete cores fail and every Desc^μ shape has the `inv` cells b_v. Also, factoring through π is modulo ≈ and does not follow from the collapse lemma; it is argued there for index dimension ≤ 2. (R, b, c) is not pasting (harmless).

**Step 7, second attempt after the check: the missing join by ind, and by the most general unifier [in-house, 2026-12-22, argued, unchecked].** Let κ : w → w′ be an index step, with the shape's action p_κ and a word conversion q between P(w) and P(w′). In the check's terms, a step is *compatible* if q exists already over Shape(R), where R is the step's pasting scheme.
- **ind closes compatible steps, with no apex.** Treat "p_c and r(c) are joined" as a family over the cylinder (b, c : w ⇒ b).
  - (R, b, c) is not a pasting context, since c is an `inv` cell with a free end b, but this is harmless: only Shape(R, b, c)'s cell P(c) is used, and the join at c = κ is made over Shape(R). Shape(R, b, c) contains the cell P(c). So the pure comparison r(c) : P(w) → P(b) through P(c) is a family over the variable cylinder.
  - At c = 1, r(1) is joined to the identity, and comp joins p_1 to the identity. So (CYL-ind) gives p_c ≅ r(c) for every c.
  - At c = κ, r(κ) and q are pure comparisons with the same ends over Shape(R), so follow-up §3.1 joins them.
  - Shape over a pasting R is a join with a point (Cone, Tr_n) or a Gray cylinder (Desc^μ). For Cone and Tr_n this closes compatible steps without G1's apex. For Desc^μ it already needs the open statement (HSS for its shapes, restated with marks) at π = 1, so it does not yet cover Desc^μ.
- **ind does not reach incompatible steps.** There q exists only at substitution instances σ where the two values collapse. At a variable end b there is no q, so q is not a family over a cylinder. This confirms the check.
- **The most general unifier does reach them.** This is the collapse lemma's technique.
  - P(w)[σ] ≈ P(w′)[σ] exactly when σ unifies the parts that disagree, and every such σ factors through a most general unifier π.
  - So q is defined uniformly over R/π, and the step is compatible over R/π.
  - The collapse lemma shows that R/π is again pasting when π sends the moved cells to unit words. Then, if Shape(R/π) satisfies HSS, p_κ[π] and q are joined over it, and so after any further substitution.
- **So (G) reduces to one statement:** *Shape(R/π) satisfies Theorem HSS, for R the pasting scheme of an index step and π the most general unifier of its two shape values*, for Cone, Tr_n and Desc^μ, marks included.
  - For Cone and Tr_n, R/π is pasting, so the shape is a join of Steiner complexes, and the statement holds.
  - For Desc^μ, it needs HSS for Gray cylinders over pasting R/π with the boundary identification and marks. That is the check's first need (§4 there), now stated only at the shapes where it is used.
- *Another route for Desc^μ, 2026-12-22 (`reviews/hss-quotient-cylinders-2026-12-22.md`) [argued, unread].* For the cylinder with invertible transversals, the hom from (x, 0) to (y, 1) is the index's own hom from x to y, over **every** finite index. Setting the transversals to identities then turns a mixed loop into a loop of word conversions, null by follow-up §3.1. No unifier or pasting quotient is needed. Open: the kernel form at d ≥ 2, where the datum is a map out of the pullback B_v ×_{γ(x)} E_x (it holds in the models, §5.1 there; route in §5.2). For arbitrary quotients HSS is false (all four edges of a square).
- *To check:* that shape values unify through P's recursion as words do, and HSS for the Desc^μ shapes over pasting R/π.
- *Kinds (a) and (b) of the check:* (a), a change of the presentation, goes through a weak identity Θ ⇝ Θ′ (`r222-full-kernel.md` §§4.8–4.9), leaving kind (i). (b), a conversion under a former inside a Desc^μ shape, is step 4.

> **Correction and structure (2026-12-22, `reviews/g-loops-structure-2026-12-22.md`, PR 2373, argued).** In the second attempt's unifier step, Shape(R)[π] is **not** Shape(R/π). Legs over collapsed variables stay free: for example, p_k is an endo-cell of p_z when k ↦ 1_z. So HSS over Shape(R/π) is cited at the wrong context. The structure of the loops:
> - *Lemma W.* The word part of a (G)-loop is trivial at every diagram, so a (G)-loop is determined by p_κ.
> - *Lemma O* (this is (N1)–(N3) made precise). If w ≈ w′, then P(w) and P(w′) have the same separators (interchanger heads) in the same order, and the same occurrence sequence in each block. They differ only by shifts of separators past blocks.
> - *Lemma S, from O.* Only unit collapses identify values. Collisions such as a ∗ a never do, so every γ reduces to its unit collapse π_γ, and the scalar case is a generic instance.
>
> The open residue is **(G-U)**, at unit-collapse diagrams. My normalization attempt now aims at Lemma O: a proof for every admissible Π and every dimension, plus an enumeration up to dimension 3.

**Convention (LF) adopted (2026-12-22, SID; spec §5.4.2).** Every chosen cell of every shape whiskers by the left-first linearization of its pasting tree. It costs the user nothing, since chosen cells are the kernel's own and are never supplied by a user. It is deterministic, stable under substitution, and gives equal whiskers for ≈-related heads. So Proposition C of `reviews/g-loops-lemma-o-2026-12-22.md` holds, and Example X cannot arise, whatever test 1 finds for arbitrary Π. (G) at non-generic γ then needs no argument about arbitrary Π, only Lemma T, read on (NF′) trees, and Lemma S. A chosen cell supplied from outside, which no current rule allows, would be checked syntactically against (LF).
**(LF) can always be met: argument [in-house, 2026-12-22, argued, unchecked].** In two-tier L there are two tiers of side-by-side cells (spec §2, "L (two-tier)"), and they behave differently.
- **Across an object** (α in 𝒦(x, y), β in 𝒦(y, z)), interchange is **directed**: χ_{α,β} : (f ◁ β) ; (α ▷ g′) → (α ▷ g) ; (f′ ◁ β) is accepted and its reverse is not. In 𝔉, a free Gray-enriched category, the two forms are **different cells**. So in a chosen cell whose type is fixed, the form at each crossing is forced by the type, which is the lax orientation. No convention is involved, and none can be imposed.
  - *Consequence for Example X:* as stated, with α : f ⇒ f′ and β : g ⇒ g′ composed across y, its h and h′ are not equal in L's 𝔉. Let w ≈ w′. ≈ is sound in 𝔉 ((A), (U) and (D₀) hold in Gray-enriched categories), so P(w) and P(w′) have the same image. If Lemma T aligns their whiskers, then two aligned whiskers h and h′ at the same position would give different images, since Gray normal forms distinguish them. So **Example X cannot occur across an object, for any admissible Π.** *The step owed to PR 2450 §5, point 2: uniqueness of the factor list [in-house, 2026-12-23, argued, unchecked].* Equal images are not enough by themselves, so here is the list form.
  - *Setting.* Π's type and its pasting live over a **pasting context**, the generic scheme. There 𝔉's homs are Gray tensors of loop-free unital Steiner complexes, which are again loop-free (Steiner, *Omega-categories and chain complexes*, 2004, tensor products of loop-free bases). The atoms are whiskered generators, so basis elements such as α ⊗ g. A cell is determined by its support (support-determines-cells, spec §2.2).
  - **(U)** Two factor lists of one cell over a pasting context have the same atoms, since they have the same support. They are two linear extensions of the flow order on those atoms. Any two linear extensions of a finite poset are joined by swaps of adjacent incomparable elements. Two incomparable atoms that are adjacent lie in one hom, so they are swapped by the intra-hom interchange equation.
  - **Correction (PR 2474, `reviews/g-loops-all-shapes-2026-12-22.md` §7; agreed).** (U) is right only for the **top-dimensional** factors. Support fixes the top-dimensional atoms of a cell, but not where a lower-dimensional factor stands. An across-object interchanger χ : h′ → h can stand before a whiskered layer, which is then whiskered by h, or after it, which is then whiskered by h′. The two composites are equal by naturality of χ, which is an equation in 𝔉. So "the form is forced by the type" fails for the **position** of χ, and Example X can occur across an object, unless the position is fixed. The repair is the position rule **(LF-χ)** of spec §5.4.2: every χ stands as late as possible. With (LF-χ), the claim below holds for the crossing forms that are left.
  - *Across an object.* The two orders of a crossing do **not** have the same atoms. h has α ⊗ g and f′ ⊗ β, while h′ has f ⊗ β and α ⊗ g′. In a pasting context f ≠ f′ and g ≠ g′ as basis elements, because a pasting context has no endo-cells. So aligned whiskers with the same image have the same orientation at every crossing across an object, and differ only by intra-hom swaps. This is the step the argument above needs.
  - *Scalars.* Under a substitution γ into a context with scalars, h and h′ can have the same **value**. For example, if α and β are endo-cells of hom-dimension ≥ 2 on identities, Eckmann–Hilton in the strict hom identifies them. That is a collision of values, not of terms. ≈ has no interchange and no Eckmann–Hilton, so it never identifies the two terms, and Π is always chosen over the generic scheme, where (U) applies.
  - *Still to check:* the flow-order description of the factor lists of a cell in a loop-free unital Steiner complex (Steiner 2004, §§3–4). In dimension 3 the same conclusion should also follow from Forest–Mimram's rewriting system for Gray categories (*Rewriting in Gray categories with applications to coherence*, MSCS; arXiv:2109.05369).
- **Inside one hom**, interchange is an equation in 𝔉, and the side condition is plain CaTT's. There both forms are the same cell of 𝔉, and **coherences between them are accepted in both directions**, at every dimension. This is the tier where a Π could pick either form, and where (LF) chooses.
  - *Construction.* The type S → T of the chosen cell is fixed, and S may contain the user's own right-first pastings. Let S_LF and T_LF be S and T with every intra-hom side-by-side pasting rewritten to left-first form. Take RC's filler F_LF : S_LF → T_LF over the join context, which exists in every dimension (ledger B19). The intra-hom interchange coherences ι_S : S → S_LF and ι_T : T_LF → T are accepted. Then Π(h) := ι_S ; F_LF ; ι_T : S → T. Its interior is left-first, and its ends are the prescribed ones. *(Typing corrected after the check in `reviews/g-loops-all-shapes-2026-12-22.md` §5, PR 2450, which found both (LF) proofs right with this fix.)* The internal pieces of a cut-translation composite are treated the same way, one at a time, from lower dimension up.
  - This adds only coherence atoms, inside chosen cells the user never writes.
- *So (LF) is restated as:* **at every intra-hom side-by-side pasting, a chosen cell uses the left-first form.** Crossings across objects keep the form that the lax type forces. Spec §5.4.2 is to be corrected to say this.
- *To check:*
  - the Gray normal-form claim, that aligned whiskers with the same image in 𝔉 differ only by intra-hom interchange;
  - that Lemma T's alignment is the one used here.

  Test 1 of PR 2384 (realise Example X) should then find nothing across objects. It should be rerun with α and β side by side inside one hom, where (LF) is what excludes the example.

**(LF) is compatible with (N′) [in-house, 2026-12-22, argued, unchecked].** (N′) is the weaker description of cone values that suffices for (Red) (`reviews/desc-cocone-route-check-2026-12-22.md` §4.5).
- First choose F for the head h as §4.5 step 2 allows: one whiskered layer for each top word, so p_X occurs once.
- The (LF) construction above takes Π(h) := ι_S ; F_LF ; ι_T, with F_LF chosen in this way. ι_S and ι_T are intra-hom interchange coherences over the scheme of h. They act on the boundary of F and do not touch its interior.
- So p_X still occurs once and whiskered. The new factors are coherence heads over the scheme of h, and none of them is ≈ to another factor, since their heads differ. They depend only on h. That is (N′) with a longer prefix and suffix.
- **So the RC output, as (LF) chooses it, meets (N′), and (LF) needs no further clause.** The compositional clauses (LF-P) in spec §5.4.2 are kept only as one admissible instance.
- *Other sink shapes.* `reviews/g-loops-all-shapes-2026-12-22.md` gives (N_S), the form of top values for every sink shape. For Tr_n it also has distributor separators D(z; X, Y), because whiskers by cells of dimension ≥ 2 are inert. The argument above uses only that the added factors are coherence heads over the scheme of h, depending only on h. Separators are of that kind, so it should carry over.
  - *To check:* (N_S) against the actual chosen cells of Tr_n, together with this argument.
  - The co-shapes use the O-image of (LF) (spec §5.4.2).

**(NF), the normal form of V_∞'s cells (2026-12-22) [in-house; asked by `reviews/g-loops-lemma-o-2026-12-22.md`; argued, unchecked].**

*Setting.* Words are built from variables, identities, vertical composition and whiskering (r7 §3). Vertical composition ∗ₖ joins two (k+1)-cells. Whiskering u ∗ⱼ a or a ∗ⱼ u has one argument u of dimension j + 1, below the other's. V_∞ is the free algebra modulo (A), (U), (D₀) and clause (ii) at schemes. (D₀) distributes whiskering by a **1-cell** over ∗ₖ for k ≥ 1, on both sides.

**(NF) as stated in PR 2384 holds in dimension ≤ 2 and fails in dimension 3.**
- *Dimension ≤ 2.* Every whisker of a 2-cell is by a 1-cell, so (D₀) pushes all whiskers onto atoms. A top cell is then a ∗₁-sequence of whiskered atoms u ∗₀ a ∗₀ v. This is the free sesquicategory's normal form.
- *Counterexample in dimension 3.* Take a 2-cell θ and 3-cells α, β, composable along their 2-cell boundaries, with θ whiskered along a 1-cell: θ ∗₁ (α ∗₂ β) against (θ ∗₁ α) ∗₂ (θ ∗₁ β). They are equal in every strict ω-category, since whiskering is functorial. But (D₀) covers only 1-cell whiskers, and (A), (U) and (ii) do not relate them. So in V_∞, θ ∗₁ (α ∗₂ β) is **not** a sequence of whiskered atoms.

**(NF′), the form that does hold, in every dimension.** A cell is an iterated identity on a point or on a cell that is not an identity. A normal n-cell that is not an identity is a finite, nonempty ∗_{n−1}-sequence of **blocks**. A block is one of:
- u ∗₀ x ∗₀ v, for an atom x and normal 1-cell words u and v, each possibly empty. An atom is an n-dimensional variable, or a coherence instance coh_{Q,B}[σ] that is not trivial by (ii). For n = 1 both words are empty.
- a **j-whisker** θ ∗ⱼ N ∗ⱼ θ′, for 1 ≤ j ≤ n − 2, where θ and θ′ are normal (j+1)-cells and not identities, one of them possibly absent, and N is a normal n-cell that is not itself a single j-whisker for the same j.

*Corrected 2026-12-23 (machine-checked, `rocq/Surface/NormalForm.v`, `nf_equal`, honesty review passed; PR 2672).* The first version had whiskers on one side only. Then (θ ∗ⱼ N) ∗ⱼ θ′ and θ ∗ⱼ (N ∗ⱼ θ′) were two normal forms of one cell, by (A). It also had u and v around a whisker block. (D₀) moves them inside, to θ, N and θ′.

**What is proved.** Words over atoms that are equal by (A), (U) and (D₀) have literally the same normal form, in every dimension (`nf_equal`). Conversely, two typed words with the same normal form are equal, through typed words only (`rocq/Surface/NormalFormSound.v`, `equal_iff_nf`). A signature is assumed typed and globular up to normal form. The normal form is computed by structural recursion, so this needs no termination measure and no list of critical pairs. With clause (ii) the same holds for the normal form taken after the coherences marked as trivial (their faces are equal) have been replaced by identities (`TrivialCoherences.v`, `equal_iff_clean`). Not yet in Rocq: computing the marks for the kernel's coherences, ≈ in the arguments of a coherence, and the connection to raw terms. The sketch below is the older argument by rewriting.

Two normal forms are equal exactly when they are equal as trees, with ≈-equal atoms and ≈-equal whiskers.

*Proof sketch.*
- Orient (A) to the right, (U) to delete units, (D₀) left to right (push 1-cell whiskers inward), and (ii) to replace trivial coherences by identities.
- *Termination.* Use the lexicographic measure (number of units and trivial coherences; then, for each 1-cell whisker, the size of the term under it, summed; then the left-depth of compositions). (D₀) duplicates f, which is of lower dimension, and strictly lowers the second component.
- *Local confluence.* The critical pairs are:
  - (D₀) with (A): f ∗₀ ((a ∗ₖ b) ∗ₖ c);
  - (D₀) with (U): f ∗₀ 1;
  - (D₀) with itself through (A) on whiskers: (f ∗₀ g) ∗₀ (a ∗ₖ b) against f ∗₀ (g ∗₀ (a ∗ₖ b));
  - (D₀) on the left and on the right: f ∗₀ (a ∗ₖ b) ∗₀ g.

  Each joins in at most two steps, because whiskering by 1-cells and ∗ₖ are both associative and unital and (D₀) is their functoriality.
- *Higher whiskers.* These have no rule, so they are inert, and normal forms keep them as tree nodes. Newman's lemma gives unique normal forms. They agree with the size-7 check (PR 1836 D1).
- *What is left to check:* the termination measure, written out, and the critical pair list in every dimension. A mechanical check up to dimension 4 would settle the pattern.

**Consequences for Lemma T and Lemma S.**
- Lemma T's counts (top atom count, leg pattern, heads) are to be read on the trees of (NF′). Substitution preserves the tree shape except at a unit collapse, where a whisker θ ↦ 1 deletes its node by (U). So Lemma T should hold with "atom" read as "leaf of the tree". This is to be rechecked.
- *Two options for the surface.*
  - Keep ≈ as it is, with (NF′) and inert higher whiskers. The cost: θ ∗₁ (α ∗₂ β) and (θ ∗₁ α) ∗₂ (θ ∗₁ β) are not identified, and a user must write the comparison cell.
  - Or add **(D_j)** for every j ≥ 1: whiskering by a j-cell distributes over ∗ₖ, k > j. Then (NF) holds as stated, in every dimension, and the surface is stricter. This needs pure conservativity for (D_j), which WD (D₀ only) does not give. (D_j) holds in strict ω-categories and is functoriality of whiskering, not interchange, so a WD-style argument should extend. That extension is the next thing to attempt.

**Step 7, third attempt: no common diagram, by canonical normalization [in-house, 2026-12-22, argued, unchecked].** This answers the check's chains and the coordinator's suggestion to compare whole conversion classes rather than single steps.

- *Canonical comparisons.* ≈ has to be decidable for the surface to be checkable at all, so every term t of a shape has a normal form nf(t). By induction on t, define a canonical pure normalization cell n(t) : t → nf(t), built from the A, U and D₀ rewrites in a fixed strategy (innermost, leftmost). n is a function of the term alone.
- *Telescoping.* Let t₀ → t₁ → … → t_k be any chain of steps, mixing word conversions and index actions p_κ, with elaborations e_i. If every single step satisfies (N2) below, so that e_i ≅ n(t_{i−1}) ; n(t_i)⁻¹, then the composite e_1 ; … ; e_k ≅ n(t₀) ; n(t_k)⁻¹, because the inner n(t_i) cancel. The value depends only on the ends. Two chains with the same ends are therefore joined, with no common pasting scheme for the chain. Only each single step needs a scheme of its own. This covers the check's (1), chains whose ends agree while no step is compatible, and (2), scalars.
- *What remains, all per step or per term:*
  - **(N1) Normal forms.** Confluence and termination of A, U and D₀ on shape terms. This is also needed for decidability, and it is checked only to size 7 (PR 1836 D1). It is a requirement of the surface anyway, not of (G) alone.
  - **(N2) The per-step square.** For a single step s : t → t′, elab(s) ≅ n(t) ; n(t′)⁻¹ over the step's own scheme R_s. For a word conversion this is a square of pure comparisons over a pasting scheme, joined by follow-up §3.1. For an index step it is the single-step case of the second attempt: compatible steps by ind, the rest through the unifier. Shape(R_s/π) must satisfy HSS, which is the open statement for Desc^μ, with marks restated as in "Verify coherence for homwise Steiner diagrams".
  - **(N3) Substitution.** n(t[σ]) ≅ n(t)[σ] ; n(nf(t)[σ]) over R_t/π_u, where π_u collapses the generators that σ sends to unit words. Only U creates new redexes under substitution: A and D₀ redexes are stable, up to flattening, which is again pasting. So this is a per-term statement over R_t/π_u. R_t/π_u is pasting by the collapse lemma's remaining dimension ≥ 2 claim (§11 row 2).
- *The check's item 3 (factoring through π modulo ≈).* With normal forms, unification is of normal forms, which is **syntactic** first-order unification, so a most general unifier exists in every dimension. The "modulo ≈" part is moved into (N3). So item 3 reduces to (N3) and (N1).
- *Where this leaves (G) for Desc^μ and marked indices:* (N1), which the surface needs anyway; HSS for Shape(R/π), restated with marks, for Desc^μ; and R_t/π_u pasting in dimension ≥ 2 (collapse lemma). Each is a statement about one term or one step.

**Step 7 for Desc^μ: Theorem P replaces the unifier route** (`reviews/hss-quotient-cylinders-2026-12-22.md`, PR 2326, argued, one reader so far).
- HSS for arbitrary quotients of Gray cylinders is **false**: collapse the four edges of a square and a scalar results. But Desc^μ needs no quotient.
- *Theorem P.* In the cylinder over any finite index Γ, loops and scalars allowed, with every transversal invertible, the hom from (x, 0) to (y, 1) is the hom from x to y in Γ itself. So setting the transversals to identities loses nothing.
- A mixed loop is then sent, up to conjugation by trivialisations u_w, to a loop of word conversions of γ(w). That loop is null by follow-up §3.1. Lemma F (the trivialisations are natural along word conversions) gives the comparison.
- This uses no unifier, no pasting quotient and no common scheme. So for Desc^μ, (Cut), factoring through π in dimension ≥ 3 and the scalar chains are not needed, and neither are (N1)–(N3) of the third attempt. The third attempt stays as the route for Cone and Tr_n if G1 is ever withdrawn.
- *What it rests on:*
  - (T), transposition to maps out of B_v ×_{γ(x)} E_x for index cells of dimension ≥ 2, is open.
  - (E), the enriched homotopy theory behind Theorem P beyond pasting indices, is open.
  - Both are owned by "Find unbiased rules for the kernel" (the author of PR 2326).
  - (F), Lemma F, is argued.
  - (C), the convention on chosen terms, is now in spec §9.2.
- *My attack on Lemma F (2026-12-22) found no counterexample.* Its key claim is that every conversion keeps the ordered list of top-dimensional factors that are not ≈ 1. I checked each kind of conversion:
  - (U) removes only factors that are ≈ 1.
  - (A) rebrackets without reordering.
  - (D₀) distributes lower-dimensional whiskers only, for example f ∗₀ (α ∗₁ β) against (f ∗₀ α) ∗₁ (f ∗₀ β), where α and β keep their order. This holds inside whiskers at every dimension.
  - Clause (ii) relates composites of coherences, which are ≈ 1, to identities.
  - Being ≈ 1 is invariant under ≈, so no conversion turns a factor that is not ≈ 1 into one that is.
  - Horizontal composites are given by one whiskering order only, since ≈ has no interchange, so no reordering enters there.
  - The one dependency is follow-up §3.1 over looped pure contexts, which Lemma F uses for the factors' arguments. Its conditions should be cited exactly.

**Checks asked of this thread by the second reading (2026-12-22).**
- *O-symmetry of ≈.*
  - (A) and (U) are self-dual.
  - (D₀) is stated "and its mirror image" (r7, line 302), so both whisker sides are in ≈.
  - Under reversal of k-cells, a ∗ₖ b becomes b ∗ₖ a, and distribution is preserved.
  - Clause (ii) relates a coherence to an identity, and the dual of a coherence is a coherence.

  So ≈ is O-symmetric for every duality, and G1 dualizes.
- *Clause (ii) introduces no destructor.* Clause (ii) is coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]}. Neither side contains a (DES) head or any other destructor, and (ii) reads no mark (r7, line 328). So Lemma M's premise holds.

**Request for researchers.** Not yet: the third attempt is progress, and it has not been checked. If (N1)–(N3) stall, the request will be one general question. It would ask for coherence of elaboration for the surface over the two-tier kernel, stated through canonical normalizations as above, for all three shape formers over every finite index, marked or not. Drafting starts if the check of this attempt finds a gap that does not close in-house. Each open step is either progressing here (2, 4, 6) or has a first in-house attempt not yet made (6′, 7). If step 7 is not bypassed and the in-house attempt at Desc^μ and marked indices stalls, the request will be one general question, after an in-house attack: coherence of elaboration for computed shapes over every finite index, marked or not. It will not be a Desc^μ case.

## 10. Decisions that depend on Q0.3 (owned here since 2026-12-22, from "Recheck past decisions against their context")

**10.1 S62 under strictness that is always on: re-check the elaborated term, or trust a proved theorem?**

S62 was decided on 2026-12-16 while the kernel was uniform L, where strict A,U was non-conservative, so there was no strict case to weigh. Anthony's objection to re-checking (2026-11-22) was its cost.

| | Elaborate, then re-check (S62) | Trust a proved conservativity theorem |
|---|---|---|
| What the kernel checks | kernel terms only; its trusted base is unchanged | T_≈ derivations. The kernel must decide ≈, so the A, U, D₀ normal forms (confluence checked only to size 7, PR 1836 D1) join the trusted base |
| What has to be proved | nothing, for soundness | conservativity in the elaboration sense (r6 Q2, open) and decidability of ≈ |
| Size of what is checked | the inserted cells. Measured: one coherence head per filled hole in every fill of the corpus (305 fills, §7.3), shared as DAG nodes. The DAG grows linearly in the number of conversion steps; for example a monad-law hole adds 33–35 DAG nodes against 281–431 tree nodes (vignettes 32 and 34). Complete search, needed where the local filler refuses, has a non-elementary worst-case bound | no inserted cells, so the derivation is smaller by those nodes, but each conversion is checked by normalising both sides |
| When Q2 is unknown or false at a context | the term that fails to elaborate is reported; nothing unsound is accepted | the kernel would accept a judgment with no kernel proof |

**Assessment.** With sharing, re-checking costs one node per inserted coherence, which answers the cost objection for local insertion. It does not answer it for complete search. A proved theorem saves those nodes, but it moves ≈'s decision procedure and a theorem that is still open into the trusted base. *To measure next:* DAG sizes on a proof with many conversions, such as the D.3 coherence of vignette 31, elaborated both ways once repair (c) exists.

**10.2 Q1.2 (the user writes only the top-dimensional arguments) under (S).** The lower arguments are recovered by matching the given types against the head's arity. Today that matching is syntactic and has one answer. Under (S) it is matching up to ≈. Up to A and U alone this is word unification with units: decidable, but infinitary, so it can have several incomparable answers. For example, matching comp(x, y) against comp(f, comp(g, h)) has the two answers x = f, y = g ; h and x = f ; g, y = h, plus answers that use units. So under (S) Q1.2 needs a rule for ambiguous matches: either report them, or have the user give the lower arguments there. Under (E) Q1.2 is unchanged.

**10.3 The insertion halves of Q5.1 and Q9.4.** Their precedent was Q0.3 "decided", and that is withdrawn (`surface-decisions.md`, corrected). Under (E) they stand as the filler's behaviour, with its certificates. Under (S) holes still need fillers, since a hole is not a conversion, so the filler stays useful. "Running automatically" then matters only for holes, and conversion takes care of the rest. The named-operation half of Q5.1 is independent of Q0.3 and stands.

## 6. What is left

- An independent check of §5″ and §5‴. Open point (R₂) in §5‴: chains of `inv` cylinders where neither end is free. (R₁), a cylinder with a free end, holds. It is now closed in §5‴, by pushing cylinders to atoms and using one context J that contracts onto both ends (unchecked).
- (GC\*) in general: condition 3 for L* on pure terms. This is Rice's open question for a Gray kernel with D₀, and r6 asks it.
- Step (A) with `inv` action variables (§3).
- C: closure of 𝒮 under P, Tr_n and the Desc^μ terms.
- S♭: that HSS survives (A), and that cone shapes over HSS Θ are HSS.
- The class "loops allowed, no identities in the boundaries of cells of dimension ≥ 2": does Theorem HSS extend to it? That would recover monoids and monads written without explicit unit cells on identities. The unit cells λ : μ ∘ (η × 1) ⇒ 1_M still have an identity target, so not even monoids are fully recovered. The honest conclusion is that a provable surface large enough for algebra needs (GC\*) with identities in boundaries, which is the open case.

*Owner:* SID.
