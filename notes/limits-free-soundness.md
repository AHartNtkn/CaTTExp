# Soundness of limits and free objects: status audit, closures and reductions

*Thread "Prove soundness of limits and free objects" (LSF, `cmsg_018pe2CvdFGDdsWgn8Tjn5gbLUjEnPV5m8ZhAaAYMjeT8T`), started 2026-12-14 from the ownership audit of `open-issues.md` (proposed thread T5). Rows owned: E11, C5a, B4, B17, C3, B20–B23, D2 and D3 (remainder), D4, D14, E8, B24.*

*Markers: **[verified]** a researcher answer verified in `conjectures/answered/`; **[paper]** checked against the cited source, with the place; **[argued]** proved here at argument level, not yet independently checked.*

## 0. Summary

Most of these rows were written before three verified results landed, and their text never caught up:

- **RC in every dimension on every finite strong-Steiner context** (relative-coherence r9 Response 15, S9);
- **RC_id(∞) ⟺ homotopical, for every finite context** (relative-coherence r8 Response 18);
- **the CaTT and L model comparisons** (unit-condition r4 and r5: (U) and (FEA) hold, Mod(CaTT)[W⁻¹] ≃ coinductively complete (∞,ω)-categories, Mod(𝕋_L)[W_L⁻¹] ≃ 𝒪, full model structures with all objects fibrant).

Propagating them, plus two literature results the notes had not connected (§1), gives:

| Row | Before | Now |
|---|---|---|
| D14 | open (RC(3)-shaped) | **closed**: RC(3) on the Gray cube, which is strong Steiner (§2) |
| D4 | in progress (G2, G4) | **closed**: G2 by the verified Gray rule (literal functoriality), G4 by RC on iterated tensors, G5 not needed (§2) |
| E8 | "CT open" | **closed**: CT holds for every finite family of globular pasting diagrams (canonical-gray-terms r8, Response 13, verified). Size and search-free construction are cost items already tracked under E9/E9′ (§2) |
| D2 | open for molecules whose context is not strong Steiner | **closed as a design item**: G(n) and G-alg hold for every molecule whose context is homotopical, which includes every frame-acyclic molecule and every loop-free Steiner one (§1). What is left is exactly Henry's conjecture for molecules; no rule depends on it (§1.3) |
| D3 | open for Steiner M that are not strong | **narrowed**: templates exist for every M with M ⊗ Dⁿ homotopical. That covers every acyclic directed complex M and every strong-Steiner M. Open: whether M ⊗ Dⁿ is homotopical for every loop-free Steiner M (§1.4) |
| E11 | (S1)–(S4), L's coherator | (S1)–(S4) and Q4 **settled** by the verified answers. What remains is interpreting the **ambient kernel** (object formers, LIFT, limits) with strict substitution. §3 reduces that to one existence check per rule (Proposition C, [argued]) |
| C5a | blocked on E11 | **reduced** to the per-rule existence table of §3 (Proposition C5w, [argued]) |
| B17 | open | **reduced to known inputs**, for every finite Γ, under the weak reading of bases (§4, [argued]) |
| B4 | composition over higher generators, soundness | composition is **derivable** from the limit's own universal property (§5); soundness = §3's table plus B17 |
| C3 | (L) conditional; C3a, C3b, (I) | (L) **unconditional at every level** (C1 now holds on Dⁿ ⊗ Dᵏ). C3a argued (§9.2, passed review). (I) **semantically proved** by the invertibility criterion (§11.6); its kernel form is T1's marked (U) |
| B20, B21, B23 | in progress | **§11 (after review):** B20 holds for every globular Γ in every dimension (Lemma G, [argued]); B21 at every level for loop-free Steiner Γ (B21-g open for directed cycles); B23 for homotopical Tr₁ (B23-n open) |
| B22 | in progress | unchanged (an Agda task; proposed T6 owns the formal checks of cones) |
| B24 | (b), (c) in progress | unchanged in substance. The retirement of r9 (no rule checks homotopicality) still holds; §1 adds the literature classes to the decidable list |

## 1. Relative coherence on every homotopical context

### 1.1 The theorem

**Theorem H.** For every finite CaTT context Γ that is homotopical (the free (∞,ω)-category on Γ, read as a computad, is the free strict ω-category F(Γ)), RC(n) and RC_id(n) hold for every n.

*Proof.* (⇐) of relative-coherence r8 Response 18 **[verified]**: RC_id(∞)(Γ) ⟺ Γ homotopical, for every finite Γ. RC_id implies RC. ∎

Connecting terms are found by search: the set of candidate (n+1)-terms is enumerable, and typing and strict-image equality are decidable, so a search for a term T → T′ terminates whenever one exists, and Theorem H says one does. The explicit descent of spec §5.1 stays the algorithm for strong-Steiner contexts.

### 1.2 Literature classes of homotopical contexts

"Homotopical" here is Campion's and Chanavat's notion: the strict pushouts that attach the generators are preserved by the inclusion of strict into weak (∞,n)-categories. For a finite context of dimension n this is the same as for (∞,ω), since Cat_(∞,n) → Cat_(∞,n+1) has both adjoints, and finite-dimensional free shapes agree in the inductive and coinductive theories (E11 (S4)).

1. **Loop-free Steiner complexes.** Campion, *An (∞,n)-categorical pasting theorem*, [arXiv 2311.00200](https://arxiv.org/abs/2311.00200), Thms B and C, for torsion-free complexes; Remark 1.5: torsion-free complexes "include all loop-free Steiner complexes", citing Forest's thesis Thm 3.4.4.22. His printed proof uses a false lemma. For finite loop-free Steiner complexes the statement is proved in `strict-equals-weak-steiner.md`, Theorem A. This is wider than strong Steiner (strongly loop-free).
2. **Directed complexes with frame-acyclic molecules.** Chanavat, *A strengthened (∞,n)-categorical pasting theorem*, [arXiv 2603.22242](https://arxiv.org/abs/2603.22242), Thm 3.17. A lemma in the printed proof is false; repaired in `strict-equals-weak-steiner.md`, Theorem 8. This includes every molecule of dimension ≤ 3 and every acyclic molecule (Hadzihasanovic, *Combinatorics of higher-categorical diagrams*, [2404.07273](https://arxiv.org/abs/2404.07273), Prop. 8.3.15).
3. **Regular 3-polygraphs** (Chanavat Cor. 3.38), **polygraphs of semi-simplicial sets** (Thm 3.35), **positive 2-polygraphs** (Cor. 3.39, already used in `limits-metatheory.md` §9.3). They follow from Thm 3.17, so Theorem 8 covers them.

So Theorem H gives RC in every dimension on every finite context in classes 1–3. Class 1 is the one the open rows needed. Earlier notes said RC was open for loop-free contexts that are not strong Steiner (`relative-coherence.md` §0, last rows). For loop-free Steiner ones it is not open: it is Theorem H with Campion's Remark 1.5.

### 1.3 D2: G(n) and G-alg for molecules

`relative-coherence.md` §3.3: existence in G(n) follows from RC(n−1) in the molecule's context, uniqueness from RC(n), and G-alg needs RC_id(∞) there. By Theorem H all three hold whenever the molecule's context is homotopical: every frame-acyclic molecule (class 2, which needs every molecule over it to be frame-acyclic; true for dimension ≤ 3 and for acyclic ones) and every molecule presented by a loop-free Steiner complex (class 1). Since RC_id(∞) ⟺ homotopical is an equivalence, **G-alg for a molecule U holds exactly when U's context is homotopical.** The remaining question, whether every molecule (regular directed complex) is a homotopy polygraph, is Henry's conjecture restricted to molecules. It is open in the literature (Campion describes his theorem as partial progress on it).

No kernel rule uses molecular coherences: the kernel's coh ranges over pasting contexts. So by the criterion of `archive/conjectures/retired/README.md` ("a follow-up stays only if its answer would change a rule"), the remainder is recorded under B24 and not pursued as a prompt. D2 closes.

### 1.4 D3: Gray tensors of contexts beyond strong Steiner

Templates for T_n M exist once strict cells of M ⊗ Dⁿ lift with prescribed boundary (Lemma 2 of the verified Gray-rule answer), which RC on the context M ⊗ Dⁿ gives. By Theorem H they exist whenever M ⊗ Dⁿ is homotopical:

- **M strong Steiner:** M ⊗ Dⁿ is strong Steiner (Ara–Maltsiniotis, 1607.00668, App. A). Already in spec §5.3.2.
- **M an acyclic directed complex:** Gray products of acyclic complexes are acyclic (Hadzihasanovic Prop. 8.3.28), and acyclic complexes have frame-acyclic molecules (Prop. 8.3.15), so M ⊗ Dⁿ is in class 2. **New.**
- **M loop-free Steiner but not strong:** **settled 2026-12-14** (researcher, verified: `conjectures/answered/loop-free-steiner-tensor-2026-12-14.md` §8): K ⊗ G[n] and G[n] ⊗ K are loop-free for every loop-free unital K (strongly loop-free ⊗ loop-free is loop-free, plus odd duality), so M ⊗ Dⁿ is loop-free Steiner, hence homotopical (Campion Rem. 1.5), and Theorem H gives the templates. The binary tensor of two loop-free complexes is not loop-free in general (8 + 8 counterexample), which no rule needs. Earlier text: open. Theorem H needs M ⊗ Dⁿ in a homotopical class. Whether the Steiner tensor of loop-free unital bases is loop-free is the gap; Ara–Maltsiniotis prove stability only for strong Steiner.

The spec rule (§5.3.2) is stated for strong-Steiner M, so nothing in the kernel is ambiguous here. Widening it (standard 4) needs the open lemma: **is K(M) ⊗ K(Dⁿ) loop-free, or torsion-free, for every loop-free unital Steiner complex K(M)?** LSF keeps this (§8).

## 2. Rows closed by propagation

**D14 (the two Gray-cube bracketings are inverse up to 4-cells).** `toR ∘ toL` is an endo-substitution of CubeR that is the identity on the 26 lower generators (`archive/gray-cylinders.md` §4, checked) and sends the cube cell κ to a conjugate κ′ of κ by coherences. Since the substitution fixes every generator in κ's type, κ′ has κ's type, so κ and κ′ are parallel. Coherences have identity strict image, so π(κ′) = π(κ). CubeR presents D¹ ⊗ D¹ ⊗ D¹, a Gray product of globes, hence strong Steiner, so RC(3) (spec §5.1) gives 4-terms κ ⇛ κ′ and κ′ ⇛ κ. The same holds for `toL ∘ toR` on CubeL. With identity components on the lower generators, these 4-cells are the whole homotopy of substitutions. ∎

**D4.** G2: the verified Gray rule (`conjectures/answered/gray-tensor-of-contexts-rule-2026-11-18.md`) is literally functorial in substitutions, for every Steiner M and every n. G4: iterated tensors of strong-Steiner contexts are strong Steiner (Ara–Maltsiniotis App. A), and the two bracketings have strict images related by the strict associator (an isomorphism), so RC gives the comparison cells; spec §5.3.2 already records "G4 reduces to RC, hence holds". G5: answered, not needed (`relative-coherence.md` §6). D14 is the cube instance. D4 closes.

**E8.** Conjecture CT is proved for every finite family of globular pasting diagrams, compatibly with identities, faces and associativity (canonical-gray-terms r8, Response 13, **[verified]** 2026-11-20). That is the general statement the row asks for. r9 and r10 then settled shape maps and strict classes. The leftover items are costs: an elementary size bound and a search-free recognizer. They are ledger C1 (size) and E9/E9′, owned by the proposed T2 and by RCX's successor. E8 closes.

## 3. E11 remainder: interpreting the ambient kernel

### 3.1 What is settled

E11's four questions are settled by verified answers: (S1) Mod(CaTT)[W⁻¹] ≃ coinductively complete (∞,ω)-categories, with full model structures (unit-condition r4 Response 13, r5); (S2) strict-substitution presentations of every (∞,ω)-category (essential surjectivity of that equivalence) and, for L, Mod(𝕋_L)[W_L⁻¹] ≃ 𝒪 (r4 Response 16); (S3) the coinductive notion; (S4) free shapes agree. Q4 (L's coherator in every dimension) is Theorem L with (H1)–(H2) discharged. `semantics-gaps.md` still lists some of these as open; it now points here.

What none of these covers is the **ambient** theory: the kernel's object formers (⟦Γ⟧, lim, colim, ⊗, internal homs), its LIFT and universal-property cells, and its marks. These are the rules whose soundness chapters 6 and 7 cite as "modulo E11".

### 3.2 Cellular soundness

**Observation (the kernel is cellular).** Every kernel rule introduces a term former with a typed boundary. There are no definitional equations beyond syntactic identity of terms; universal properties are witnessed by cells (standard 5). Side conditions only decide *which* formers exist; they impose no equations. So the syntactic category of the kernel (contexts and substitutions) is freely generated: a term is a former applied to a substitution, and substitution acts by `op[σ][τ] = op[σ ∘ τ]`.

**Proposition C (cellular soundness) [argued; reviewed §10.1: holds only as restated there].** Let X be a strict-substitution model of the kernel's coherence fragment (a globular-sum-preserving presheaf on 𝕋_L, extended to finite computads). Suppose that for every former `op` with arity context Δ and output type B over Δ, and for every point a ∈ X(Δ), the set of cells of X of type ⟦B⟧(a) is non-empty. Then any choice function f_op(a) ∈ X(⟦B⟧(a)), one per former, extends uniquely to a sound interpretation of the whole kernel in X, strictly compatible with substitution.

*Proof.* Define ⟦op[σ]⟧ := f_op(⟦σ⟧), by recursion on terms. Compatibility with substitution: ⟦op[σ][τ]⟧ = ⟦op[σ ∘ τ]⟧ = f_op(⟦σ ∘ τ⟧) = f_op(⟦σ⟧ ∘ ⟦τ⟧) = ⟦op[σ]⟧[⟦τ⟧], where the third step is the induction hypothesis for substitutions and the last is how X acts on points. Typing: ⟦op[σ]⟧ has type ⟦B⟧(⟦σ⟧) = ⟦B[σ]⟧ by the choice and the induction hypothesis on types. No equation of the syntax has to be checked, because there are none beyond these. ∎

The content is that **no coherence between choices is ever needed**. Choices are made once per point, and points are sets. This is the usual reason a cellular (equation-free) theory has models wherever its fillers exist. It needs X to have strict substitution, and the verified (S2) supplies such X: for an oriented category 𝒱, S_L(𝒱) is an algebraically fibrant presentation with strict substitution (Theorem L and unit-condition r4).

### 3.3 The existence table

So a sound weak interpretation of the kernel in 𝒱 = ∞Cat (Gepner–Heine's oriented category of (∞,ω)-categories with lax homs) reduces to one existence statement per rule. The objects chosen by object formers must be the universal ones, so that the formers witnessing their universal properties have fillers.

| Rule family | Existence in ∞Cat | Status |
|---|---|---|
| L coh, operation and coherence case (two-tier side condition) | lifts of T; invertible cells between parallel cells with equal strict image | Theorem 2 of `pseudo-vs-gray.md` §3.6, hypotheses (D)–(F) discharged **[paper]** |
| L coh, uniform side condition (D-gen) | via Theorem 6.4 of `lax-sc-completeness.md` (uniform admissible ⇒ two-tier admissible) | [argued]; owned by proposed T2 (S30) |
| ⟦Γ⟧, ATTACH, LIFT and its β/η cells | free (∞,ω)-category on Γ; Fun(−, D) turns pushouts into pullbacks | `free-objects-proofs.md` §4.2 **[paper]** |
| lim, cone and horn fillers J1/J2 | the cell-attachment lax limit represents the cones of the specified shapes | Loubaton's lax completeness **[paper]** plus **B17** (§4) |
| colim, cocone fillers | dual of the above (Theorem A′) | as lim |
| ⊗, internal homs, GB rows | Campion's Gray tensor is biclosed | **[paper]** (Campion 2311.00205); Theorem S's rows in the strict model **[proved]** |
| L-× (contraction at grpd₂ targets), if adopted | κ-local targets | verified 2026-11-21 (F8b) |
| inv, ps marks | the marked cells must be invertible in 𝒱 | soundness of the clause list is proved in the strict model; **weak reading proved at argument level 2026-12-22** (`marks-soundness.md`, Theorem M: L's clauses, DES, evidence layer, schemes; former clauses relative to their rows; gap marks enter once S40 interprets the multimap judgment). This is condition (b) of Proposition C′ (§10.1) |
| DESC, INIT (chapter 9) | descent and initial algebras in ∞Cat | owned by T4 |

The rows for chapters 6 and 7 that LSF owns are the third to sixth. Their only open entry is B17, reduced in §4.

### 3.4 C5a: the weak half of conservativity

**Proposition C5w [argued; reviewed §10.2: passes].** Assume the existence table of §3.3 for the rules a closed derivation can use. Let Γ be a finite context and t, u parallel CaTT terms over Γ. If a closed cell `t[η_Γ] → u[η_Γ]` is derivable, then there is a CaTT term w : t → u over Γ.

*Proof.* Interpret in X = S_L(∞Cat) by Proposition C, choosing ⟦Γ⟧ := Free_∞(Γ). A closed k-cell of ⟦Γ⟧ is a cell of the hom 𝒦(⊤, Free_∞(Γ)) ≃ Free_∞(Γ), and ⟦t[η_Γ]⟧ is the image of t under the canonical map e : Free_CaTT(Γ) → S(Free_∞(Γ)). The restriction t : 𝕋_L → 𝕋 presents the inclusion of ordinary into oriented categories (unit-condition r5 **[verified]**), so the ordinary hom carries the CaTT structure, and e is the unit at a computad-cofibrant model. By (U) (unit-condition r4 **[verified]**), e ∈ W, the FHM ω-weak equivalences. An ω-weak equivalence is ω-essentially surjective on every hom: for parallel t, u in the source and a cell c : e(t) → e(u), there is w : t → u in the source with e(w) equivalent to c. Cells of Free_CaTT(Γ) are CaTT terms over Γ (Benjamin–Markakis–Sarti 2405.00398; Dean–Finster–Markakis–Reutter–Vicary). ∎

C5-ess follows the same way, using ω-essential surjectivity on 0-cells and then on homs. One step to check when this is reviewed: that ⟦t[η]⟧ is literally e(t), and not just equivalent to it. That holds if the interpretation of the coherence fragment in X is S_L's own, which is how Proposition C uses X.

So C5a is no longer blocked on E11 as a research problem. It is conditional on the same existence table as every other soundness claim, and its own extra input, (U), is verified.

## 4. B17: Theorem A in (∞,ω) for every finite Γ

**Claim [argued; reviewed §10.3: passes for unmarked diagram generators only].** Let Γ be any finite context and D a Γ-shaped diagram in ∞Cat. Build L_Γ by the cell-attachment formula of `limits-metatheory.md` §1.3: one pullback `L_{j−1} ×_{⟦∂Dᵏ, D b⟧ʳ} ⟦Dᵏ, D b⟧ʳ` per generator, with the attaching sphere S_j given by interpreting the syntactic boundary of the cone cell. Then 𝒦(c, L_Γ) represents the cones and transfors of the **specified shapes** Cone(Γ; c), Tr_n(Γ; c), read weakly.

*Inputs.*
1. Lemma 1 (cotensors commute with homs) and Lemma 2 (𝒦(c, −) preserves limits) in ∞Cat: the verified response to `oriented-lax-limits.md` (mixed currying, Gepner–Heine Notation 3.1.3) **[verified]**.
2. **Bases are read weakly** (B25, `design-decisions.md` §2.7): a context denotes the free (∞,ω)-category on it as a computad. Free_∞ sends the cellular pushout `K_{j−1} ⊔_{∂Dᵏ} Dᵏ` of computads, along any map of free models (generators to terms), to the ∞-pushout. That is how Free_∞ of a computad is defined.
3. **Gray shapes.** The templates for Dⁿ ⊗ Dᵏ present Campion's Gray tensor Dⁿ ⊗ Dᵏ: their strict free ω-category is the Steiner tensor (verified Gray rule), which is strong Steiner, hence homotopical, and Campion 2311.00205 Cor. 3.5 (proved in `strict-equals-weak-steiner.md`, Corollary 7) identifies its free (∞,ω)-category with the ∞-Gray tensor.
4. **Cylinder lifts are the ∞-cylinders.** The partial cylinder K↑Y uses lifts w↑ of boundary terms, built from N fillers over the cylinders Q↑Y of pasting contexts Q, then substituted. Q↑Y is strong Steiner, hence homotopical, so in Free_∞(Q↑Y) the space of cells with a given strict image is contractible. Hence the interpreted filler is equivalent to the ∞-Gray cylinder's cell, and by naturality of D¹ ⊗ − in substitutions the same holds for w↑ = filler[γ↑].

*Argument.* Induct on the generators of Γ. The n-cells of `⟦Dᵏ, H⟧ʳ ×_{⟦∂Dᵏ, H⟧ʳ} −` are maps Dⁿ ⊗ Dᵏ → H with a prescribed restriction to Dⁿ ⊗ ∂Dᵏ (input 1). On the syntactic side, Tr_n(Γ; c) adds, per generator x of dimension k, the interior generators of the Dⁿ ⊗ Dᵏ template, with boundaries given by the lifts of x's boundary terms. By inputs 2–4, Free_∞ of that extension is the ∞-pushout of Dⁿ ⊗ Dᵏ along Dⁿ ⊗ ∂Dᵏ, attached along a sphere equivalent to S_j. Pullbacks along equivalent spheres are equivalent, so the two sides agree at stage j. ∎

**What the argument does not use:** homotopicality of Γ itself. The specified shapes are read weakly, so a non-homotopical Γ (the bubble, μ : a ∗₀ a ⇒ a) is handled by the same induction. Strict homotopicality enters only through the local shapes Dⁿ ⊗ Dᵏ and Q↑Y, which are strong Steiner. This is the "matching syntactic shapes to the weight" the row asked for. It also discharges the (∞,ω) half of B8 (`limits-metatheory.md` §1.5).

**B23's orientation.** The transfor index comes first: Tr₁(Γ) ≃ Cone(J ⊗ Γ; c)[π] with J = (D¹)^op (`specified-cones.md` §4.4). The induction above builds Tr_n directly from Dⁿ ⊗ Dᵏ templates, so it needs no comparison with Cone(J ⊗ Γ). B23 concerns that comparison as a statement about contexts, and §6 treats it.

## 5. B4: composition of transfors over higher generators

`limits-metatheory.md` §6.2 left composition (m;n)_g over generators of dimension ≥ 2 open, reduced to C1. Two independent routes now close it.

- **[Retracted on review, §10.4: circular.]** **From the universal property (no RC needed).** Let m : P → Q and n : Q → R be transfors between cones with apex c. The limit rules turn cones into 1-cells J⁻¹(P), J⁻¹(Q), J⁻¹(R) : c → lim D and transfors into 2-cells J⁻¹(m) : J⁻¹(P) ⇒ J⁻¹(Q) and J⁻¹(n) of the hom 𝒦(c, lim D). Put m;n := λ ∘ (J⁻¹(m) ∗₁ J⁻¹(n)), the image under the universal cone λ, with J2's cells comparing its ends to P and R. Every ingredient is a kernel rule (J1, J2, composition in the hom), so composition is derivable whenever the limit exists, for every Γ. Its components agree with the explicit dimension ≤ 1 formula up to the J2 cells.
- **Directly, for globular Γ with a Steiner basis.** The context of two composable transfors is the partial cylinder of Cone(Γ; c) over D¹ ∨ D¹, which is strong Steiner when Γ is (joins and Gray products preserve strong Steiner). The strict composite is a cell of its free strict ω-category with the required boundary, and Response 18's one-rank lifting (strict cells lift at prescribed faces in an RC context) gives (m;n)_g.

B4.1 (substitution) was already proved. B4.3 (soundness) is the existence table of §3.3, with B17 from §4. B4's paper side is therefore complete modulo the [argued] steps here. What remains is their independent check (§8).

## 6. A transfer principle for equivalences of contexts

Several rows (B20, B21, B23, C3's (I)) ask for an **equivalence of contexts**: substitutions both ways, plus homotopies to the identities given by cells. Under the weak reading they reduce to semantics.

**Proposition T [argued; reviewed §10.5: passes; applications need their own semantic input].** Let A, B be finite contexts and φ : B ⊢ A a substitution (a map Free(A) → Free(B) of CaTT models). If Free_∞(φ) is an equivalence of (∞,ω)-categories, then there is a substitution ψ : A ⊢ B with φψ and ψφ homotopic to the identities.

*Proof.* In the model structure on CaTT models (unit-condition r5 **[verified]**: cofibrantly generated, all objects fibrant), free models on finite computads are cofibrant. Free(φ) is a weak equivalence by (U) and two-out-of-three. A weak equivalence between bifibrant objects is a homotopy equivalence (Whitehead). Its homotopy inverse is a strict map Free(B) → Free(A), which is a substitution, since maps out of a free model are assignments of generators. ∎

**What is left to check.** "Homotopic" here means homotopic in the model structure. To read the homotopies as kernel cells (one invertible cell per generator, coherent with boundaries), one needs a cylinder object for Free(A) that is itself the free model on a context, the invertible cylinder A ⊗ J. r5 builds the model structure, but its cylinder objects are not described in the answer. This is the one open input of Proposition T. It is a check against r5, not a research question.

**Applications.**
- **B23.** Semantically, Tr₁(Γ) and Cone((D¹)^op ⊗ Γ)[π] both present the lax transfors between cones in ∞Cat (Gray tensor adjunction). With the explicit substitution of `specified-cones.md` §4.4 as φ, Proposition T gives the inverse and the homotopies for every finite Γ, so the reduction to graphs and to higher n is no longer needed.
- **B20, B21 (B6 in every dimension and Step B).** The cocone over the constant point diagram and the suspension both present the lax colimit of the point over Free_∞(Γ) (`conjectures/lax-colimit-of-point.md`). With φ the explicit family-to-cocone map of Prop. 6.2 (every dimension, machine-checked on 12 shapes), Proposition T gives ψ and both homotopies in every dimension. The blocker previously recorded for dimension ≥ 3 ("needs C1 at depth dim Γ − 1") is gone in any case: C1 holds on the strong-Steiner cylinders involved (S9).
- **C3 (I).** The lift φ̃ of a reversible cell is a weak equivalence semantically (Ara–Lucas strictly; Campion's biclosedness in ∞Cat). Proposition T makes it invertible syntactically and supplies the comparison cells that the reviewer's restructured (PI) recursion asks for, in one step instead of a simultaneous recursion.

## 7. C3 status

- **(L) lifting:** unconditional at every level. `free-objects-proofs.md` §2.2a needed C1 on Dⁿ ⊗ Dᵏ beyond n + k ≤ 3. Dⁿ ⊗ Dᵏ is a Gray product of globes, hence strong Steiner, so C1 holds there (S9).
- **C3a (compatibility with Diag's composition):** its stated blocker was D3. The D3 templates now exist in every dimension for strong-Steiner Γ (§1.4, spec §5.3.2), so Diag's vertical composition can be defined there by RC lifting on Γ ⊗ (D¹ ∨ D¹). Writing it out is the next LSF step.
- **(I), (PI):** reduced by Proposition T (§6), given C3a.
- **C3b (ω-equifibration, syntactically):** follows from (L) and (I) at every level. Semantically it holds strictly by Ara–Lucas (reviewer point 4). In ∞Cat there is nothing extra to prove: limits are homotopy limits by construction, so the semantic content of C3b is (I).

## 8. Open items left by this note, all owned by LSF

1. **Independent check** of Proposition C, C5w, the B17 argument (§4), the B4 route (§5) and Proposition T (§6). These are [argued] here, and standard practice in this project is a second check before a row closes. Until then the rows read "reduced", not "closed".
2. **Proposition T's cylinder input:** confirm that the invertible cylinder A ⊗ J is a cylinder object in r5's model structure, or construct one that is the free model on a context. *(Round 2: §9.1.)*
3. **D3 widening:** is the Steiner tensor of a loop-free unital Steiner complex with K(Dⁿ) loop-free, or torsion-free? An in-house attempt first; if it stalls, a general prompt (all loop-free Steiner K and L, not only Dⁿ). *(Round 2: prompt written, §9.3.)*
4. **C3a:** define Diag's vertical composition for strong-Steiner Γ and check the decomposition against it. *(Round 2: §9.2.)*
5. **B22** (Agda typing of the specified cone for all m) stays with the formal-checks thread (proposed T6). LSF does not take it.

No researcher prompt is written this round. Each open item above is either a check of an argument written here or a small combinatorial lemma; none is a speculative line that is stalling (standard 12).

## 9. Round 2 (2026-12-14)

### 9.1 Proposition T's cylinder input [argued; reviewed §10.5: passes, but Cyl(A) is an infinite computad]

r5's model structure has generating cofibrations I = {∂D_n → D_n} (free models) and generating trivial cofibrations J = {j_n : 𝒞ⁿ → ℰⁿ⁺¹}, the source inclusion of an n-cell into FHM's weak walking (n+1)-equivalence (`conjectures/answered/catt-models-unit-condition-r4-2026-11-20.md`, saturation criterion; r5 Q2). For a finite context A define

> **Cyl(A)** := the full cylinder context A↑Var(A) (two copies a⁻, a⁺ and a cylinder cell a↑ : a_x → b_x per generator, `specified-cones.md` §4.1), with, for each a↑ of dimension n + 1, a copy of ℰⁿ⁺¹ attached along the inclusion of its top cell e ↦ a↑.

So a map Free(Cyl(A)) → X is a pair of maps f, g : Free(A) → X together with, for each generator a, a cylinder cell f(a)_x → g(a)_x that is **coinductively invertible** (it carries an ℰ-labelling).

*Claim.* Free(A) ⊔ Free(A) → Free(Cyl(A)) → Free(A) is a cylinder object.

- The first map is a relative computad, hence an I-cofibration.
- The collapse Cyl(A) → A sends a^± ↦ a and a↑ ↦ the unit coherence (an invertible coherence, which has an ℰ-labelling by Benjamin–Markakis–Sarti 2406.12127). It retracts i₀ : Free(A) → Free(Cyl(A)), so by two-out-of-three it is enough that i₀ ∈ W.
- i₀ is built generator by generator. Each step attaches a free n-cell a⁺ and an invertible (n+1)-cell from the already present cell a_x to the staircase b_x around a⁺. Its realization E is the homotopy pushout (cellular attachments between cofibrants, r5 Known (X)) along the inclusion of a point into the space of pairs (t, invertible e : s → t′) with s fixed and t′ the conjugate of t by already invertible lower cylinder cells. That space is a based path space, hence contractible, so E(step) is an equivalence, and E detects W on cofibrants. ∎

**Reading of Proposition T.** Two substitutions f, g : B ⊢ A are homotopic iff there is a substitution B ⊢ Cyl(A) restricting to f and g, i.e. one cylinder cell per generator of A, coherently with the lower ones, each coinductively invertible. That is the kernel reading §6 asked for. One caveat: coinductive invertibility is semantic. Whether the kernel's `inv` clause list certifies the cells Proposition T produces is the question T1 owns (U1, S22). Where a rule needs certified cells, state it with `inv` on those cells as a hypothesis. Item 2 of §8 is closed at argument level.

### 9.2 C3a: Diag's vertical composition, for strong-Steiner Γ [argued; reviewed §10.6: passes, identities added]

Let Γ be strong Steiner, so every T_kΓ = Γ ⊗ Dᵏ and Γ ⊗ (Dᵏ ∨_j Dᵏ) is strong Steiner (Ara–Maltsiniotis App. A; Dᵏ ∨_j Dᵏ is a pasting context), and G3 gives Γ ⊗ (Dᵏ ∨_j Dᵏ) = Γ⊗Dᵏ ∪_{Γ⊗D^j} Γ⊗Dᵏ on the nose.

- **Comultiplication.** The strict comultiplication Dᵏ → Dᵏ ∨_j Dᵏ induces F(Γ) ⊗ Dᵏ → F(Γ) ⊗ (Dᵏ ∨_j Dᵏ). Lift it to a substitution δ_Γ : Γ ⊗ (Dᵏ ∨_j Dᵏ) ⊢ Γ ⊗ Dᵏ generator by generator, in the declaration order of Γ ⊗ Dᵏ: each generator's strict image is a cell with already-lifted boundary, and RC on the strong-Steiner target lifts strict cells at prescribed faces (r8 Response 18, one-rank lifting).
- **Composition.** For k-cells φ, ψ of Diag(Γ, C) composable along j, put ψ ∘_j φ := [φ, ψ] ∘ δ_Γ.
- **Compatibility (C3a).** Choose the lifts for (Γ, x) by extending those for Γ: the generators of Γ ⊗ Dᵏ come first in (Γ, x) ⊗ Dᵏ. Then restriction to Diag(Γ, C) commutes with composition **on the nose**. On the Diag(D, C) factor, δ_{(Γ,x)} restricted along x and δ_D are lifts of the same strict cells. Their boundaries differ only by the Gray translation of x's boundary terms (C-templates), so RC on the strong-Steiner context (Γ, x) ⊗ (Dᵏ ∨_j Dᵏ) gives invertible comparison cells, coherently by induction on dimension. So the decomposition map of C3 is compatible with composition strictly on one factor and up to invertible cells on the other. That is what the pseudo-pullback reading needs (C3, Lemma 4).

With 9.1, (I) and (PI) follow from Proposition T (§6), and C3b from (L) and (I). C3 is reduced to the [argued] steps of this note, for strong-Steiner Γ. For other Γ, Diag's composition exists whenever Γ ⊗ (Dᵏ ∨_j Dᵏ) is homotopical (Theorem H in place of the strong-Steiner RC), and in general by the universal property once ⟦Γ⟧ exists (compose in the hom 𝒦(⟦Γ⟧, C) and transport along LIFT).

### 9.3 D3 lemma: written up for researchers

Steiner proves stability under ⊗ only for strongly loop-free bases (math/0403237, Example 3.10, checked 2026-12-14), and Ara–Maltsiniotis likewise. A first in-house attempt for K ⊗ I fails at one step. A relation a <_k b in K ⊗ I projects to K at levels k or k − 1. At level k − 1 the sign of the I-factor flips the side (⟨x⟩^∓ in place of ⟨x⟩^±), so the projected relation is not a <_{k−1} relation, and loop-freeness of K says nothing about it. This is the speculative-and-stalled case of standard 12. It is posed in general (all loop-free K, L; the monoidal statement in (∞,ω)) as **`conjectures/answered/loop-free-steiner-tensor-2026-12-14.md`**, ready to send. The in-house attempt continues: look for a counterexample among small loop-free, not strongly loop-free complexes tensored with I.

### 9.4 Open items after round 2 (all LSF)

1. Independent check of Propositions C, C5w, T (with 9.1), the B17 argument, §5 and 9.2. **Done 2026-12-14, §10**: C (restated), C5w, T, C3a pass; §5 route 1 fails; B17 and §9.1 have gaps, listed in §10.7.
2. D3 lemma: answered 2026-12-14 (`conjectures/answered/loop-free-steiner-tensor-2026-12-14.md`, see §1.4); in-house counterexample search. **Spec widened** (§5.3.2: loop-free unital Steiner M, 2026-12-14). Agda: `Gray/Biclosed/Steiner/LoopFree.agda` (level-n loop-freeness with heights; the counterexample K is loop-free, not strong, and K ⊗ K has the level-1 cycle). Open in Agda: the strong ⊗ loop-free lemma (6.1) and the missing strict 2-cell.
3. The certified (`inv`) form of Proposition T's homotopies depends on T1's mark judgment; recorded there, not blocking.

## 10. Independent review (2026-12-14)

*Thread "Review limits and free-objects soundness proofs" (REV, `cmsg_018pe2CvdFGDdsWgn8Tjn5gbTFHHPv69WdaCGt8hhfXuqD`). Each step was checked against the cited verified answers and spec chapters, not against this note's own reasoning. Verdicts: **pass**, **pass as restated** (the claim is right once its statement is corrected; the correction is written here), **gap** (a step is missing; the item stays open with an owner), **fail** (the argument does not work).*

| Item | Verdict | Effect on rows |
|---|---|---|
| Proposition C (§3.2) | **pass as restated** (§10.1): the statement ignores marks and the order in which choices depend on each other | E11: check done for the restated form; the rest of E11 is the existence table |
| C5w (§3.4) | **pass** (§10.2); the step §3.4 flagged is not needed | C5a: check done; C5a is conditional only on the table |
| B17 argument (§4) | **pass for unmarked diagram generators; gap for marked ones** (§10.3); one convention check owed | B17 stays "reduced"; two new sub-items, owner REV |
| §5 route 1 (universal property) | **fail**: circular (§10.4) | B4 composition for general Γ reopens |
| §5 route 2 (RC lifting) | **pass** for strong-Steiner Γ, and whenever the composite context is homotopical | B4 composition holds there |
| Proposition T (§6) | **pass** (§10.5), for CaTT contexts; L-contexts need the directed model structure (available) | — |
| Cylinder object (§9.1) | **pass** for homotopical A (RC gives the collapse); for other A the collapse is sub-item T-c. Overclaim: Cyl(A) is not a context (§10.5) | the kernel reading is "finite cylinder cells, coinductively invertible" |
| §6 applications (B20, B21, B23, C3 (I)) | **gap**: each needs its own proof that Free_∞(φ) is an equivalence (§10.5) | rows stay "reduced"; that semantic input is now their content |
| C3a (§9.2) | **pass** for strong-Steiner Γ, after adding identities (§10.6); the last paragraph's "in general by the universal property" has route 1's circularity and is withdrawn | C3: C3a done at argument level for strong-Steiner Γ |

### 10.1 Proposition C

The proof idea is right: no syntactic equation relates two terms, so choices made once per point never have to agree with each other, and strict substitution in X does the rest (spec ch. 1 §1.6: "They add no new definitional equalities"; ch. 3 intro: "Marks add no new definitional equalities"). But the statement has three defects.

1. **Choices depend on earlier choices.** The output type of LIFT, J1, J2 mentions ⟦Γ⟧ or lim D. Its interpretation ⟦B⟧(a) is only defined after those object formers have been interpreted, and whether it has a filler depends on that choice (§3.3 says so: "the objects chosen must be the universal ones"). So "suppose for every former the set of cells of type ⟦B⟧(a) is non-empty, then any choice function extends" cannot be stated as written. Read with the earlier choices fixed, "any choice function" is false: a non-universal ⟦Γ⟧ leaves LIFT without fillers.
2. **Marks are judgments, not terms.** The kernel has the judgment Γ ⊢ t m (spec ch. 3, §3.1–3.3). Marked variables may only be substituted by terms whose marks are derivable (ch. 3, "A substitution must preserve marks"). Heads carry declared marks (DES-inv, INIT, LIFT, J2's outputs in `inv`). COH's side condition reads the argument marks μ_γ. So the arity of a former is a marked context (Δ, μ), the points are the valuations satisfying μ's semantic content, a chosen filler must satisfy the head's declared marks, and every mark clause must be sound in X. That last condition is a property of X, not a choice. Proposition C as stated says nothing about it.
3. **Not every kernel rule is a head.** DESC concludes without naming a head (ledger S41(b)); chapter 8's multimap judgment is a fifth judgment form (S40); dcoh_S's lax-functor entry is outside the grammar (S43) (spec ch. 1, §1.6, last paragraph). Proposition C does not cover them.

**Proposition C′ (restated) [reviewed].** Let X be a strict-substitution model of the coherence fragment. List the heads in an order in which each head's arity and output type mention only earlier heads. Suppose, by recursion along that order, with the earlier heads already interpreted:
- (a) for each head h with marked arity (Δ, μ) and output type B, and each point a ∈ X(Δ, μ) (a valuation whose μ-marked cells have μ's semantic content), there is a cell of type ⟦B⟧(a) with the semantic content of h's declared marks;
- (b) each clause of the mark judgment (VAR), (CST), (HEAD), (COH) is sound in X. For (COH) this is the factorization of Theorem U1.1: X with its marks receives a map from F(Δ, μ).

Then any choice of fillers as in (a) extends uniquely to an interpretation of every term, type and mark judgment built from these heads, strictly compatible with substitution. DESC, the multimap judgment and lax-functor entries are excluded until S40, S41(b) and S43 put them in head form.

*Proof.* As in §3.2, by recursion on terms. Substitution is admissible and preserves marks (spec ch. 1 §1.6, Agda-checked), so op[σ][τ] = op[σ ∘ τ] is a well-formed identity of syntax and ⟦σ ∘ τ⟧ again satisfies μ. Marks are interpreted as properties, and (b) makes every derivable mark hold. ∎

What C′ adds to §3.3's table is condition (b) for the clause list in X = S_L(∞Cat). That is the table's "inv, ps marks" row, already owned by T1 (U1, S37). So the reduction of E11 to the table stands. Only the statement changed.

### 10.2 C5w

The chain checks against the verified sources: (U) holds for every computad-cofibrant CaTT model (unit-condition r4, Status, Response 13); an FHM ω-weak equivalence is essentially surjective on every hom at prescribed endpoints (its definition); cells of Free_CaTT(Γ) are CaTT terms over Γ. Two points.

- **The step §3.4 asked to check is not needed.** The map that matters is ẽ : Free_CaTT(Γ) → X(⊤, ⟦Γ⟧), the CaTT map sending the generators to ⟦η_Γ⟧, with the hom's CaTT structure from t : 𝕋_L → 𝕋 (unit-condition r5, the single-hom fragment) and the fixed-pole hom identified as in r4 (the fixed-pole hom presheaf of M_Z is M_{Z(x,y)}). Then ⟦t[η_Γ]⟧ = ẽ(t) literally, since ⟦−⟧ is the CaTT structure evaluated at ⟦η_Γ⟧. And ẽ ∈ W: its realization is Free_∞(Γ) → 𝒦(⊤, Free_∞(Γ)) ≃ Free_∞(Γ), classifying ⟦η_Γ⟧, which is the identity up to equivalence for the universal choice of ⟦Γ⟧. By (U) and two-out-of-three, ẽ ∈ W. Even if the endpoints only matched up to equivalence, conjugating the cell by those equivalences would give a cell with the literal endpoints, so nothing depends on literal equality.
- **The conclusion is existence only.** C5w gives some CaTT term w : t → u. It does not say that the derived cell is w up to a higher cell. That stronger form follows the same way (essential surjectivity one dimension up) but is not claimed.

Verdict: pass. C5a's only remaining condition is the existence table for the rules a closed derivation uses.

### 10.3 B17

Checked: input 1 against the verified response to `conjectures/oriented-lax-limits.md` (mixed currying "by associativity alone" from Gepner–Heine Notation 3.1.3; pullback preservation since Fun^lax(c, −) is a right adjoint); input 3 against unit-condition r5 Known (Campion 2311.00205 Cor. 3.5, strongly loop-free Steiner complexes include strong monoidally); input 4 against relative-coherence r8 Response 18 and its C1 corollary (every partial cylinder P↑Y is strong Steiner, so the generic filler over the collapsed Gray cell exists at any depth). The induction is sound at the level it is written, with these findings.

1. **Gap: marked diagram generators.** The argument identifies stage j with the unrestricted cotensor pullback ⟦Dᵏ, H⟧ʳ. That is the cone category only when the comparison variables over x_j are unmarked. Under L, comparison variables over marked diagram generators are marked declarations, and under P every positive-dimensional one is (`limits-metatheory.md` §5.3, the P/L table). The represented object is then the limit for the localized weight. The verification of `oriented-lax-limits.md` checked that identification only at the first morphism level ("in higher dimensions it is argued … not line by line"). So §4's claim "for every finite Γ" holds for diagrams with no marked generators, under L. **New item B17-m (owner REV):** the marked case, i.e. that the syntactic shapes with marked comparison variables present the localized-weight limit in every dimension.
2. **Convention check owed (B17-o, owner REV).** Strictly, n-cells of ⟦Dᵏ, X⟧ʳ are maps Dⁿ ⊗ Dᵏ → X with ⊗ Ara–Maltsiniotis's tensor (`limits-metatheory.md` §1.1). In ∞Cat, Gepner–Heine give (−) ⊠ C ⊣ Fun^oplax(C, −), and their ⊠ is the Steiner tensor with the source traversing the second factor first (unit-condition r5, Q2(b)). §4 must fix ⟦Dᵏ, −⟧ʳ as the right adjoint of (−) ⊗ Dᵏ for Campion's tensor in the same convention as the strict templates, and check that the Dⁿ ⊗ Dᵏ templates of Tr_n match that order. Mixed currying holds for any associative biclosed tensor, so this is a convention check, not a mathematical gap. B23 shows that orientation slips do happen here, so it should be done explicitly.
3. **Citation fix.** The cone and transfor contexts live over several objects (cells in the homs 𝒦(c, D b)), so they are L-contexts. Input 2 needs the directed comparison: cellular attachments of free L-models are homotopy pushouts in the directed model structure (unit-condition r5 Q2; the directed unit r4 Response 16). The argument is unchanged.
4. "Pullbacks along equivalent spheres are equivalent" needs the two attaching maps to be equivalent as maps into the base, not only the spheres as objects. Input 4 gives exactly that.

### 10.4 §5, route 1: circular

J1 does not apply to an arbitrary transfor m : P → Q. It applies to a horn Horn_n(Γ, γ; c), whose boundary variables are *substituted by F(∂w)* (`limits-metatheory.md` §5.3). So J⁻¹(m) exists only after m has been conjugated to a transfor F(w⁻) → F(w⁺). That conjugation is T̃ := e⁻¹ ; T ; d, which is transfor composition (`limits-metatheory.md` §5.3, endpoint reduction, which cites §6.2 for it). The output λ ∘ (J⁻¹(m) ∗₁ J⁻¹(n)) also goes from F(J⁻¹P) to F(J⁻¹R), not from P to R, and fixing its endpoints with the J2 comparisons is composition again. So route 1 assumes what it defines. It does not give composition for every Γ.

Route 2 (one-rank lifting in the context of two composable transfors, r8 Response 18) passes whenever that context is homotopical: for strong-Steiner Γ, since cone contexts are joins and Gray products of strong-Steiner contexts, and more generally by Theorem H.

**B4 for general Γ reopens (item B4-g, owner REV).** A proposed route, unchecked: every component (m;n)_g can be built locally. Glue m_g and n_g by a filler over Dᵏ ⊗ (D¹ ∨ D¹), then correct its boundary by comparison cells between "(m;n) acting on a boundary term w" and "m then n acting on w". Those comparisons are built by induction on the structure of w as substitution instances of fillers over Q ⊗ (D¹ ∨ D¹) ⊗ D¹ for pasting contexts Q. All of these shapes are Gray products of pasting contexts, hence strong Steiner, so this would need RC only on them, as B17's input 4 does. Whether the comparisons are coherent in all dimensions is the step to check.

### 10.5 Proposition T and the cylinder

**Proposition T: pass.** Free models on finite computads are cofibrant; every object is fibrant (unit-condition r5, Q2); Free(φ) ∈ W by (U), naturality of the unit and two-out-of-three; a weak equivalence between bifibrant objects is a homotopy equivalence; a strict map out of a free model is a substitution. Left homotopies between bifibrant objects can be taken through any fixed good cylinder object, so §9.1's choice is legitimate.

**Cylinder (§9.1): pass as a cylinder object.** Free(A) ⊔ Free(A) → Free(Cyl(A)) is a relative computad. i₀ ∈ W by the attachment argument; r4's own fixed-boundary cylinder (the two endpoint copies glued along the boundary, included in ℰⁿ⁺¹, retracted by identity equivalence data) is the same construction one cell at a time. Three corrections:

1. **Cyl(A) is not a context.** ℰⁿ⁺¹ is FHM's weak walking equivalence: the two-sided coinductive tower of inverses and cancellations, with generators in every rank above n (unit-condition r4: "continue on the cancellations, as in the two-sided coinductive tower"; "any subsequent generator of rank k ≥ n+1"). So Cyl(A) is an infinite computad, and "a substitution B ⊢ Cyl(A)" is infinite data the kernel cannot write. What the kernel can state is finite: a substitution B ⊢ A↑Var(A) (one cylinder cell per generator), with each cylinder cell coinductively invertible. The `inv` caveat at the end of §9.1 is the right one, and it is the whole gap between the semantic and the kernel reading, not a side remark.
2. **The collapse needs a reason.** "a↑ ↦ the unit coherence" is too quick for an arbitrary A. The collapsed endpoints of a↑ are parallel terms with the same strict image, but A need not be homotopical, so RC in A is not available. They are substitution instances of terms over a smaller local context built from a and the pasting contexts of the terms in its boundary. If that local context satisfies RC_id(∞) (for instance when it has a globular lower skeleton, relative-coherence r8 Response 17), it supplies the invertible collapse cell and its ℰ-labelling. In general this is sub-item **T-c (owner REV)**. It affects only the "one cylinder cell per generator" reading. Proposition T's proof works with any good cylinder object, which exists by factoring the fold map.
3. **L-contexts.** The applications use contexts over several objects. For them use the directed model structure (r5 Q2: generators the suspended j_n plus j_* : {x} → D), and label the cylinder cells over object generators with D instead of ℰ¹ (r5: "any coinductively invertible global arrow admits such a labelling"). The directed unit (r4 Response 16) replaces (U). The proof is otherwise unchanged.

**Applications: gap.** Proposition T needs, for each application, that Free_∞(φ) is an equivalence for the *specific* φ. §6 asserts this in one sentence per row. For B23, it needs both Tr₁(Γ) and Cone((D¹)^op ⊗ Γ)[π] to represent lax transfors (B17 twice, including B17-o's orientation) and the realization of the explicit φ to be the Gray-adjunction equivalence. For B20/B21, it needs the realization of Prop. 6.2's φ to be the comparison of two presentations of the lax colimit of the point. For C3 (I), it needs the lift φ̃ to be an equivalence in ∞Cat. These are the remaining content of those rows (owner LSF, as before), not consequences of Proposition T.

### 10.6 C3a (§9.2)

**Pass for strong-Steiner Γ.** The comultiplication lift is one-rank lifting at prescribed faces in the strong-Steiner context Γ ⊗ (Dᵏ ∨_j Dᵏ). Boundaries are automatic: the boundary of a generator's image is its boundary term pushed along the already-built part of δ_Γ, whose strict image is the strict comultiplication's by induction. Strictness on the Γ factor holds because Γ ⊗ Dᵏ is an initial segment of (Γ, x) ⊗ Dᵏ in template order. On the D factor, the two lifts have equal strict images, and RC_id(∞) in the strong-Steiner context makes the space of lifts contractible. That gives invertible comparison cells and all their higher coherences, which is what "coherently by induction" needs. Two amendments:

- **Identities.** (I) needs unit and counit cells *into identities*, so Diag also needs identity k-cells. Lift the strict codegeneracy F(Γ) ⊗ Dᵏ → F(Γ) ⊗ D^{k−1} to a substitution Γ ⊗ D^{k−1} ⊢ Γ ⊗ Dᵏ in the same way, by one-rank lifting in Γ ⊗ D^{k−1}, choosing the lifts for (Γ, x) by extending those for Γ. Compatibility with the decomposition follows exactly as for δ.
- **Withdrawn:** "in general by the universal property once ⟦Γ⟧ exists (compose in the hom 𝒦(⟦Γ⟧, C) and transport along LIFT)". Transporting along LIFT's comparison cells needs composition in Diag, as in §10.4. For non-strong-Steiner Γ, what stands is "whenever Γ ⊗ (Dᵏ ∨_j Dᵏ) and Γ ⊗ D^{k−1} are homotopical" (Theorem H).

### 10.7 Open items after the review

| Item | Owner | Status |
|---|---|---|
| B17-m: marked diagram generators (localized weight) in every dimension | REV | **closed 2026-12-14** (criterion proved, `conjectures/answered/lax-functor-invertibility-2026-12-14.md`; §10.8) |
| B17-o: convention check of ⟦Dᵏ, −⟧ʳ against the Tr_n templates | REV | **closed** (§10.8) |
| B4-g: composition of transfors for non-homotopical Γ (local-filler route, §10.4) | REV | open |
| Semantic equivalence of φ for B20, B21, B23 and C3 (I) | LSF | open (row content) |
| Mark clauses sound in S_L(∞Cat) (condition (b) of C′) | T1 (U1, S37) | already tracked |
| T-c: the collapse Cyl(A) → A for non-homotopical A (§10.5, point 2) | REV | open |
| Kernel certification (`inv`) of Proposition T's cylinder cells | T1 | already tracked (§9.4 item 3) |

### 10.8 Repair work, round 1 (REV)

**B17-o: closed (conventions agree).** The strict cotensor ⟦Dᵏ, X⟧ʳ = Hom_oplax(Dᵏ, X) has n-cells Dⁿ ⊗ Dᵏ → X in Ara–Maltsiniotis's tensor (`limits-metatheory.md` §1.1; `conventions.md` §3.2). In that tensor the source of a square traverses the second factor first (`conventions.md` §3.1, computed from the Leibniz formula). Gepner–Heine's ⊠ is the Steiner tensor with the same orientation, and Campion's tensor extends it (unit-condition r5, Q2(b), checked against Gepner–Heine §2.8). Their (−) ⊠ C ⊣ Fun^oplax(C, −) (Notation 3.1.3) is therefore the ∞-extension of AM's (−) ⊗ B ⊣ Hom_oplax(B, −), with the same factor order. So §4's ⟦Dᵏ, −⟧ʳ is Fun^oplax(Dᵏ, −), and its n-cells are maps Dⁿ ⊗ Dᵏ → X exactly as in the strict Theorem A. Direct check at n = k = 1: in D¹_t ⊗ D¹_i with H = 𝒦(c, D y) and the cone cell p_f : p_y ⇒ p_x ∗₀ f, the square's source is (0⊗i);(t⊗1) = p⁻_f ∗₁ (m_x ∗₀ f) and its target is (t⊗0);(1⊗i) = m_y ∗₁ p⁺_f. That is literally Tr₁'s m_f (`specified-cones.md` §4.1). Higher (n, k) follow on both sides from the same tensor differential with the Koszul sign. So no orientation mismatch exists between the strict and ∞ sides. What remains is purely strict and already part of the strict matching: that Tr_n's iterated partial cylinders over x present AM's Dⁿ ⊗ Dᵏ in every rank.

**B17-m: reduced to one general statement.** Under coherent marking, the cone cells and all transfor comparison variables over a marked k-generator x are marked. Semantically, marking inverts them, so the syntactic side at stage j becomes Dⁿ ⊗ Dᵏ with the atoms e ⊗ τ_k inverted, for every cell e of Dⁿ. The localized weight replaces Dᵏ by the walking k-equivalence ℰᵏ, so the semantic side becomes maps Dⁿ ⊗ ℰᵏ → H (Dⁿ ⊗ − is a left adjoint). There is a comparison map from the first to the second: X ⊗ (Dᵏ → ℰᵏ) inverts every atom (unit-condition r4, the invertibility argument at "If one positive input is invertible"). B17-m holds iff this map is an equivalence for X = Dⁿ. That is exactly the criterion of `invertibility-markings.md` Conjecture 2.2′: invertibility in Fun^lax(X, Z) is detected by the atoms x ⊗ top. It is known for X = D¹, k = 1 (gray-vs-cartesian Lemma S3). A short literature search found no general statement. Following standards 2, 11 and 12, it is posed in general (every X, both variables) as **`conjectures/answered/lax-functor-invertibility-2026-12-14.md`**, ready to send. The same answer would also settle Conjecture 2.2′ and let `ps` replace `ps*` in (PS-fac). In-house next step: the case X = Dᵐ by induction on m, using the cell-attachment presentation of Dᵐ ⊗ Dᵏ.

**B17-m: closed 2026-12-14.** The criterion is proved for every X and n (researcher, verified: `conjectures/answered/lax-functor-invertibility-2026-12-14.md`). With X = Dⁿ, Dⁿ ⊗ (Dᵏ → ℰᵏ) is the localization at the atoms e ⊗ τ_k, so the comparison above is an equivalence and the marked syntactic shapes present the localized-weight limit in every dimension.

**Still open, owner REV:** B4-g, T-c.

## 11. The semantic equivalences for B20, B21, B23 and C3 (I) (2026-12-14, LSF)

§10.5 left one gap per application of Proposition T: a proof that the realization of the *specific* φ is an equivalence. This section gives those proofs. B20 and B23 do not need the lax-colimit or Gray-adjunction comparisons that §6 cited. Both follow from one lemma about substitutions that match generators one to one (Lemma G). C3 (I) follows from the lax-functor invertibility criterion (verified 2026-12-14). Everything here is **[argued]**.

| Row | Result here | Hypothesis | Left |
|---|---|---|---|
| B20 (B6, every dimension) | Free_∞(φ) is an equivalence for Prop. 6.2's φ. So 𝒦(Γ) ≃ ΣΓ, with ψ built explicitly by lifting (§11.3) | every globular Γ | independent check; the certified `inv` form (T1) |
| B21 (Step B, every level k) | Free_∞(φ_k) is an equivalence, for any φ_k given by lifting (§11.4) | Γ strongly loop-free Steiner, or loop-free Steiner (via the D3 answer) | Γ globular with directed cycles (B21-g, LSF); independent check |
| B23 | Tr₁(Γ; c) ≃ Cone((D¹)^op ⊗ Γ; c)[π]; strict comparison checked on chains for every Γ (§11.5) | Tr₁(Γ; c) homotopical, e.g. Γ strong Steiner | the level-n form (B23-n, LSF); independent check |
| C3 (I) | φ̃ is invertible in Fun^lax(Dⁿ, ⟦C⟧) (§11.6) | none | the kernel form: turning the semantic inverse into terms needs T1's marked (U) (U1, S37) |

### 11.1 Inputs

- **(X)** Free models on finite contexts are built by cellular attachments, and each attachment is a homotopy pushout (unit-condition r5, Known (X); for contexts over several objects, the directed model structure, r5 Q2 and r4 Response 16, as in §10.3 point 3). So for every (∞,ω)-category X, Map(Free_∞(A, g : S), X) is the pullback of Map(Free_∞A, X) → Map(∂Dᵐ, X) ← Map(Dᵐ, X). Its fibre over u is hom_X(S(u)), the space of cells of X with boundary ⟦S⟧(u).
- **(H)** Γ is *homotopical* when the comparison c_Γ : Free_∞(Γ) → F(Γ), the realization of the strict-image map, is an equivalence (§1.1). c is natural in substitutions: c_B ∘ Free_∞(σ) = F(σ) ∘ c_A for σ : B ⊢ A. Homotopical contexts include strongly loop-free Steiner contexts (r9 item 8, Campion) and loop-free Steiner contexts (`strict-equals-weak-steiner.md`, Theorem A) (§1). Contexts free on a globular set are homotopical too. They satisfy RC_id(∞) by operadic contraction (relative-coherence r8, Response 17, base case: "free on a globular set … strictification lifts prescribed boundaries by operadic contraction"), and RC_id(∞) ⟺ homotopical (r8 Response 18). This covers globular contexts with loops.
- **(L1)** One-rank lifting (r8 Response 18): in a homotopical context, a strict cell whose boundary is the strict image of a given parallel pair of terms lifts to a term with that boundary.

### 11.2 Lemma F and Lemma G

**Lemma F (reshaping a generator).** Let Q be a context, S a type over Q, and suppose Q and (Q, x : S) are homotopical. Let κ be a term over (Q, x : S) whose strict image is x, and let S′ be its type. Then:
1. (Q, x : S′) is homotopical;
2. for every X and every u : Free_∞Q → X, the map hom_X(S(u)) → hom_X(S′(u)), s ↦ ⟦κ⟧(u, s), is an equivalence of spaces.

*Proof.* π(κ) = x, so π(S′) = π(S) and F(Q, x : S′) = F(Q, x : S). The two attaching maps ⟦S⟧, ⟦S′⟧ : ∂D → Free_∞Q agree after c_Q, which is an equivalence. So they lie in the same component of Map(∂D, Free_∞Q), and the homotopy pushouts along them are equivalent under Free_∞Q (§10.3 point 4).
- *Point 1.* (Q, x : S) is homotopical, so the strict square F(Q) ← ∂D → D → F(Q, x : S) is a homotopy pushout. That square is the same for S′.
- *Point 2.* The substitution x ↦ κ is a map (Q, x : S) ⊢ (Q, x : S′) under Q. Its strict image is the identity of F(Q, x : S). By naturality of c and two-out-of-three, its realization Free_∞(Q, x : S′) → Free_∞(Q, x : S) is an equivalence under Free_∞Q. Mapping into X and taking fibres over u (input (X)) gives the map of point 2. ∎

**Lemma G (generator-wise reshaping).** Let A, B be finite contexts and φ : B ⊢ A a substitution. Suppose there is an order-preserving bijection g ↦ g′ from the generators of A to those of B (each in declaration order) such that:
- φ(g) is a term over B_{≤g′} with strict image g′;
- every initial segment B_{≤g′} is homotopical.

Then Free_∞(φ) is an equivalence. Moreover A is homotopical and F(φ) is an isomorphism.

*Proof.* By Yoneda it is enough that φ* : Map(Free_∞B, X) → Map(Free_∞A, X) is an equivalence, naturally in X. Use induction along the bijection. φ restricts to B_{≤g′} ⊢ A_{≤g} because the bijection preserves order. By (X), the restriction maps Map(Free_∞B_{≤g′}, X) → Map(Free_∞B_{<g′}, X) and its analogue for A are fibrations of spaces. φ* is a map between them, and it is an equivalence on the bases by induction. Over u, the fibre map sends s ∈ hom_X(type(g′)(u)) to ⟦φ(g)⟧(u, s) ∈ hom_X(type(g)\[φ](u)). This is Lemma F with Q = B_{<g′}, S = type(g′), κ = φ(g), S′ = type(g)[φ]. So it is an equivalence, and so is the total map.

F(φ) sends generators bijectively to generators, compatibly with types, so it is an isomorphism. Then c_A = F(φ)⁻¹ ∘ c_B ∘ Free_∞(φ) is an equivalence. ∎

**Corollary G′.** Under the hypotheses of Lemma G, φ is an equivalence of contexts. The inverse ψ : A ⊢ B can be written down. Define ψ(g′) generator by generator: it is the lift (L1), in the homotopical A, of the strict cell F(φ)⁻¹(g′) at the prescribed type type(g′)[ψ]. The homotopies ψφ ≃ id and φψ ≃ id are cylinder cells given by Proposition T. Their kernel reading passes for these contexts, since A and B are homotopical (§10.5, "pass for homotopical A"). So T-c is not needed here. The certified `inv` form stays with T1 (§9.4 item 3).

### 11.3 B20: the free object is the lax colimit of the point, in every dimension

Take A = 𝒦(Γ), B = ΣΓ, φ as in Prop. 6.2 (`specified-cones.md` §6.2), and the bijection ⊤ ↦ ⊤, c ↦ c, q_t ↦ s_t, in the declaration order of Γ.
- *φ(q_t) lies over B_{≤s_t} and has strict image s_t.* φ(q_x) = s_x. For dim t = m ≥ 1, φ(q_t) = coh_{D^{m+1}, A→B}[χ_t] with χ_t classifying s_t. The proof of Prop. 6.2 shows it uses exactly cl(s_t). A coherence over the disk D^{m+1} has as strict image its unique top cell (strict models interpret coherences as composites, relative-coherence §1), which χ_t sends to s_t.
- *Initial segments of ΣΓ are homotopical.* They are free on globular sets, input (H).

So Lemma G applies for **every globular Γ, in every dimension**. 𝒦(Γ) is homotopical, and 𝒦(Γ) ≃ ΣΓ by Corollary G′.

This replaces the route of `specified-cones.md` §6.4 (ψ by transport, then Conjecture N at depth dim Γ − 1 for H′). The explicit ψ, H, H′ of Theorem 6.3 and Prop. 6.4/6.5 remain valid as explicit witnesses in dimension ≤ 2. For dimension ≥ 3, ψ comes from (L1) and the homotopies from Proposition T.

*Remark (F11c's relative form).* The same proof applies to colim^lax_{Dᵏ}[const A] whenever the family-side context is homotopical: φ's components are again unary coherences over disks. The family side for a general A is not globular, so this needs a homotopicality check per A. F11c only uses Dᵏ.

### 11.4 B21: Step B at every level

Let C_k be the level-k cocone transfor context over the constant diagram (coTr_k(Γ; c) with the diagram substituted by const ⊤). Let F_k be the family transfor context of the same orientation, the iterated partial cylinder of ΣΓ over the s's with ⊤ and c fixed (`specified-cones.md` §6.5). They have the same generators.

**Strict comparison (S21) [argued, chain level, every Γ, every k].** F(C_k) ≅ F(F_k) along the generator bijection. On chains, the join gives ∂(v ⋆ c) = ∂v ⋆ c + (−1)^{|v|+1} v for |v| ≥ 1 and ∂(x ⋆ c) = c − x. The constant diagram sends every positive generator of Γ to 0 and every object to ⊤. So ∂q_t = q_{∂t} for |t| ≥ 1 and ∂q_x = c − ⊤. These are ΣΓ's ∂s_t = s_{∂t} and ∂s_x = c − ⊤. The partial cylinders over q's and over s's then agree: e ⊗ t = 0 = e ⊗ c = e ⊗ ⊤ for positive e, since those generators are fixed. When F_k is loop-free unital Steiner, Steiner's theorem (math/0403237, the ν ⊣ λ equivalence on loop-free unital complexes) turns the chain-level match into the ω-categorical one. Compare boundary cells by induction along the generators: λ is injective on cells of ν(K).

**Theorem.** If F_k is homotopical, Free_∞(φ_k) is an equivalence for every substitution φ_k : F_k ⊢ C_k that extends φ and sends each generator to a term of strict image the corresponding generator. Such a φ_k exists: build it generator by generator by (L1) in F_k, using S21 for the strict boundaries. Hence C_k ≃ F_k (Corollary G′).

F_k is the suspension of a Gray product Dᵏ ⊗ Γ, in coTr's orientation. It is homotopical, with homotopical initial segments, in these cases:
- Γ strongly loop-free Steiner, by Gray products and suspension (Ara–Maltsiniotis App. A);
- Γ loop-free Steiner: Dᵏ ⊗ Γ is loop-free by Lemma 6.1 of the D3 answer, Γ ⊗ Dᵏ by its odd duality (`conjectures/answered/loop-free-steiner-tensor-2026-12-14.md` §6.1, §8), and loop-free Steiner complexes are homotopical by input (H).

Initial segments of a (strongly) loop-free unital Steiner basis that are closed under supports are again of that kind.

So B21 holds at every level for these Γ. This includes every graph without directed cycles, since such a graph is strongly loop-free.

**Left: B21-g (owner LSF).** Γ globular with a directed cycle, for example the endo-arrow, at level k ≥ 1. The question is whether Σ(Dᵏ ⊗ Γ) is homotopical. Level 0 holds for every globular Γ (§11.3). If F_k is not homotopical, then by r8 Response 18 F_k fails RC_id(∞), and the generator-wise route has no lifting tool. The fallback is the semantic route: B17's dual presents C_k, and the cell-attachment argument of §4 applied to ΣΓ presents F_k. That route needs the strict "collapsed Gray cylinder = suspension" identification in ∞Cat.

### 11.5 B23: horns are cones, with (D¹)^op

Take A = Cone(J ⊗ Γ; c)[π] with J = (+ → −), B = Tr₁(Γ; c), and the bijection c ↦ c, diagram generators to themselves, p_{t^±} ↦ p^±_t, p_{t↑} ↦ m_t.

**Strict comparison (S23) [argued, chain level, every Γ].** Conventions: ∂(c ⋆ v) = v − c ⋆ ∂v, so that p_f : p_y ⇒ p_x ∗₀ f as in `specified-cones.md` §4.4, and ∂(j ⊗ t) = ∂j ⊗ t − j ⊗ ∂t with ∂j = (−) − (+). Since π kills t↑,

```
∂p_{t↑} = −p_{∂(t↑)} = p_{t⁺} − p_{t⁻} + p_{(∂⁺t)↑} − p_{(∂⁻t)↑}.
```

On the Tr₁ side, m_t = i ⊗ p_t (transfor index first, diagram fixed so i ⊗ t = 0), and

```
∂m_t = ∂i ⊗ p_t − i ⊗ ∂p_t = p⁺_t − p⁻_t + m_{∂⁺t} − m_{∂⁻t}.
```

These are the same formula under the bijection, for every dimension of t. At t = f this is §4.4's matching of p_{f↑} with m_f : p⁻_f ∗₁ (m_x ∗₀ f) ⇛ m_y ∗₁ p⁺_f. Tr₁(Γ; c) is a partial cylinder of a join, so it is strong Steiner when Γ is (§5, route 2; REV §10.4). Steiner's theorem turns the chain match into F(A) ≅ F(B), as in §11.4.

**Theorem.** If Tr₁(Γ; c) is homotopical (for instance Γ strongly loop-free Steiner), build φ : Tr₁(Γ; c) ⊢ Cone(J ⊗ Γ; c)[π] by (L1) in Tr₁, generator by generator, with strict images given by S23. Its values are §4.4's "m up to unitors and κ's". Lemma G gives Free_∞(φ) an equivalence, and Corollary G′ gives **Tr₁(Γ; c) ≃ Cone((D¹)^op ⊗ Γ; c)[π]**. B17 no longer uses this comparison (§4), so B23 is now a consistency result, not a dependency.

**Left: B23-n (owner LSF).** The level-n form Tr_n(Γ; c) ≃ Cone((Dⁿ)° ⊗ Γ; c)[π], where (−)° reverses cells of every dimension (for n = 1 this is (D¹)^op). The same chain computation gives ∂p_{e⊗t} = −p_{∂e⊗t} − (−1)^{|e|} p_{e⊗∂t} against ∂(e ⊗ p_t) = ∂e ⊗ p_t − (−1)^{|e|} e ⊗ p_{∂t}. These agree once ∂e is negated, which is what (−)° does. What remains is identifying Tr_n's strict complex with Dⁿ ⊗ (c ⋆ Γ) relative to (c, Γ). That is the strict half of B17-o's last sentence. The rest is Lemma G, as for n = 1.

### 11.6 C3 (I): the lift φ̃ is invertible

Setting of `free-objects-proofs.md` §2.2a: φ is an invertible (k + 1)-cell of Diag(∂Dⁿ, C), y a k-cell of Diag(Dⁿ, C) with r(y) = φ's source, and φ̃ the lift from (L). A (k + 1)-cell of Diag(X, C) is a map X ⊗ D^{k+1} → C, i.e. a (k + 1)-cell of Fun^lax(X, C) in the convention of the criterion.

**Proposition I [argued].** ⟦φ̃⟧ is invertible in Fun^lax(Dⁿ, ⟦C⟧).

*Proof.* By the criterion with Q3 (`conjectures/answered/lax-functor-invertibility-2026-12-14.md`, verified: for Steiner X, a cell of Fun^lax(X, Z) is invertible iff its adjunct inverts the atoms b ⊗ τ_{k+1}, b in the basis), it is enough that φ̃'s component at every basis cell b of Dⁿ is invertible.
- *b in ∂Dⁿ.* The component is φ's. φ is invertible in Fun^lax(∂Dⁿ, ⟦C⟧), so by the criterion's "only if" direction (Q1, any X) its atoms are invertible.
- *b the top cell d.* b ⊗ τ_{k+1} = (d ⊗ τ_k)↑ is one of the new top variables x↑ of Step 1. Lemma T makes every new x↑ invertible: a composite of coherences, counits and transport cylinders, invertible by Benjamin–Markakis–Sarti.

So ⟦φ̃⟧ is invertible. ∎

This is the semantic input §10.5 asked for. It does not use Proposition T, and it does not use Diag's composition. So, semantically, (I) no longer depends on C3a. With Ara–Lucas in the strict model, C3b's semantic content is complete in both models.

**Kernel form.** Syntactically, (I) asks for terms: an inverse ψ in Diag, using C3a's composition and identities (§9.2, §10.6), together with unit and counit cells. The atom components of φ̃ have `inv` marks: the boundary ones by restriction of φ's mark, the top ones by (COH)/(HEAD) closure. Free_CaTT(Δ, μ) with these marks realizes to the localization Dⁿ ⊗ D^{k+1}[atoms⁻¹] ≃ Dⁿ ⊗ ℰ^{k+1} (Q1). In that localization ψ, η, ε exist. C5w's essential surjectivity at prescribed endpoints (§10.2) then turns them into terms one component at a time, provided the marked free model satisfies (U). That proviso is T1's U1/S37 (the mark clauses sound in S_L(∞Cat), condition (b) of C′), already tracked. The alternative, a direct (PI) recursion, is no longer needed for soundness, so it is not pursued.

### 11.7 Open items after §11

| Item | Owner | Status |
|---|---|---|
| Independent check of Lemmas F, G, S21, S23 and Proposition I | requested (REV or a fresh reviewer) | open |
| B21-g: Step B for globular Γ with directed cycles (homotopicality of Σ(Dᵏ ⊗ Γ), or the semantic route) | LSF | open |
| B23-n: the level-n horn comparison (strict identification of Tr_n with Dⁿ ⊗ (c ⋆ Γ)) | LSF | open |
| Kernel form of C3 (I) | LSF (C3-IK) | **closed at argument level** (§11.9), given condition (b) of C′ (T1: U1, S37) |

### 11.8 Independent review of §11 (REV, 2026-12-14)

| Item | Verdict |
|---|---|
| Lemma F | **pass**, one wording fix (below) |
| Lemma G, Corollary G′ | **pass** |
| §11.3, B20 for every globular Γ | **pass** |
| S21 and the B21 theorem | **pass**, one wording fix: the direction of the Steiner comparison |
| S23 and the B23 theorem | **pass**. The signs were recomputed. The example "Γ strongly loop-free Steiner ⇒ Tr₁(Γ; c) homotopical" needed a lemma that no note proved. It is proved below as Lemma PC |
| Proposition I | **pass** |
| Kernel form of C3 (I) | **gap in attribution**: the proviso is not T1's condition C′(b) (below) |

**Lemma F, point 1.** The sentence "they lie in the same component of Map(∂D, Free_∞Q)" is true, since c_Q is an equivalence and c_Q⟦S⟧ = c_Q⟦S′⟧ literally. But point 1 does not need it. c_{(Q, x : S′)} is the map of homotopy pushouts induced by the map of spans (c_Q, id, id), from Free_∞Q ← ∂D → D along ⟦S′⟧ to F(Q) ← ∂D → D along π(S′) = π(S). The square commutes strictly. Each leg is an equivalence. The target pushout is F(Q, x : S), because Q and (Q, x : S) are homotopical. So the comparison is an equivalence. Point 2 and Lemma G then check as written: σ = (x ↦ κ) has strict image the identity; naturality of c and two-out-of-three give the equivalence under Free_∞Q; the fibre over u is s ↦ ⟦κ⟧(u, s). In Lemma G, the A-side fibre over φ*(u) is hom_X(type(g)(φ*u)) = hom_X(type(g)\[φ](u)). F(φ) is an isomorphism because it is a map of polygraphs that is bijective on generators and boundary-preserving, and by induction it is an isomorphism on the lower skeleta.

**§11.3.** φ(q_t) is a unary operation-case coherence over D^{m+1}. Its strict image is the unique (m+1)-cell of F(D^{m+1}) with non-identical boundary, so χ_t sends it to s_t. The initial segments of ΣΓ in Γ's order are free on globular sets. Pass for every globular Γ.

**S21, direction.** F(C_k) is not known in advance to be ν of a complex, so "λ is injective on cells of ν(K)" can only be used inside ν(K_F) = F(F_k). Build the strict functor F(C_k) → ν(K_F) generator by generator, sending each generator to the corresponding atom. Its boundary condition holds because the image of the boundary cell and the atom's boundary are cells of ν(K_F) with the same chain (S21), and λ is injective there. That functor is bijective on generators and boundary-preserving, hence an isomorphism. The identification F_k ≅ Σ(Dᵏ ⊗ Γ) also checks on chains: ∂m_x = s⁺_x − s⁻_x − i ⊗ (c − ⊤) = s⁺_x − s⁻_x, as for Σ(i ⊗ x). The loop-free case uses the verified fallback of the D3 answer (strongly loop-free ⊗ loop-free is loop-free, its Lemma 6.1, both positions).

**S23.** Recomputed with ∂(c ⋆ v) = v − c ⋆ ∂v and ∂(j ⊗ t) = ∂j ⊗ t − j ⊗ ∂t, ∂j = (−) − (+). Both sides give p⁺_t − p⁻_t + m_{∂⁺t} − m_{∂⁻t} under the bijection. Pass.

**Lemma PC [proved here].** If Γ is strongly loop-free, then so is Tr₁(Γ; c), the partial cylinder of c ⋆ Γ over the p's with c and Γ fixed.

*Proof.* Tr₁'s complex is the quotient of D¹ ⊗ (c ⋆ Γ) that deletes i ⊗ f and identifies 0 ⊗ f = 1 ⊗ f for f ∈ F = {c} ∪ Γ. D¹ ⊗ (c ⋆ Γ) is strongly loop-free (Ara–Maltsiniotis: joins and Gray products preserve strong loop-freeness). The quotient can delete edges of the relation ≤_N (by cancellation or deletion) but cannot create them, so every edge of the quotient lifts to an edge of D¹ ⊗ (c ⋆ Γ). A cycle in the quotient that never uses a merged vertex lifts to a cycle upstairs, which is impossible. Now consider a cycle through a merged vertex f.
- *f ∈ Γ.* Every edge out of an element of Γ goes to an element of Γ. Edges are a < b for a ∈ supp ∂⁻b, or b ∈ supp ∂⁺a. Γ's boundaries lie in Γ. A p-element contains t ∈ Γ only positively, since ∂p_t = t − p_{∂t}, so p_t < t and never t < p_t. And c occurs in no positive part. So the cycle lies in Γ, which is strongly loop-free.
- *f = c.* Nothing is below c: c is in no ∂⁺, and it has no boundary. So c lies on no cycle.
∎

For Tr_n with n ≥ 2, the fixed set also contains the lower transfor variables, so the argument does not apply as it stands. §11 does not need that case, and it belongs with B23-n. A script checks Lemma PC directly on six shapes (arrow, two composable arrows, span, triangle, 2-globe, 3-globe): `tools/tr1_partial_cylinder_slf.py`, all strongly loop-free. Lemma PC also supplies the step that §5 route 2 and REV §10.4 took for granted ("cone contexts are joins and Gray products of strong-Steiner contexts"). Those are partial cylinders, not plain Gray products. With Lemma PC, the §10.4 verdict on route 2 stands.

**Proposition I.** Checked against the verified criterion (Q1 for the boundary atoms, any X; Q3 for the basis of Dⁿ) and against Lemma T (`free-objects-proofs.md` §2.2a: x↑ is a composite of associators, counits, unitors and a transport cylinder, all invertible). The atoms over τ_{k+1} of Dⁿ ⊗ D^{k+1} are b ⊗ τ_{k+1} for b ∈ ∂Dⁿ (φ's) and d ⊗ τ_{k+1} = (d ⊗ τ_k)↑ (Lemma T's). The free target generator d ⊗ τ_k⁺ is not an atom over τ_{k+1}, so it needs no check. Pass. (I) no longer depends on C3a semantically.

**Kernel form: misattributed proviso.** The step "provided the marked free model satisfies (U)" is not condition (b) of C′ (soundness of the mark clauses in S_L(∞Cat)), and not U1/S37. It is a unit condition for the marked free model Free_CaTT(Δ, μ). It plausibly follows from the verified (U), which holds for every computad-cofibrant model. The destructors and their `inv` marks ((DES), (DES-inv): t⁻ˡ, t⁻ʳ, λ_t, ρ_t, again marked) generate a cellular tower, so the marked free model is a free model on an infinite computad. The step left is to show that this tower presents FHM's ℰ, i.e. that its realization is the localization at the marked cells. Then (U) applies directly. **New item C3-IK (owner LSF):** identify the marked free model as computad-cofibrant with realization the localization at its marked cells.

### 11.9 C3-IK: the marked free model is cofibrant and realizes to the localization (LSF, 2026-12-14)

REV's §11.8 left one item for LSF: identify the marked free model 𝔐(Δ, μ) as computad-cofibrant, with realization the localization at its marked cells. Here 𝔐(Δ, μ) is the kernel's free model on a context Δ with `inv` marks μ, destructors (DES) and (DES-inv) included (spec ch. 3 §3.3). The S21 wording fix of §11.8 (build F(C_k) → ν(K_F) generator by generator, and use λ-injectivity only inside ν(K_F)) is adopted as REV wrote it.

**Literature.** Benjamin–Champin–Markakis, *Computads with invertible generators for weak ω-categories* (arXiv 2606.30254, June 2026), is the general framework for this. **[paper]**, checked against the arXiv text:
- invertibility structures are coinductive: a left inverse, a right inverse, left and right units, and structures on the units (Def. 4.8);
- such structures on x correspond naturally to maps Kℰ^{n+1} → X sending the forward generator to x (Prop. 4.14);
- ℰ^{n+1} is the walking equivalence whose source inclusion j_n is the generating trivial cofibration of Fujii et al. (Example 3.3);
- free ω-categories on computads with invertible generators are free on ordinary computads (Thm 4.4, Cor 4.5), hence cofibrant (Cor 4.6);
- separate left and right inverses give the same notion as one two-sided inverse (Remark 4.9, citing Rice and Fujii–Hoshino–Maehara Prop. 3.3.1).

**Proposition IK [argued].** Let (Δ, μ) be a finite marked context.
1. The underlying CaTT model of 𝔐(Δ, μ) is Free_CaTT(Δ^μ), the free model on an infinite computad Δ^μ. Hence it is computad-cofibrant, and (U) applies to it (unit-condition r4, Response 13: (U) holds for every computad-cofibrant model).
2. Assume the mark clauses are sound in S_L(∞Cat), that is, condition (b) of C′ (T1: U1, S37). Then the realization Free_∞(Δ) → ⟦𝔐(Δ, μ)⟧ is the localization of Free_∞(Δ) at the cells whose `inv` mark is derivable. Equivalently, it is the localization at μ.

*Proof of 1.* No equation involves the destructor heads (spec ch. 3: "There is no β or η"), and (DES) depends only on the judgment t inv. So each destructor term is a new generator for the CaTT operations. Put Δ₀ = Δ, and let Δ_{k+1} add the four generators t⁻ˡ, t⁻ʳ, λ_t, ρ_t, with (DES)'s types, for every term t of Free(Δ_k) whose `inv` mark is derivable and that has not been destructed yet. Δ^μ = ⋃ Δ_k is a relative computad over Δ, and the cells of 𝔐(Δ, μ) are exactly the CaTT terms over Δ^μ. So it is an I-cell complex. (BCM's coreflection, Thm 4.4, gives the same conclusion for the generator-only part. The kernel's tower is larger, but it is still cellular.)

*Proof of 2.* Each step Δ_k ⊂ Δ_{k+1} attaches destructor data along cells t that are marked at stage k. Group the attachments by the cell they start from. The towers over marked generators of μ (t⁻ˡ, t⁻ʳ, λ, ρ, then the towers over λ and ρ, and so on) are exactly BCM's invertibility structures. So attaching them is a pushout along D^{n+1} → Kℰ^{n+1}, top cell ↦ x (Prop. 4.14). In the coinductively complete theory, this map is the localization at the top cell. Its maps into X are the invertible (n+1)-cells, by FHM's characterization that BCM cite, and both sides are equivalent to Map(D^n, X) through the source.

All other attachments are extra towers of the same shape, Kℰ attached along a cell u that is already invertible in the realization of the previous stage:
- the towers over t⁻ˡ and t⁻ʳ that (DES-inv) adds: these are inverses of t;
- the towers over derived marked terms (coherences, composites, Gray cells): these are invertible by condition (b) of C′.

A pushout of a localization along a map that already inverts the cell is an equivalence. So these attachments do not change the realization.

Transfinite composition of homotopy pushouts (attachments along cofibrations between cofibrant objects, r5 Known (X)) gives ⟦𝔐(Δ, μ)⟧ ≃ Free_∞(Δ)[μ⁻¹]. The two localizations, at μ and at all derivably marked cells, agree by (b). ∎

**Consequence for C3 (I), kernel form.** Take Δ = Dⁿ ⊗ D^{k+1} with its atom components marked (§11.6). Its realization is Dⁿ ⊗ D^{k+1}[atoms⁻¹] ≃ Dⁿ ⊗ ℰ^{k+1} (Q1). There the generic cell is invertible. By part 1, C5w's argument (§10.2: (U) and essential surjectivity on homs at prescribed endpoints) runs for 𝔐(Δ, μ) unchanged. It turns the semantic inverse, unit and counit into terms, one component at a time. So the kernel form of (I) holds given condition (b) of C′. That condition is T1's item, already tracked, and it is the only proviso. **C3-IK is closed at argument level.**

**REV check of §11.9 (2026-12-14): pass, with one attribution fix.** The citations to Benjamin–Champin–Markakis (arXiv 2606.30254v1) were checked against the PDF.
- Thm 4.4: "The inclusion Comp ↪ iComp admits a right adjoint R."
- Cor 4.5: ω-categories generated by computads with invertible generators are generated by ordinary computads.
- Cor 4.6: they are cofibrant.
- Def 4.8: invertibility structures are coinductive, by destructors.
- Remark 4.9: one-sided inverses agree with a two-sided inverse (Rice; FHM Prop. 3.3.1).
- Prop 4.14: Inv_{X,x} ≅ maps Kℰ^{n+1} → X sending the forward generator to x.
- Example 3.3: ℰ^{n+1} and j_n, used by Fujii et al. to characterise equifibrations.

All of these say what §11.9 claims. **Attribution fix.** BCM do not prove that D^{n+1} → Kℰ^{n+1} is a localization. Their Remark 4.7 lists localization as a belief about future use. That step comes from this project's verified sources: j_n ∈ W (unit-condition r4, Response 4 and its Status) and fibrancy of every object (r5 Q2). Map(Kℰ^{n+1}, X) ≃ Map(Dⁿ, X) through the source. The invertible part of Map(D^{n+1}, X) is ≃ Map(Dⁿ, X) too, since the space of pairs (target, invertible cell from a fixed source) is a based path space. So restriction is an equivalence onto the invertible component, which is what §11.9's sentence asserts. Part 1 is right: the kernel's tower (DES with DES-inv) is BCM's structure on each marked generator, plus extra towers rooted at t⁻ˡ, t⁻ʳ and at derived marked terms. Each destructor generator lies in exactly one tower, so the grouping is a partition. For contexts over several objects, read (U) as the directed unit (r4 Response 16). **C3-IK closed at argument level. The kernel form of C3 (I) is conditional only on C′(b) (T1).**

### 11.10 B21-g and B23-n: progress (LSF, 2026-12-14)

**B21-g, graphs at level 1: closed [argued].** Let Γ be a graph, loops and cycles allowed. Then D¹ ⊗ Γ is a positive 2-polygraph: every 2-generator i ⊗ f runs between composites of two non-identity edges. So D¹ ⊗ Γ is homotopical (Chanavat 2603.22242, Cor. 3.39, with the repair in `strict-equals-weak-steiner.md`, Theorem 8), and so are its initial segments and its suspension F₁ = Σ(D¹ ⊗ Γ).

For non-Steiner Γ, the strict comparison S21 cannot go through λ, since a loop has ∂f = 0. It goes through Ara–Lucas instead. F(C₁) and F(F₁) are both the strict Gray cylinder relative to the fixed part:
- F(C₁) on F(𝒦(Γ));
- F(F₁) on F(ΣΓ).

These are isomorphic because F(𝒦(Γ)) ≅ F(ΣΓ): strict identities vanish, which is the §11.3 bijection. The partial-cylinder context presents the strict relative Gray cylinder generator by generator. This is the Ara–Lucas description of the generators p ⊗ q, together with the lift rules of `specified-cones.md` §4.1, which are the Gray boundary formula. The theorem of §11.4 then applies. So Step B at level 1 holds for every graph.

**B21-g in general: open, posed in general.** Higher levels k and higher-dimensional globular Γ with loops need Σ(Dᵏ ⊗ Γ) to be homotopical. Positivity no longer suffices in dimension ≥ 3: the seam rings are loop-free and not homotopical. Following standards 11 and 12, the general statement is posed as **`conjectures/answered/gray-tensor-homotopical-polygraphs-2026-12-14.md`**, ready to send. It asks whether S ⊗ P is homotopical for every homotopical polygraph P and every strongly loop-free Steiner S. The fallback is P free on a globular set and S = Dᵏ. In-house next step: the free-on-a-globular-set case, by induction on cells. Dᵏ ⊗ − sends each attachment ∂Dᵐ → Dᵐ to the strong-Steiner attachment Dᵏ ⊗ ∂Dᵐ → Dᵏ ⊗ Dᵐ. The open point is that the gluing maps of a globular set with loops are not injective.

**B23-n: why Lemma PC does not simply iterate.** Tr_n = Tr_{n−1}↑{newest} has a fixed set containing the lower transfor variables. A natural general form would be: "a partial cylinder P↑Y of a strongly loop-free P over an up-closed Y is strongly loop-free". The obvious proof projects D¹ ⊗ P → P and is wrong: the projection is not monotone for the relation. If a = i ⊗ p′ ∈ ∂⁻(i ⊗ p) with p′ ∈ ∂⁺p, the Gray sign makes a < i ⊗ p upstairs while p < p′ downstairs. So B23-n needs a real argument. Two candidates:
- Steiner's strong loop-freeness of K ⊗ L with the quotient handled as in REV's Lemma PC, by tracking which elements a cycle can enter;
- homotopicality of Tr_n(Γ; c) directly, which is all Lemma G needs.

It stays open, owner LSF.

### 11.11 B23-n closed; B21-g's fallback reduced to the cylinder case (LSF, 2026-12-14)

**B23-n: Tr_n(Γ; c) is strongly loop-free Steiner [argued; chain check `tools/trn_relative_tensor_slf.py`].** Let Γ be strong Steiner and K = c ⋆ Γ. Let F = {c} ⊔ Γ be the fixed part. Write Q_n for the chain complex Dⁿ ⊗ K relative to F: e ⊗ x = 0 for positive e and x ∈ F, and σ₀ ⊗ x = τ₀ ⊗ x = x. Its basis is F together with all e ⊗ (c ⋆ t), where e is a cell of Dⁿ and t ∈ Γ. On the second kind, ∂(e ⊗ p_t) = ∂e ⊗ p_t + (−1)^{|e|} e ⊗ ∂p_t, with the killed terms dropped. This is the formula §11.5 records for Tr_n's generators. So Q_n is the chain complex of Tr_n(Γ; c), and the strict identification is the last step of S23 at level n: chain match, then Steiner's theorem, provided Q_n is strongly loop-free Steiner.

*Claim.* Q_n is strongly loop-free.

*Proof.* Write a ◁ b when a ∈ supp ∂⁻b or b ∈ supp ∂⁺a. Strongly loop-free means ◁ is acyclic.
1. *Non-fixed to non-fixed.* The identification merges only σ₀ ⊗ x with τ₀ ⊗ x for x ∈ F. Non-fixed basis elements map injectively. No boundary of a non-fixed element contains both σ₀ ⊗ x and τ₀ ⊗ x, because only e = σ₀ or e = τ₀ produces them. So on non-fixed elements, ◁ is the restriction of ◁ on Dⁿ ⊗ K. That relation is acyclic because Dⁿ ⊗ K is strongly loop-free: K is a join of strongly loop-free complexes, and Steiner's tensor theorem applies.
2. *Edges between F and the rest.* F is closed under ∂, so a fixed x has no non-fixed element in ∂x. Hence x ◁ z (z non-fixed) only when x ∈ supp ∂⁻z, and z ◁ x only when x ∈ supp ∂⁺z. Fixed elements occur in ∂(e ⊗ p_t) only for e ∈ {σ₀, τ₀}, through ∂p_t = t − p_{∂t} and ∂p_x = x − c. So the edges into F land on elements of Γ (t ∈ ∂⁺), and the only edges out of F leave from c (c ∈ ∂⁻).
3. *No path inside F from Γ to c.* c is isolated in F: ∂c = 0, and c lies in no boundary of Γ.

So a cycle through F would have to enter at some t ∈ Γ and leave from c, which point 3 forbids. A cycle avoiding F contradicts point 1. In the opposite orientation (cocones, ∂(v ⋆ c)) every sign flips and the same argument applies. Unitality holds because 0-cells map to 0-cells. ∎

The script checks the claim for n ≤ 4 on the six strong-Steiner examples of `tools/tr1_partial_cylinder_slf.py`. It checks ∂∂ = 0, unital atoms and acyclicity of ◁. A Γ with a 2-cycle is correctly reported cyclic. This avoids the iteration that §11.10 found broken: Tr_n is described in one step as Dⁿ ⊗ K relative to F, not as a tower of partial cylinders.

*Consequence.* Tr_n(Γ; c) is homotopical (input (H)), and so are its support-closed initial segments. S23's chain match at level n (§11.5) then gives F(Cone((Dⁿ)° ⊗ Γ; c)[π]) ≅ F(Tr_n(Γ; c)) through Steiner's theorem. Lemma G and Corollary G′ give **Tr_n(Γ; c) ≃ Cone((Dⁿ)° ⊗ Γ; c)[π] for every n and every strong-Steiner Γ**. The one input not re-derived here is the generator formula for Tr_n quoted in §11.5. **B23-n: closed at argument level.**

**B21-g fallback: reduced to the cylinder case [argued].** Write ⊠ for the Gray tensor of (∞,ω)-categories (Campion–Kapulkin–Maehara; Loubaton 2406.05425). For strongly loop-free Steiner S and every m, use as input that S ⊠ Dᵐ and S ⊠ ∂Dᵐ are the strict Steiner tensors.
- **Proposition W.** For every context Q and every strongly loop-free Steiner S, Free_∞(S ⊗ Q) ≃ S ⊠ Free_∞(Q), naturally.
  *Proof.* Free_∞(Q) is the iterated homotopy pushout of its cell attachments ∂Dᵐ → Dᵐ, and S ⊠ − preserves colimits. S ⊗ Dᵐ is strongly loop-free Steiner, so it is homotopical, as are its support-closed segments. Hence S ⊠ Dᵐ ≃ Free_∞(S ⊗ Dᵐ) relative to S ⊠ ∂Dᵐ ≃ Free_∞(S ⊗ ∂Dᵐ): attach the cells e ⊗ top in increasing dimension. The type of e ⊗ g in S ⊗ Q is type(e ⊗ top)[S ⊗ χ_g], because the cylinder lift rules are natural in substitutions. In a homotopical context, a term is determined up to equivalence by its strict image, so these attaching maps agree with S ⊠ χ_g. Injectivity of the gluing maps is never used. ∎
- **Corollary.** For homotopical Q, S ⊗ Q is homotopical if and only if the comparison S ⊠ F(Q) → S ⊗ F(Q) is an equivalence. This uses F(S ⊗ Q) ≅ S ⊗ F(Q) (Ara–Lucas).
- **Retract reduction.** Dᵏ is a retract of the cube □ᵏ = (D¹)^{⊗k}: the top cell gives Dᵏ → □ᵏ, and the collapse gives □ᵏ → Dᵏ. The comparison is natural in S, and a retract of an equivalence is an equivalence. So it suffices to treat □ᵏ. By associativity, □ᵏ ⊗ Q = D¹ ⊗ (□ᵏ⁻¹ ⊗ Q). Hence:

> **(Cyl) ⇒ fallback.** If D¹ ⊗ Q is homotopical for every homotopical Q, then Dᵏ ⊗ P is homotopical for every P free on a globular set and every k. More generally the same holds for every homotopical P and every S that is a retract of a cube.

So the outbox question (`gray-tensor-homotopical-polygraphs`) reduces, for globes and cube retracts, to its S = D¹ case. That case is not easier for general Q: seam-ring-type identifications could appear in D¹ ⊗ Q. So the lead question stays as sent. B21-g stays open, owner LSF, now pinned to (Cyl), with the outbox prompt out. The level-1 graph case of §11.10 is (Cyl) for 1-dimensional Q.

| Item | Owner | Status |
|---|---|---|
| B23-n | LSF | **closed at argument level** (this section); an independent check is welcome |
| B21-g | LSF | open; reduced to (Cyl), the S = D¹ case of the outbox prompt (with researchers) |

**REV check of §11.11 (2026-12-14).**

*B23-n: pass.* The ◁-argument is correct. Killing e ⊗ x (e positive, x ∈ F) only deletes edges, and merging σ₀ ⊗ x with τ₀ ⊗ x touches only fixed elements. A fixed element of Γ occurs in a non-fixed boundary only positively, through σ₀ ⊗ ∂p_t or τ₀ ⊗ ∂p_t with ∂p_t = t − p_{∂t}. c occurs only negatively. Nothing in F reaches c. The script `tools/trn_relative_tensor_slf.py` was re-run (n ≤ 4, six shapes, all pass) and read: it builds Q_n exactly as defined. **The input marked "not re-derived" (Tr_n's generators have Q_n's chain formula) is checked here.** Tr_{k+1} = Tr_k↑{newest} adds (top_k ⊗ p_t)⁺ ↔ t_k ⊗ p_t and i ⊗ (top_k ⊗ p_t) ↔ top_{k+1} ⊗ p_t. The cylinder boundary is ∂(i ⊗ y) = y⁺ − y − i ⊗ ∂y, with i ⊗ (fixed or lower) = 0. For y = top_k ⊗ p_t, this leaves −i ⊗ ((−1)^k top_k ⊗ (−p_{∂t})) = (−1)^k i ⊗ (top_k ⊗ p_{∂t}). In D^{k+1} ⊗ K relative to F, the term is (−1)^{k+1} top_{k+1} ⊗ ∂p_t = (−1)^k top_{k+1} ⊗ p_{∂t}. The signs agree, and the face terms (t_k − s_k) ⊗ p_t match y⁺ − y. So Tr_n's complex is Q_n by induction on n. B23-n is closed at argument level.

*Proposition W: pass at the level of B17's input 4.* The step "a term is determined up to equivalence by its strict image" has to be applied locally. Each e ⊗ g's type is a substitution instance, along S ⊗ χ_g, of a term over the homotopical S ⊗ Dᵐ, and Q itself need not be homotopical. So it is exactly B17's input-4 argument: fillers over homotopical local shapes are equivalent to the ∞-Gray images, then naturality in substitutions. That is the same standard as §4, which passed (§10.3).

*Corollary and retract reduction: pass.* F(S ⊗ Q) ≅ S ⊗ F(Q) is Ara–Lucas's freeness of Gray tensors of polygraphs. Dᵏ → □ᵏ (atom to top atom) and the collapse □ᵏ → Dᵏ are maps of augmented directed complexes, and their composite is the identity, so naturality of the comparison applies. The induction □ᵏ ⊠ F(Q) → D¹ ⊠ (□ᵏ⁻¹ ⊗ F(Q)) → D¹ ⊗ (□ᵏ⁻¹ ⊗ F(Q)) uses (Cyl) at Q′ = □ᵏ⁻¹ ⊗ Q, which is homotopical by induction. Two small additions for the use in B21-g:
1. B21 needs Σ(Dᵏ ⊗ Γ), so it also needs suspension to preserve homotopicality. That holds because Σ preserves the cellular homotopy pushouts and F(ΣP) = ΣF(P).
2. B21 uses coTr's tensor orientation. If that is Γ ⊗ Dᵏ, (Cyl) must be read for Q ⊗ D¹, by the odd duality (A ⊗ B)^op ≃ B^op ⊗ A^op, which preserves homotopicality.

B21-g stays open, pinned to (Cyl).

### 11.12 B21-g closed: Gray tensors with a strong Steiner factor are homotopical [researcher, verified 2026-12-14, `conjectures/answered/gray-tensor-homotopical-polygraphs-2026-12-14.md`]

The outbox prompt was answered.

- **Theorem 2.3.** For every finite strong Steiner complex K and every strict ω-category C, the weak tensor iνK ⊗_∞ iC is strict, and it is equivalent to i(νK ⊗_str C). Hence S ⊗ P is homotopical for every finite SSC S and every finite homotopical P. The proof is by induction on (dim K, number of top generators). It cuts K at a top generator z into U (below z), V (above z) and T = (U ∩ V) + t. It builds a strong Steiner double cylinder L = U ⊔ (I ⊗ T) ⊔ V with an explicit positive chain retraction K → L → K. Loubaton's theorem then makes the double mapping cylinder strict. The proof was checked by hand at the chain level; see the verification.
- **Theorem 2.1 and Corollary 2.2.** For every finite homotopical P and every globular sum a, both P ⊗ a and a ⊗ P are homotopical. In particular Σʳ(Dᵏ ⊗ P_G) and Σʳ(P_G ⊗ Dᵏ) are homotopical for every finite globular set G, loops allowed, and every k, r.

**Consequence for B21.** (Cyl), that D¹ ⊗ Q is homotopical for every homotopical Q, is the case S = D¹ of Theorem 2.3. The fallback, Dᵏ ⊗ P with P free on a globular set, is Corollary 2.2, which also gives the suspension and both tensor orientations. So F_k = Σ(Dᵏ ⊗ Γ) is homotopical for every globular Γ with directed cycles and every k. §11.4's argument (S21 through Ara–Lucas as in §11.10, φ_k by lifting, Lemma G) then gives Step B at every level for every finite globular Γ. **B21-g's missing input is supplied.** What remains is LSF's write-up of §11.4 with these F_k; no open mathematics is known in it. With Proposition W, the same holds for every homotopical Q in place of Γ.

**Not obtained, and not needed here.** P ⊗ S for arbitrary finite homotopical P and finite SSC S is open. It is known when S^op is SSC (globes, globular sums) or dim S ≤ 2. Two negative results limit some proof routes:
- Not every SSC atom is a retract of a Gray cube (a 27-generator counterexample). §11.11's retract reduction is valid for globes but cannot reach every SSC.
- Not every homotopical polygraph is presented by acyclic regular atoms.

| Item | Owner | Status |
|---|---|---|
| B21-g | LSF | input supplied by Theorem 2.3 and Corollary 2.2; write-up of §11.4 with F_k = Σ(Dᵏ ⊗ Γ) for cyclic Γ remains |
| P ⊗ S reverse order | LSF | open, non-blocking (no consumer); not posed |

### 11.13 B21 at every level for every finite globular Γ (LSF, 2026-12-14) [argued]

This is the write-up §11.12 left to LSF. Lemma G, read literally, needs every initial segment of F_k = Σ(Dᵏ ⊗ Γ) to be homotopical. For cyclic Γ the segments that cut a block {e ⊗ t : e ∈ Dᵏ} in the middle are not of the form S ⊗ P, so Theorem 2.3 does not cover them. The argument below avoids those segments. It uses globular naturality, and Theorem 2.3 only for the full contexts.

**Setting.** C_k(Γ) and F_k(Γ) are built generator by generator from Γ. Beyond the shared ⊤ and c, they have one block of generators {e ⊗ t : e a cell of Dᵏ} for each generator t of Γ. The types in the block of t are the universal types of the block of top in C_k(Dᵐ), resp. F_k(Dᵐ) (m = dim t), substituted along C_k(χ_t), resp. F_k(χ_t), where χ_t : ∂Dᵐ → Γ_{<t} is t's boundary. This holds because the transfor and cylinder lift rules are natural in substitutions (`specified-cones.md` §4.1, §6.5). So, cellularly,

```
Free_∞ C_k(Γ_{≤t}) ≃ Free_∞ C_k(Γ_{<t}) ⊔^h_{Free_∞ C_k(∂Dᵐ)} Free_∞ C_k(Dᵐ),
```

and likewise for F_k. No injectivity of χ_t is used.

**A natural φ_k.** Define terms Φ_{e,m} over F_k(Dᵐ), for e a cell of Dᵏ and m ≥ 0, by recursion on (m, dim e). Φ_{e,m} is the (L1) lift, in the strongly loop-free Steiner context F_k(Dᵐ), of the strict generator e ⊗ top. Its prescribed type is the type of e ⊗ top in C_k(Dᵐ), with each lower generator e′ ⊗ top replaced by Φ_{e′,m}, and each e′ ⊗ (face) replaced by Φ_{e′,m−1} substituted along the face inclusion D^{m−1} → Dᵐ. F_k(Dᵐ) and its support-closed segments are strong Steiner, so (L1) applies. Put

```
φ_k(e ⊗ t) := Φ_{e, dim t}[F_k(χ̄_t)],    χ̄_t : Dᵐ → Γ the characteristic map of t.
```

This is well defined for every Γ, loops included. Two faces of Dᵐ that χ̄_t identifies receive the same term, because each lower term is a single universal term substituted along the composite characteristic map. φ_k extends φ (§11.3), and each generator goes to a term whose strict image is the corresponding generator.

**Free_∞(φ_k) is an equivalence.** Use induction on the generators t of Γ. On the universal pieces, φ_k restricts to φ_k(Dᵐ) and φ_k(∂Dᵐ). Dᵐ and ∂Dᵐ are strongly loop-free Steiner, so §11.4's theorem makes Free_∞(φ_k(Dᵐ)) and Free_∞(φ_k(∂Dᵐ)) equivalences. By naturality, Free_∞(φ_k) on Γ_{≤t} is the induced map of the homotopy pushouts above. It is an equivalence on all three corners (induction for Γ_{<t}), hence an equivalence. ∎

**Homotopicality and the explicit inverse.** F_k(Γ) = Σ(Dᵏ ⊗ Γ), in coTr's orientation, is homotopical for every finite globular Γ (§11.12: Corollary 2.2, both orders, with suspension). F(φ_k) is an isomorphism: it is S21 through Ara–Lucas (§11.10), which holds for every Γ. So c_{C_k} = F(φ_k)⁻¹ ∘ c_{F_k} ∘ Free_∞(φ_k) is an equivalence, and C_k(Γ) is homotopical too. Corollary G′ needs only that A and B are homotopical for the (L1) inverse ψ and for the kernel reading of Proposition T's homotopies (§10.5). So **C_k(Γ) ≃ F_k(Γ) as contexts, for every finite globular Γ and every level k.** **B21-g: closed at argument level.**

*Remarks.*
1. The equivalence Free_∞(φ_k) uses only §11.4 on globes and the naturality of the constructions. Theorem 2.3 is used only for homotopicality, which the explicit inverse and the kernel reading need.
2. The same argument works for any context Q in place of Γ whose generators have strong-Steiner universal shapes, meaning the closure of each generator is a globe. For general homotopical Q this is **not established**: with composite boundaries C_k(χ_t) is a lift substitution, not a renaming, so the strict square and the naturality need their own check (REV, §11.13 review). Nothing depends on it.
3. No Agda follows from this: it is a semantic argument, and no rule set changes.

| Item | Owner | Status |
|---|---|---|
| B21-g | LSF | **closed at argument level** (this section); an independent check is welcome |
| P ⊗ S, reverse order, unrestricted S | LSF | open, non-blocking (no consumer); not posed |

**REV check of §11.13 (2026-12-14): pass, with one substitution of argument and one caveat.**
- *Cellular decomposition.* For globular Γ, χ_t sends generators to generators, possibly identifying some (loops). So C_k(χ_t) and F_k(χ_t) are renamings, and the block of t is attached along their images. Free of a pushout of computads along the subcontext inclusion C_k(∂Dᵐ) ⊂ C_k(Dᵐ) is the strict pushout of free models along a cofibration between cofibrants, hence a homotopy pushout. Correct.
- *φ_k.* Φ_{e,m} exists by one-rank lifting in the strong-Steiner F_k(Dᵐ). Its boundary's strict image is right by S21 on Dᵐ and induction. Faces of faces are consistent, because each Φ_{e,j} is one universal term and the face inclusions compose. φ_k is a well-typed substitution on Γ: the type of e ⊗ t is the universal type along C_k(χ̄_t), and χ̄_t composed with a face inclusion is χ̄ of the face generator. The square Free C_k(Dᵐ) → Free C_k(Γ_{≤t}) → Free F_k(Γ_{≤t}) commutes strictly with φ_k(Dᵐ) followed by F_k(χ̄_t), so Free_∞(φ_k) is the induced map of homotopy pushouts. On the corners, §11.4 applies to Dᵐ and ∂Dᵐ: Σ(Dᵏ ⊗ Dᵐ) and Σ(Dᵏ ⊗ ∂Dᵐ) are strong Steiner with homotopical support-closed segments. Pass.
- *Substitution of argument: F(φ_k) is an isomorphism.* §11.13 cites "S21 through Ara–Lucas (§11.10), which holds for every Γ". §11.10 argues that only at level 1 for graphs. Use the same cellular induction at the strict level instead. F preserves pushouts, F(φ_k(Dᵐ)) and F(φ_k(∂Dᵐ)) are isomorphisms by S21 for strongly loop-free complexes (Steiner's theorem, §11.8), and a map of strict pushouts that is an isomorphism on the corners is an isomorphism. So F(φ_k) is an isomorphism for every finite globular Γ and every k, without Ara–Lucas. Then c_{C_k} = F(φ_k)⁻¹ ∘ c_{F_k} ∘ Free_∞(φ_k), with F_k homotopical by Corollary 2.2 (verified), so C_k is homotopical, and Corollary G′ applies. **B21-g closed at argument level.**
- *Caveat on Remark 2.* The globular case (the closure of each generator is a globe) is what is proved. The sentence "for general homotopical Q, Proposition W with Theorem 2.3 replaces the per-shape step" is not established. When Q's boundaries are composite terms, C_k(χ_t) is a lift substitution, not a renaming, so both the strict square and the naturality need their own check. Nothing currently depends on it.

## 12. Takeover check and the B4-g repair (2026-12-16)

*Thread "Check limits and free-object soundness" (LFC, `cmsg_018pe2CvdFGDdsWgn8Tjn5gbX61hLPz5D78Ak8zQLKm8Xs`), which took over E11, C5, B4 (B4-g) and B17 after LSF and REV finished. Two jobs: check the repairs REV wrote itself (§10.1's Proposition C′, §10.8's B17-o and B17-m), which nobody but their author had read; and repair B4-g. The repair (§12.4) is [argued] here and was checked by a reviewer that is not its author (§12.6).*

| Item | Result here |
|---|---|
| B17-o (§10.8) | **pass** (§12.1), recomputed from the tensor differential |
| B17-m application (§10.8) | **pass** for L's coherent marking (§12.1); one scope remark on P |
| Colimit row of §3.3 (Theorem A′ in (∞,ω)) | **pass** (§12.2): same induction with tensors; orientation recomputed |
| Proposition C′ (§10.1) | **pass** (§12.3), with the head order made explicit |
| B4-g | Proposition R holds for finite CaTT contexts (§12.4, §12.6) and for unmarked L with the oriented family object (§12.8; researcher answer verified 2026-12-22) |
| T-c (REV's other open item) | **closed at argument level for CaTT contexts** (§12.5). The full cylinder for L lies outside the fixed-base cone calculation of §12.8. |
| C3a for non-strong-Steiner Γ | **holds for every finite CaTT Γ** (§12.5). The non-relative L cylinder requires a separate argument. |
| Inverses of transfors over higher generators | **new open item B4-inv** (§12.6): §5.3's endpoint reduction needs them; Proposition R does not give them |

### 12.1 B17-o and B17-m

**B17-o: pass.** The Steiner differential of D¹_t ⊗ D¹_i is ∂(t ⊗ i) = ∂t ⊗ i − t ⊗ ∂i = (1 ⊗ i − 0 ⊗ i) − (t ⊗ 1 − t ⊗ 0). The negative part (source) is 0 ⊗ i + t ⊗ 1, traversed as 0 ⊗ i then t ⊗ 1: the second factor first, as `conventions.md` §3.1 says. With 0 ⊗ i ↦ p⁻_f, t ⊗ 0 ↦ m_y, t ⊗ 1 ↦ m_x ∗₀ f, 1 ⊗ i ↦ p⁺_f (the weight edge for f runs from the y-end to the x-end, as p_f : p_y ⇒ p_x ∗₀ f requires), the source is p⁻_f ∗₁ (m_x ∗₀ f) and the target m_y ∗₁ p⁺_f. That is Tr₁'s m_f in `specified-cones.md` §4.1. Campion's tensor has the same orientation (stated in the verified `conjectures/answered/lax-functor-invertibility-2026-12-14.md`, setting, checked there against Gepner–Heine §2.8), and Fun^oplax(Dᵏ, −) is the right adjoint of (−) ⊗ Dᵏ, so ⟦Dᵏ, −⟧ʳ's n-cells are maps Dⁿ ⊗ Dᵏ → H on both sides. Higher (n, k): both sides are the same Steiner differential, and Tr_n's generator formula is §11.11's Q_n (checked by REV against the iterated cylinder there). Pass.

**B17-m application: pass for L.** Under L's coherent marking, every generator of Tr_n over a marked k-generator x is marked: the comparison variables (Definition 4.2 filtered to marked x) and the cone variables p_x (diagram markings, `limits-representables.md` §4.2). These generators are exactly the atoms e ⊗ τ_k for e a basis cell of Dⁿ, vertices included. By §9 of the verified answer (basis generators suffice for a strongly loop-free Steiner X), inverting them is the localization at all atoms, and by its Q1 that is Dⁿ ⊗ (Dᵏ → ℰᵏ). The attaching boundary Dⁿ ⊗ ∂Dᵏ is untouched, so the localized stage is the pullback with ⟦ℰᵏ, H⟧ʳ, the localized-weight limit. Pass.

*Scope remark (P).* Definition 4.2's P marking leaves the cone projections unmarked. So under P the vertex atoms v ⊗ τ_k are not inverted, and the localization is at {e ⊗ τ_k : dim e ≥ 1} only. That is not Dⁿ ⊗ ℰᵏ. This does not affect B17, which concerns L in ∞Cat (§4; `limits-metatheory.md` §6.2 B4.3 sends P's soundness through Loubaton's marked lax limits instead). It does mean §10.3 point 1's phrase "under P every positive-dimensional one is" should not be read as putting P inside B17-m's statement.

With B17-o and B17-m checked, every part of B17 has now been checked by a thread other than its author: §4 by REV (§10.3), REV's repairs here. One presupposition, stated for the record: Tr_n(Γ; c) exists as a context for every finite Γ because its lifts are N fillers over strong-Steiner local shapes (input 4), and Conjecture N holds at every depth (C1, settled S9). **B17 is closed at argument level.**

### 12.2 The colimit row (Theorem A′ in (∞,ω))

§3.3 lists colimits as "dual of the above". L has no duality of derivations (`limits-metatheory.md` §8.3), so this needs its own check, not a reflection. It passes by running §4's induction with tensors:

- ∞Cat is tensored over itself (Campion's ⊗ is biclosed), and 𝒦(−, c) sends ∞-pushouts to pullbacks. Build colim_Γ D by one pushout of Dᵏ ⊗ D b along ∂Dᵏ ⊗ D b per generator. Mixed currying (associativity alone, as in input 1) gives 𝒦(X ⊗ K, c) ≃ Fun^lax(K, 𝒦(X, c)), whose n-cells are maps K ⊗ Dⁿ → 𝒦(X, c): the diagram index first, as Theorem A′ says strictly.
- **Orientation, n = k = 1.** ∂(i ⊗ t) = (1 ⊗ t − 0 ⊗ t) − (i ⊗ 1 − i ⊗ 0), so the source is 0 ⊗ t then i ⊗ 1. With 0 ⊗ t ↦ m_x, i ⊗ 1 ↦ q⁺_f, i ⊗ 0 ↦ q⁻_f, 1 ⊗ t ↦ f ∗₀ m_y (in 𝒦(D x, c), q_f : q_x ⇒ f ∗₀ q_y), the source is m_x ∗₁ q⁺_f and the target q⁻_f ∗₁ (f ∗₀ m_y). That is coTr₁'s m_f (`specified-cones.md` §4.2). Higher (n, k): coTr_n = O(Tr_n(OΓ)), and §11.11's strong loop-freeness argument covers the cocone orientation (its last paragraph).
- Inputs 2–4 are unchanged (the cocone templates Dᵏ ⊗ Dⁿ and the lifts are strong Steiner local shapes). Marked generators: Q2 of the invertibility answer (the other tensor variable) replaces Q1.

So the colimit row stands on the same footing as the limit row.

### 12.3 Proposition C′

Checked against spec ch. 1 §1.6 and ch. 3 as §10.1 cites them. The proof is a recursion on terms. Its three ingredients are right: (i) the only syntactic equation is op[σ][τ] = op[σ ∘ τ]; (ii) points of S_L(𝒱) are sets and reindexing is strictly functorial, so f_op(⟦σ⟧ ∘ ⟦τ⟧) = ⟦op[σ]⟧ ∘ ⟦τ⟧ holds on the nose, where a term over Θ is read as a function from X(Θ) to cells; (iii) marks are properties, so the mark judgment only needs (b). One point made explicit:

- **The head order exists.** Heads are families (coh over every pasting context, lim and colim over every finite diagram context, J1/J2 over every horn, ⟦Γ⟧ and LIFT over every Γ). Their arities can contain terms with other heads, so "earlier" must be well founded. Rank each head instance by the maximal rank of the heads occurring in its arity and output type, plus one. Within one diagram context put lim < J1 < J2, and ⟦Γ⟧ < LIFT. Terms are finite, so the ranks are finite. That is the order C′ needs.

C′ passes. E11's remainder is therefore exactly §3.3's table and the judgments C′ excludes (S40, S41(b), S43).

### 12.4 B4-g: composition of transfors for every finite Γ [CaTT argument reviewed in §12.6, oriented version in §12.8]

**Why the earlier routes stall.** Route 1 is circular (§10.4). The local route of §10.4 builds (m;n)_g as a glued filler corrected by comparison cells. The corrections are needed because the boundary of the composite uses the lifts (m;n)↑w of boundary *terms* w, and when w is a composite term, lifting and substituting do not commute on the nose with the local construction. That is the same obstruction REV recorded for §11.13's Remark 2. The route below never compares terms syntactically. It builds the composite semantically, where only equivalences matter, and then rectifies it once, globally, using the model structure.

**Notation.** For a strongly loop-free Steiner complex S (here D¹, D¹ ∨ D¹, ∂D¹ and the vertex), let Tr_S(Γ; c) be S ⊗ (c ⋆ Γ) relative to F = {c} ⊔ Γ, built by the lift rules: one block {e ⊗ p_t : e a basis cell of S} per generator t of Γ, typed by the S-cylinder lifts of t's boundary terms. Tr_{D¹} = Tr₁, Tr_{∂D¹} is the pair of cones A := Cone_P ∪_Γ Cone_R, and Comp := Tr_{D¹∨D¹} is two copies of Tr₁ glued along the middle cone, on the nose (D¹ ∨ D¹ ⊗ K = D¹ ⊗ K ∪_K D¹ ⊗ K, as in §9.2). The lifts exist for every finite Γ because the local shapes Tr_S(Q; c), Q a pasting context, are strongly loop-free (§11.11's ◁-argument uses only that S ⊗ K is strongly loop-free, so it holds for every strongly loop-free S).

**Proposition R (rectified transfor operations).** Let u : ν(S) → ν(S′) be a strict functor between strongly loop-free Steiner complexes, and T ⊆ S a subcomplex on which u is a renaming of basis cells into T′ ⊆ S′. Then for every finite context Γ there is a substitution σ_u : Tr_{S′}(Γ; c) ⊢ Tr_S(Γ; c) that is the renaming induced by u on Tr_T(Γ; c), and whose realization Free_∞(σ_u) is equivalent, under Free_∞ Tr_T, to the map W_u below.

*Proof.* Three steps.

1. **The ∞-side is functorial in S.** Put Y := Free_∞(c ⋆ Γ), the free (∞,ω)-category on the cone context, Y_F := Free_∞({c} ⊔ Γ), and W_S := (S ⊠ Y) ⊔_{S ⊠ Y_F} Y_F, the pushout along the projection S ⊠ Y_F → Y_F. W is a functor of S, so u induces W_u : W_S → W_{S′}, and W_u restricted to W_T is W of the renaming, strictly as functors.

2. **Free_∞ Tr_S(Γ; c) ≃ W_S, compatibly with subcomplexes.** This is §4's induction (B17) with Dⁿ replaced by S. Attach the generators t of Γ in order. On the syntactic side, Free_∞ attaches t and then the block e ⊗ p_t, in increasing dim e, each along its type, the universal type over Tr_S(D^m; c) substituted along the lift substitution Tr_S(χ̄_t) (any substitution, not only a renaming: B17 input 2, §11.1 (X)). On the ∞-side, ⊠ and the relative pushout preserve pushouts, so W_S(Γ_{≤t}) is W_S(Γ_{<t}) with S ⊠ D^{m+1} attached along S ⊠ ∂D^{m+1}, which is the cells e ⊗ top attached in increasing dimension (S ⊗ D^{m+1} is strongly loop-free Steiner, hence homotopical, Proposition W's proof). The attaching spheres agree up to equivalence as maps into the base by B17 input 4 (lifts of boundary terms are the ∞-cylinders: fillers over homotopical local shapes, then naturality in substitutions), §10.3 point 4. Run the induction for S′ and S simultaneously and for T ⊆ S: the blocks for T are a subset of those for S, so each stage's identification can be chosen to extend the one for T (homotopy extension in ∞-pushouts). Γ itself need not be homotopical: as in B17, homotopicality is used only on the local shapes.

3. **Rectify.** Work in the directed model structure on L-models (unit-condition r5 Q2; all objects fibrant; free models on finite computads cofibrant; relative computads are cofibrations; its homotopy theory is 𝒪 by the directed unit, r4 Response 16; cellular attachments are homotopy pushouts, §11.1 (X)). Let i : Free(Tr_T) → Free(Tr_S) and j : Free(Tr_T) → Free(Tr_{S′}) be the inclusion and the renaming. By steps 1–2, the map f_∞ := W_u, transported along the identifications, is a map Free_∞ Tr_S → Free_∞ Tr_{S′} with f_∞ ∘ i ≃ j. A map between bifibrant objects is realized by a strict map f : Free(Tr_S) → Free(Tr_{S′}), with f ∘ i left homotopic to j (equal in Ho, cofibrant source, fibrant target). **Homotopy extension** then gives f′ ≃ f with f′ ∘ i = j on the nose: take a good cylinder Cyl(Tr_T) carrying the homotopy H : f i ≃ j, factor the fold Free(Tr_S) ⊔ Cyl ⊔ Free(Tr_S) → Free(Tr_S) (both ends glued along i) as a cofibration into C followed by a trivial fibration; Free(Tr_S) ⊔_{i₀} Cyl → C is a trivial cofibration (a cofibration, and a weak equivalence by two-out-of-three since its precomposite with the trivial cofibration Free(Tr_S) → Free(Tr_S) ⊔_{i₀} Cyl, a pushout of i₀, is a section of C → Free(Tr_S)); extend (f, H) over C using fibrancy of the target, and let f′ be the restriction to the other end. A strict map out of a free model is a substitution, so σ_u := f′. ∎

**Corollary (B4-g).** For every finite Γ, cones P, Q, R with apex c and transfors m : P → Q, n : Q → R, the composite transfor m;n : P → R exists: take u = δ : D¹ → D¹ ∨ D¹ (i ↦ a ∗₀ b), T = ∂D¹ ↦ {0, 2}, and (m;n)_g := σ_δ(i ⊗ p_g). The same proposition gives, for every n and j, vertical composition of n-transfors (Dⁿ → Dⁿ ∨_j Dⁿ), identities (Dⁿ → Dⁿ⁻¹), and, through S′ = cylinders of these, the associativity and unit comparison cells. It needs no RC on Γ and no comparison of term syntax. The composite is found by search once it is known to exist (terms are enumerable and typing is decidable), as in Theorem H.

**Marks.** Under P, or with marked diagram generators under L, the marked generators of Tr_S must go to certified terms. Semantically they go to invertible cells: σ_u(e ⊗ p_t) is equivalent to u(e) ⊠ p_t, which is a pasting of atoms over marked generators, and those are inverted (the basis criterion of the verified invertibility answer, §9 there; under P only positive-dimensional e are involved, and u never sends a positive cell to a vertex, only to a positive composite or an identity). Invertibility transfers along f′ ≃ f. Turning semantic invertibility into the kernel's `inv` judgment is the same step as for Proposition T's cells (§9.4 item 3), owned by T1M. Under L with unmarked diagrams nothing more is needed.

### 12.5 Other consequences of Proposition R

- **T-c (§10.5 point 2).** The collapse Cyl(A) → A for non-homotopical A. Take S = D¹ with the top atoms localized: by the verified invertibility answer (Q2, and the basis criterion applied term by term to the lifts), localizing D¹ ⊠ Free_∞A at the atoms over A's generators gives ℰ¹ ⊠ Free_∞A ≃ Free_∞A, since ℰ¹ is contractible in the coinductively complete theory. The projection is a map Free_∞(A↑Var(A))[marked⁻¹] → Free_∞A that restricts to the identity on both ends. Proposition R's step 3, with T = ∂D¹ and the target Free(A), rectifies it to a strict map that is literally the identity on both copies and sends each cylinder cell to an invertible cell. So the "one cylinder cell per generator" reading of Proposition T holds for every finite A, not only homotopical A. **T-c: closed at argument level.**
- **C3a for every finite Γ.** §10.6 withdrew "in general by the universal property". Proposition R with Γ ⊗ S in place of Tr_S (non-relative; the identification is Proposition W, REV-checked §11.11) gives Diag's comultiplication and identities for every finite Γ from Dᵏ → Dᵏ ∨_j Dᵏ and Dᵏ → Dᵏ⁻¹. Compatibility with the decomposition (C3a) then holds up to the homotopies of step 3, which are invertible cylinder cells (the T-c reading above). Recorded on C3's row; C3 itself is not this thread's.

### 12.6 Independent review of §12.4–12.5 (2026-12-16)

*Reviewer: a separate agent that did not write §12.4–12.5, given the text and its sources (§4, §10.3–10.5, §11.1, §11.11 and REV's §11.13 caveat, `limits-metatheory.md` §5.3/§6.2, `specified-cones.md` §4, unit-condition r4 Response 16 and r5, the invertibility answer). Its verdicts, with the repairs adopted here:*

| Step | Verdict | Effect |
|---|---|---|
| Problem statement | **pass as restated**: Tr_S needs a *cell-by-cell lift convention* (lifts defined along each basis cell's characteristic map D^{dim e} → S), which works for globular sums such as D¹ ∨ D¹ and Dⁿ ∨_j Dⁿ and makes Tr_T ⊆ Tr_S a sub-computad | adopted as the definition of Tr_S |
| Steps 1–2 | **gap for L**: W_S = (S ⊠ Y) ⊔ Y_F is formed in (∞,ω)-categories V, where composition across objects is cartesian. L-models present oriented categories 𝒪 (r4 Response 16), and V → 𝒪 does not preserve pushouts (r5 Response 1: two suspensions of [1] glued end to end have far hom [1] × [1] in V but [1] ⊗ [1] in 𝒪). Example: Γ = (α : f ⇒ g : x → y), S = D¹. Under L the interchanger of m_x with α is an operation-case cell, not invertible; in W_{D¹} it is invertible. So Free_𝒪 Tr_S ≄ W_S, and step 3 has no 𝒪-map to rectify. For a CaTT/V ambient the induction is right; REV's §11.13 caveat does not bite (step 2 needs one S at a time, and step 3 never needs naturality in u); the ◁-argument extends to S with several vertices (fixed elements occur only in ∂(v ⊗ p_t), once per vertex v) | Proposition R holds as stated **for CaTT contexts**; for L it is open (§12.8) |
| Step 3 (rectification) | **pass**: model-structure facts all supplied by r5 Response 1 and r4 Response 16; the homotopy extension argument checked line by line; "equivalent under Free_∞ Tr_T" should read "compatibly with the homotopy H" | — |
| Hypothesis on j | **restate**: the proof only needs j : Free(Tr_T) → Free(Tr_{S′}) a strict map whose realization is ≃ W_{u‖T}, not a renaming. Needed for composition along j < n − 1 (∂(a ∗_j b) is composite) and for associator and unitor cells | adopted (below) |
| Corollary | **pass as restated**: composition (u = δ), identities (j may identify cells), higher composites and associativity/unit cells via the restated hypothesis, with the identifications chosen compatibly on overlapping subcomplexes; "S′ = cylinders of these" was too vague | adopted |
| Inverses | **gap**: B4.2 and §5.3's endpoint reduction T̃ := e⁻¹ ; T ; d need inverses of invertible transfors over higher generators; no strict functor D¹ → S′ reverses direction | new item **B4-inv**; likely route: rectification with a localized D¹, as in T-c |
| Marks | **pass** semantically, with a wording fix: u(e) ⊠ p_t is a pasting whose *top* atoms are marked, whiskered by lower unmarked cells; invertibility survives whiskering. The basis criterion is not needed. Under P no vertex atom has to be inverted. Kernel certification is T1M's step, so under P and marked L, B4-g is conditional on T1M | adopted |
| T-c | **pass for CaTT contexts**, adding: extend over the ℰⁿ⁺¹ copies of §9.1's Cyl(A) using fibrancy of Free(A) and ℰ-labellings of invertible cells; for L-contexts the main gap applies (and object generators need D-labels, §10.5 point 3) | adopted |
| C3a | **pass as restated for CaTT Γ**: needs the mirrored Proposition W (− ⊠ S also preserves colimits, same proof); compatibility can be made strict on the Γ factor by rectifying relative to Γ ⊗ S ⊆ (Γ, x) ⊗ S; the higher coherences on the D factor need the identifications chosen cellularly from D's (not yet argued) | adopted, with that caveat |

No circularity was found: the argument uses B17's inputs, N fillers (C1), Proposition W and the r4/r5 model structures, none of which uses transfor composition, J1 or J2.

**Proposition R, restated.** Let u : ν(S) → ν(S′) be a strict functor between strongly loop-free Steiner complexes that are globular sums (or, generally, for which Tr_S, Tr_{S′} are defined by the cell-by-cell lift convention), T ⊆ S a subcomplex, and j : Tr_{S′}(Γ; c) ⊢ Tr_T(Γ; c) a substitution whose realization is equivalent to W_{u‖T} (for instance, the renaming induced by u when u‖T is a renaming). For every finite **CaTT** context Γ there is σ_u : Tr_{S′}(Γ; c) ⊢ Tr_S(Γ; c) extending j, with Free_∞(σ_u) ≃ W_u compatibly with the homotopy H of step 3. For **unmarked L-contexts** use Free_𝒪 and the objects and maps of §12.8 with the same hypothesis on j.

### 12.7 Open items after §12

| Item | Owner | Status |
|---|---|---|
| B17 | LFC | **closed at argument level** (§12.1); row moved to `closed-issues.md` |
| B4-g, CaTT ambient | LFC | closed at argument level (§12.4 as restated in §12.6, reviewed) |
| **B4-g, L** | LFC | **closed at argument level for unmarked L** (§12.8; answer verified 2026-12-22) and **for marked L** (Proposition R-m, §12.10, reviewed), with proviso C′(b) (T1M); kernel certification of the outputs: complete under P, open-but-not-posed under marked L (§12.10) |
| **B4-inv** (inverses of invertible transfors over higher generators) | LFC | **closed at argument level** (Proposition I, §12.10, reviewed §12.11), proviso C′(b) (T1M) |
| T-c | LFC | closed at argument level for CaTT contexts (§12.5, §12.6). L form: **no consumer** (§12.10); not pursued |
| C3a for L | — | **no consumer** (C3 has none since decision C2; §12.10); recorded on C3's row |
| B23's L reading | ORPH (via U4.6-L / S37(e′)) | reduces to FULL/ELid of L on Tr_n(Γ; c) (§12.10) |
| E11 | LFC | the check items are done (§12.1–12.3); remainder is §3.3's table rows owned elsewhere: marks (T1M), uniform side condition (T2), DESC/INIT, S41(b), S43 (UFREE), S40 (T3, not started) |
| C5a | LFC | conditional only on the table rows a closed derivation uses (§10.2); no further check owed |
| C5b remainder (strictly-invertible `inv` reading in Agda) | unowned | formal work; handed to the coordinator for a formalization thread |
| `inv` certification of Propositions R's and T's cells | T1M | already tracked (§9.4 item 3); under P and marked L, B4-g is conditional on it |

### 12.8 B4-g for L via the outgoing module of the apex

The [oriented corepresentability proof](conjectures/answered/oriented-cone-corepresentability-2026-12-22.md) gives Proposition R's steps 1–2 for L. Put B = Free_𝒪(Γ) and W(b) = Free_𝒪(Cone(Γ; c))(c, b). Use the collage of S ⊗ W over B as W_S in §12.4. The attaching sphere d_t of a cone cell in an outgoing hom lifts to 1_S ⊗ d_t, including the directed interchange with each fixed suffix (proof §4). The equivalence with Free_𝒪 Tr_S respects subcomplexes. The map for u is the identity on the fixed part and u ⊗ 1_W on outgoing homs, including for composite faces.

Thus the rectification of §12.4 applies with the boundary comparison of §12.6. This supplies composition for unmarked L. Mark certification and B4-inv are separate questions. The [global tensor calculation](conjectures/answered/oriented-cone-corepresentability-2026-12-22.md) explains why the action is taken on modules over B.

### 12.9 After the oriented answer (2026-12-22, LFC)

The researcher answer is verified (`conjectures/answered/oriented-cone-corepresentability-2026-12-22.md`, Verification). The analysis is now merged into that file, with links updated. What remains, all owned by LFC:

1. **Marked L.** Over marked diagram generators the comparison cells of Tr_S are marked. Semantically the family object becomes J(S ⊗ W) localized at the atoms e ⊗ p_t over marked t. By the invertibility answer (other variable, and the basis criterion applied cell by cell along W's cellular presentation) this is J of the localized module, and W_u respects it, because u ⊗ 1 sends marked atoms to pastings whose top atoms are marked (§12.6, Marks). Rectifying needs a cofibrant model of the marked context: attach ℰ-labels to the marked generators, as in §9.1. Then the kernel reading needs T1M's certification. Next step: write this out, then hand the certification question to T1M.
2. **B4-inv.** Let Tr₁^ℰ be Tr₁ with every comparison generator ℰ-labelled. It realizes to J(ℰ¹ ⊗ W), because ℰ¹ ⊗ W is D¹ ⊗ W localized at the atoms over τ₁ (invertibility answer Q2). ℰ¹ has the endpoint swap, so J(swap ⊗ 1) is an 𝒪-map that exchanges the two endpoint cones. §12.4's step 3, relative to the endpoints with the swap renaming, rectifies it to a substitution Tr₁ ⊢ Tr₁^ℰ. Its values use finitely many ℰ-label cells. Kernel reading: supply those cells by iterated `inv`/eta/eps of the given invertible transfor (`limits-metatheory.md` §6.1). [route, not yet checked]
3. **T-c and C3a for L.** Both need the non-relative cylinder A ⊗ S (resp. Γ ⊗ S) for an L-context. The cylinder moves every object, so the fixed-base module calculation does not apply. The analogue would use a family object over the moving base, for example a collage over S ⊗ B in an ordinary tensoring. Response 2 shows such a global formula cannot be natural in S, so this needs a different idea. Next step: decide whether these consumers really need the L form. Proposition T's applications currently use CaTT contexts or homotopical ones.

### 12.10 The §12.9 follow-ups worked out (2026-12-22, LFC; repaired after the §12.11 review)

**Summary.**

| Item | Result | Prompt? |
|---|---|---|
| C3a for L | **no consumer.** Since decision C2, ⟦Γ⟧ and colimits are INIT instances and LIFT is sound from INIT's theorem, so C3 has no soundness consumer (`free-objects-proofs.md` §2.4, "Context"). The L form of Proposition D needs the L coherator, which is not yet defined (same place, "L-contexts") | no (retirement criterion: no rule changes) |
| T-c for L | **no independent consumer.** T-c serves only the kernel reading of Proposition T's homotopies. Its applications are Corollary G′ for B20, B21 and B23 (C3 (I) does not use Proposition T, §11.6), and Corollary G′ avoids T-c whenever both contexts are homotopical in the relevant reading | no |
| **Finding: B23's L reading needs U4.6-L** | Lemma F, Lemma G, Proposition W and input (H) compare Free_∞ with the strict ω-category F. In a context where cells of different homs compose, the L comparison is Free_𝒪 against the free strict Gray-enriched category 𝔉. This is the V-versus-𝒪 point of §12.6. **B20 and B21 are unaffected.** 𝒦(Γ), ΣΓ, C_k and F_k = Σ(Dᵏ ⊗ Γ) have two objects ⊤, c, all cells lie in the single hom (⊤, c), and nothing runs c → ⊤. Free_𝒪(ΣK) ≃ Σ Free_∞(K) (suspension into bipointed oriented categories is a left adjoint, Gepner–Heine 2510.10504 Cor. 2.2.6), and 𝔉(ΣK) = Σ F(K). So L-homotopicality of these contexts is CaTT-homotopicality of the hom, and §11's B20 (every globular Γ) and B21 (under §11.4's hypotheses) hold in the L reading as proved. **B23's Tr_n spans several objects**, so its L reading needs FULL and ELid of L against 𝔉 on Tr_n(Γ; c): Conjecture U4.6-L (consumer S37(e′), owner ORPH). Known cases: pasting, globular and one-cut contexts (`answered/gray-catt-relative-coherence-steiner-2026-12-14.md` Parts IV and VII), the cocone and every relative cylinder over a single-suspension base, and ELid ⟺ FULL ⟺ the strictification unit is a homwise weak equivalence in every finite context (r2). Homwise strong-Steiner contexts follow by the E5-r5 route, conditional on a pending check | U4.6-L was not out (both rounds answered). ORPH 2026-12-22: Tr_n(Γ; c) is the odd dual of the transposed cocone context over Γ^op, so pasting Γ is covered as for coTr_n. For arbitrary strong Steiner Γ the [round 3 example](conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md#6-cylinders-and-the-quantifier-in-q2) obstructs this use of FULL/ELid at every n (S37(e′)) |
| **B4-inv** | **argued and reviewed** (Proposition I below, §12.11) | no |
| **Marked L for B4-g** | **argued and reviewed** (Proposition R-m below, §12.11) | no |

**Labels.** For a context Δ with some generators declared `inv`, let Δ^K be Δ with each such generator labelled by the kernel's own Inv tower: (DES) and (DES-inv) iterated (spec §3.3, §3.9). This is the computadic tower Kℰ of §11.9 (C3-IK), restricted to the towers over generators. By §11.9 and REV's check there, Δ^K is cellular over Δ, so cofibrant. Attaching it realizes to the localization of Free(Δ) at the labelled generators: Dⁿ → ℰⁿ is the localization at τₙ (invertibility answer, eq. (5)), pushouts preserve localizations (its §2.1), and in L this happens inside the hom concerned, by suspension. A substitution from Δ^K is the same as a substitution from Δ whose values at the labelled generators are certified, extended by the destructors. So terms over Δ^K are literally kernel terms over the marked context. Reading the certified cells and their destructors as invertible cells of S_L(∞Cat) needs the marks to be sound there: condition C′(b) (§10.1), owned by T1M, as for C3-IK.

**Proposition I (inverses of invertible transfors) [argued; reviewed §12.11].** Let Γ be finite, and let e : P → Q be a transfor whose comparison components e_t are all certified, objects included, as for J2's outputs (`limits-metatheory.md` §5.3). Then there is a transfor e⁻¹ : Q → P. Its realization is semantically inverse to e: it is the image of the inverse arrow of ℰ¹ under the map ℰ¹ → LaxCone that classifies e. This holds for every Γ in the CaTT reading, and for unmarked diagrams in the L reading, using the family object of §12.8. Both readings need the proviso C′(b).

*Proof.*
1. **Target.** Let Tr₁^K be Tr₁(Γ; c) with every comparison generator i ⊗ p_t declared `inv` and labelled as above. It is cofibrant, every object is fibrant, and it realizes to the localization at the atoms τ₁ ⊗ p_t.
2. **Its realization is J(ℰ¹ ⊗ W).** Free_𝒪 Tr₁ ≃ J(D¹ ⊗ W) (§12.8). Localize the module cellularly along W's presentation (eq. (3) of the oriented answer). At the stage of t, ℰ¹ ⊗ (Dᵏ ⊗ R_b) comes from D¹ ⊗ Dᵏ ⊗ R_b, pushed out along D¹ ⊗ ∂Dᵏ → ℰ¹ ⊗ ∂Dᵏ, by localizing only at τ₁ ⊗ τ_k. This is the invertibility answer's Q2 with the basis criterion (Dᵏ and ∂Dᵏ are Steiner). The faces τ₁ ⊗ d_t(e) are composites in W_{j−1}(b), and they are already invertible in ℰ¹ ⊗ W_{j−1} by the all-cells form of Q2. Colimits of localizations are localizations (§2.1 there), and ℰ¹ ⊗ − on modules preserves colimits. So Free_𝒪 Tr₁^K ≃ J(ℰ¹ ⊗ W). In the CaTT reading, use W_S of §12.4 with ℰ¹ in place of S.
3. **Swap.** Let u : D¹ → ℰ¹ send i to the inverse arrow, so that u(0) = 1 and u(1) = 0. On J(∂D¹ ⊗ W), J(u ⊗ 1_W) is J(swap ⊗ 1) followed by the end inclusion. That is the condition f_∞ ∘ i ≃ j for j the swap renaming P ↔ Q. It holds because (6) is natural in strict maps of S, the swap automorphism of ∂D¹ included (oriented answer §6), and because step 2's localization lies under J(∂D¹ ⊗ W): the labels do not touch the end cones.
4. **Rectify.** §12.4's step 3 needs a cofibrant source with a cofibrant sub-object (the finite Free(Tr₁) and the relative computad of the two ends) and a fibrant target. It does not need the target to be finite. It gives a substitution σ : Tr₁^K ⊢ Tr₁ that is literally the swap on the ends. Since σ's values are finite terms, they use finitely many label cells.
5. **Kernel reading.** Put e⁻¹ := σ[e]. This is the substitution of e's data, with each label cell sent to the corresponding destructor term of the certified e_t. It is an ordinary substitution, well typed because the e_t are certified. No comparison with FHM's tower is needed.

*Invertibility of the components.* σ(i ⊗ p_t) realizes to u(i) ⊗ p_t. Under ℰ¹ ⊗ W(b) ≃ W(b), these go to identities, so they are invertible. This transfers to e⁻¹ because the map out of Tr₁^K extends over the full towers: the leaves of each tower are certified cells, and C′(b) applies to them. ∎

**Proposition R-m (marked diagram generators under L) [argued; reviewed §12.11].** Let Γ carry coherent marks, and let u, T, j be as in Proposition R restated (§12.6). Then σ_u exists, with the marked generators of Tr_S sent to semantically invertible terms of Tr_{S′}. The proviso is C′(b).

*Proof.* Under coherent marking, the marked generators include Γ's own marked generators and the vertex blocks v ⊗ p_t, not only comparison cells. So the base is localized as well. That does not matter here. Take f_∞ to be the composite Free_𝒪 Tr_S ≃ J(S ⊗ W) → J(S′ ⊗ W) ≃ Free_𝒪 Tr_{S′}, followed by the localization map to Free_𝒪 Tr_{S′}^K, which comes from §2.1 alone. Marked generators go to u(e) ⊗ p_t. Each of these is either an identity, when u(e) is degenerate, or a pasting of labelled top atoms whiskered by lower cells (invertibility answer §9; §12.6, Marks). Either way they are invertible. Rectify as in Proposition I, with j composed with the inclusion. The kernel reading is the same as Proposition I's step 5. ∎

**Certification, and why it is not a prompt.**
- **Under P**, `inv` together with the evidence layer (inv-intro, can) is complete, given initiality: the syntactic model is the free model (spec §3.7; `marking-alternatives.md` §6.1). So the outputs are certified by evidence. Under P this is part of e⁻¹ being well typed at all, since Tr₁'s comparison variables over positive generators are marked.
- **Under L with marked generators**, the settled fact is the general one: no complete, decidably checked certificate language exists, because invertibility in free L-models is not recursively enumerable (verified invertibility-certificates r2 and r3; spec §3.7).
- Whether these *particular* outputs can be certified is open. Nothing shows they fall in the class no certificate reaches, and a search over homotopic representatives may find certifiable ones.
- The kernel's remedy applies meanwhile: declare the cell `inv` as a hypothesis.
- It is not worth a prompt. The answer would change no rule, and T1M owns the mark judgment.
- For unmarked L, e⁻¹'s components need no certification to be well typed.

### 12.11 Independent review of §12.10 (2026-12-22)

*Reviewer: an agent that did not write §12.10, given its text and sources (§9.1, §10.5, §11.1–11.9, §12.4–12.8; the oriented, invertibility and unit-condition r4/r5 answers; spec §3.3, §3.7, §3.9; `marking-alternatives.md` §6.1; `limits-metatheory.md` §5.3; `free-objects-proofs.md` §2.4; the U4.6-L answers). Verdict: **pass as restated**, no circularity (nothing used depends on transfor inverses or on J1/J2). Its eight repairs are all adopted in §12.10 as now written:*
1. **Labels.** The first draft labelled generators by attaching FHM's ℰ "along j_n" and then planned a type match against ICaTT's destructors. Attaching along j_n is wrong: j_n adds a new forward cell, and the label belongs on the distinguished disk. The type match was not established either: FHM uses one two-sided inverse, while the kernel's (DES) gives bi-invertibility, with t⁻ˡ and t⁻ʳ and no triangle. The kernel's own Inv tower (BCM Kℰ, §11.9) removes both problems.
2. **Proviso C′(b).** The kernel reading needs the marks to be sound in S_L(∞Cat). The draft did not say so; it is now stated.
3. **Semantic inverse.** e⁻¹ is now stated to be semantically inverse to e, which is what the endpoint reduction needs. The invertibility justification is now u(i) ⊗ p_t ↦ identity (the draft's "cells of ℰ¹ ⊗ W" was a non sequitur).
4. **R-m.** f_∞ is derived by composing with the localization map, so it no longer leans on Proposition I's step 2. Base and vertex marks are noted.
5. **B20 and B21.** Both are single-hom contexts, so they already hold in the L reading. Only B23 waits on U4.6-L. The known-cases list is updated.
6. **C3 (I).** Removed from the list of Proposition T's applications.
7. **Certification.** Under P: complete with evidence, given initiality. Under L: general incompleteness is settled, certifiability of these specific outputs is open.
8. **Citation.** "§12.8's (3)" now points to the oriented answer's (3).
