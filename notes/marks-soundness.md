# Soundness of the mark judgment in the weak model (C′(b); E11 marks row; S35)

> **This note is about an earlier kernel**, which had a judgment for marks. In the present kernel invertibility is data, given by cells of type t ≡ u (`spec/03-invertible-cells.md`). The results here are kept for the proofs that cite them.

*Thread "Settle the uniform-L mark judgment" (T1M), 2026-12-22. Ledger: S35 (which absorbs S21 and S39), E11's marks row, proviso C′(b) of `limits-free-soundness.md` §10.1 (used by C3-IK §11.9, B4-g/B4-inv §12.10, C5⁺ of spec §8.5).*

Proposition C′ (`limits-free-soundness.md` §10.1, checked §12.3) interprets the whole kernel in a strict-substitution model X by choosing fillers head by head. Its condition (b) asks that every clause of the mark judgment be sound in X. The intended X is S_L(𝒱) for the reference oriented category 𝒱 of (∞,ω)-categories. Until now the clause list was proved sound in the strict model, while the weak reading carried a **[conj, G1 check]** (`invertibility-markings.md` §2) and a list of per-former proofs scattered over several notes. This note fixes the model and the readings, closes the G1 conjecture from the verified lax-functor-invertibility answer, and goes through the kernel's clauses as they stand on 2026-12-22, one by one.

Markers: **[proved here]** argued in full in this note; **[cited, verified]** a verified researcher answer or checked literature; **[cited, sketch]** a sketch elsewhere in the notes, not upgraded here; **[relative to R]** sound once the former's interpretation R is supplied (R is the former's ledger row, e.g. S52 for BREP, or its row in the existence table of `limits-free-soundness.md` §3.3 where it has one).

## 0. Result

**Theorem M (soundness of the marks in S_L(𝒱)).** Let 𝒱 be an oriented category (Gepner–Heine) whose hom (∞,ω)-categories are coinductively complete, Y an algebraically fibrant presentation of 𝒱, and X = S_L(Y) the strict-substitution L-model of Theorem L (`models-comparison-extensions.md` B.3). Extend X to the whole kernel by Proposition C′, with fillers chosen as in its condition (a) and the formers interpreted as in the existence table. Read the marks as in §1. Then:
1. every clause of the cell mark judgment for L (§3) and for Inv's destructors is sound in X **[proved here]**, given Theorem L, with `grpd_k` read as membership in Cat_{k−1} (spec §3.3, Semantics); its agreement with S78's datum is §10.3 (in the reference model 𝒱 = ∞Cat^coind);
2. the evidence layer (inv-intro, `can`, (INV-clock), (S-sub)) is sound in X (§5): inv-intro and `can` **[proved here]**, (INV-clock) **[cited, verified]**;
3. the generic scheme rules are sound in X (§6), Inv-towers in X are exactly the invertible cells of 𝒱 (Lemma T) **[proved here]**, and user schemes are sound with their checked certificates (Theorem 9.5 of `mark-schemes.md`);
4. the former clauses (LAM-inv, FULL-mark and SUB's clauses with their term hooks, BREP's marks, chapter 8's A1, C1′, (a′) and gap marks, the object-term shortcuts, DESC's marked clause) are sound **relative to their formers' interpretations**, with the status per clause listed in §4. FULL's and SUB's own soundness propositions, proved for strict models, are proved in the reference model ∞Cat^coind in §10, with Lemma R item 1 proved for X in §10.5. Of the citation owed for (MIX-intro) and (GRPD-intro), completeness of the two Campion models, both halves are discharged in §2 (F1 and F1⁻).

Parts 1–3 are one simultaneous induction on derivations, together with Proposition C′'s interpretation of terms (§7): C′ needs the marks of substituted heads, and the mark clauses need interpreted terms. So **C′(b) holds at argument level** for the clause list of L, its destructors, the evidence layer and the schemes. The datum readings of `grpd_k` and `linv_p` agree with the cell readings by §10.3, in the reference model. For the former clauses it is reduced to the formers' own rows, which are not mark questions. Gap marks live in chapter 8's multimap judgment, which Proposition C′ does not yet cover (S40), so §4.6 is not part of C′(b). The model 𝒱 is the one the unit-condition r4 identification gives (Mod(𝕋_L)[W_L⁻¹] ≃ 𝒪, oriented categories enriched in coinductively complete higher categories). The reference instance is 𝒱 = ∞Cat^coind with Fun^lax homs (§1.1).

What stays open is in §8: the former rows (owned elsewhere), §10 for a general 𝒱, gap marks under C′ (waits on S40), the inductive half of (MIX-intro)'s citation, the two proposed gap-mark clauses (sound, §4.6; adoption is the groupoid-core thread's), and Agda work.

## 1. The model and the readings

### 1.1 The model

- **𝒱.** An oriented category in the sense of Gepner–Heine (arXiv 2510.10504): a category enriched in (∞,ω)-categories for Campion's Gray tensor, with every hom 𝒱(a, b) coinductively complete. The reference instance is ∞Cat^coind, the coinductively complete theory (Campion arXiv 2311.00205 Def. 1.33; Ozornova–Rovelli–Walde arXiv 2603.11005 Def. 5.25, which agrees with Gepner–Heine's "hypercomplete", ORW Rem. 2.2), enriched over itself by Fun^lax. It is closed for the Gray tensor because coinductive completion is a strong monoidal reflector (Campion Cor. 3.15), and its internal homs into complete objects are complete.
- **X = S_L(Y).** For an algebraically fibrant Y presenting 𝒱, S_L(Y) := 𝒜_or(R_L(−), Y) is an L-model with strict substitution, with S_L(Y)_n the n-cells of Y (Theorem L, `models-comparison-extensions.md` B.3, given its hypotheses (H1)–(H3); (H3) is Agda-checked, (H1)–(H2) discharged, `limits-free-soundness.md` §3.1). The convention check (G) of B.4.1 is settled by the verified unit-condition r5 answer (`conjectures/answered/catt-models-unit-condition-r5-2026-11-20.md`, Q1(b)): 𝒪 = Mod(𝕋_L)[W_L⁻¹] is Gepner–Heine's oriented categories after univalent and hyper-completion of the homs, with the same tensor orientation. The hypercompletion step is Gepner–Heine arXiv 2603.09903 (r5's verification, Inaccuracy 1). So X presents an object of 𝒪: an oriented category in Gepner–Heine's sense after univalent completion and hypercompletion of the homs and completion of the object space (r5 Q1(b)). Every oriented category with hypercomplete homs and complete object space arises this way, and the last completion is a Dwyer–Kan equivalence that leaves the homs unchanged. Y is taken to present the univalent 𝒱 (complete object space; r5 lists the completion of the object space as a step), which §10.5 uses.
- **Points as functors.** By (H1)–(H2), the free oriented category on a pasting context Δ is 𝔉(Δ) = ν_Gray(Δ), and a point γ ∈ X(Δ) is a functor of oriented categories γ : 𝔉(Δ) → 𝒱. The interpretation of a head h over Δ at γ is γ applied to a cell of F(Sp Δ) lying over h's strict filler ⟦h⟧, through the trivial fibration ε_Δ : F(Sp Δ) → N(ν_Gray Δ). Write ⟦coh_{Δ,A}[γ]⟧ ≃ γ(⟦h⟧): equal up to an invertible cell, because the fibres of ε_Δ are contractible.
- **The rest of the kernel.** Proposition C′ chooses fillers for every other head in X, in a well-founded head order (§12.3 there), with the heads' declared marks carried by the choices (condition (a)). The formers are interpreted by the universal objects of 𝒱 (the existence table, `limits-free-soundness.md` §3.3).

### 1.2 The readings

- **`t inv`**: ⟦t⟧ is an invertible cell of 𝒱, i.e. of the hom (∞,ω)-category where it lives. At hom-dimension 0 this says that ⟦t⟧ is an equivalence 1-cell. Since the homs are coinductively complete, inductive, coinductive and bi-invertibility agree there (F1).
- **`t ps`**: reading (A) of `invertibility-markings.md` Prop. 2.4: for every object W and every cell y of 𝒱(W, a) with hd(y) ≥ 1 (a the 0-source of t), the Gray composite y ⊗ ⟦t⟧ is invertible.
- **`C grpd_k` and `C linv_p`**: C ∈ Cat_{k−1}, i.e. every cell of hom-dimension ≥ k of every 𝒱(W, C) is invertible (resp. every cell of C of dimension d, 1 ≤ d < p, is invertible), as in spec §3.3's Semantics. Since S78 these marks are the datum s_C : C → C^{≃k} with ε_C : ι s_C ⇒ 1_C invertible (`grpd-datum.md`). The two readings agree (§4.3, §10.3).
- **`t mix(P|Q)`** (spec §8.1): the full currying of the multimap inverts every mixed cell u_p ⊗ u_q with p, q ≥ 1.
- **Scheme marks** (spec §3.9): a P-mark on x is a P-tower on ⟦x⟧ in the sense of `mark-schemes.md` §9.5, with towers of cells of X. For Inv this coincides with `inv` (Lemma T, §6).
- **Marked contexts**: a point of a marked context is a point γ of the underlying context with each marked variable's image satisfying its reading (and, for schemes, a chosen tower). Substitutions act on points by composition, so a substitution that certifies the marks of its target sends points to points. That is all the substitution part of every soundness statement below needs: **marks are properties of cells (or chosen data for proof-relevant schemes), so they are stable under substitution in X.**

## 2. Facts used throughout

- **F1 (invertibility is the collapse) [cited, verified].** In the coinductively complete theory, the walking coinductive n-equivalence ℰⁿ is equivalent, under Dⁿ, to Dⁿ⁻¹ through the collapse q_n : Dⁿ → Dⁿ⁻¹ (ORW Lemma 5.23 with Def. 5.25; `conjectures/answered/lax-functor-invertibility-2026-12-14.md` eq. (5), its verification item 1). So restriction along q_n identifies Map(Dⁿ⁻¹, B) with the union of the components of Map(Dⁿ, B) consisting of the invertible n-cells, and an n-cell is invertible iff it factors through q_n. This **closes the [conj, G1 check] of `invertibility-markings.md` §2**: the "Eᵏ" there is ℰᵏ, and Eᵏ ≃ Dᵏ⁻¹ holds in the intended theory. It is also the "completeness of the Campion models" that spec §8.1 lists as a citation owed for (MIX-intro) and (GRPD-intro): in the complete theory a cell is invertible iff it extends along the collapse σ_k = q_k.
- **F1⁻ (the same in the inductive theory) [cited; assembled here].** Let C be any (∞,ω)-category, a complete object of Cat_ω in the sense of Campion (Def. 1.27, Example 1.29) and equally an object of ORW's Cat_∞ = lim_R Cat_d (Definition 4.20, §5.1). For n ≥ 1, an n-cell f : Dⁿ → C is invertible iff it factors through the collapse σ_n : Dⁿ → Dⁿ⁻¹, and the factorisation is then unique. *Invertible* means: f has a left and a right inverse in the hom category where it lives, up to identification of cells (ORW Def. 2.5).
  - *Source.* For (∞,d)-categories this is the last item of ORW Remark 2.19: "every invertible (n+1)-arrow f : x → y arises uniquely from an identification x ≃ y", C(s_{n−1}, t_{n−1})^≃(x, y) ≃ C^inv(x, y)^≃. It rests on completeness of the enriched homs: Gepner–Haugseng arXiv:1312.3178, Prop. 5.1.15 (an equivalence is a morphism with an inverse), Prop. 5.1.17 (being one is a property) and Cor. 5.2.10 (complete iff s₀ : ι₀C → ι₁C is an equivalence).
  - *From the statement to the collapse.* Dⁿ is the (n−1)-fold suspension of D¹, and σ_n that of D¹ → D⁰. By the adjunction of suspension with homs (ORW §5.1), a factorisation of f through σ_n with ends x, y is a point of C(s, t)^≃(x, y) lying over f, that is, an identification x ≃ y whose underlying arrow is f.
  - *From d to ω.* C is a sequence of (∞,d)-categories C_d with C_d ≃ R_d C_{d+1} (ORW Lemma 4.3, §5.1), and Dⁿ, Dⁿ⁻¹ are finite-dimensional, so maps from them into C are maps into C_d for any d ≥ n. Take d ≥ n + 1. The invertible n-arrows are the same in every C_d with d ≥ n, since R_d keeps all arrows of dimension ≤ d and all invertible ones above (ORW Lemma 2.23).
  - *Hypotheses against ours.* Only Rezk completeness in every dimension is used, and no coinductive completeness. Coinductively complete objects are a full subcategory of these, so the statement holds in both models. For flagged (non-complete) categories it is false, and we do not use those.
  - *What it does not say.* In the inductive theory a coinductively invertible cell need not be invertible (ORW Cor. 5.40). So a premise met by tower evidence does not give invertibility in C. That is row (II) of `kernel-soundness.md` §46.2, and the citation does not change it.
- **F2 (closure of invertible cells) [standard, via F1].** Invertible cells of an (∞,ω)-category are closed under identities, composites along lower cells and whiskering, and any functor preserves them. Preservation is F1: an invertible cell factors through a collapse, and a functor composed with it still does. Closure under composites and whiskering: a composite of cells each factoring through a collapse is the image of a composite in a pasting of collapsed disks, whose top cell is degenerate (F3 applied to that pasting). An equivalence of (∞,ω)-categories reflects invertible cells because its inverse preserves them. The analogue for coinductive invertibility in weak ω-categories is Benjamin–Markakis (arXiv 2406.12127).
- **F3 (Gray products of shapes are strict) [cited].** For strongly loop-free Steiner complexes, the Gray tensor in the inductive Cat_ω is computed strictly (Campion Cor. 3.5, Example 2.2, for flagged categories, proved in `strict-equals-weak-steiner.md`, Corollary 7; the shapes are gaunt, so the strong monoidal Rezk completion of Cor. 3.15 fixes them). It transfers to the coinductive theory because coinductive completion is a strong monoidal reflector that fixes the strict Steiner shapes (Campion Cor. 3.15; `semantics-gaps.md` (S4), unit-condition r5). Campion's tensor is Gepner–Heine's (Campion's uniqueness theorem, `models-comparison-extensions.md` B.3 (G)). In particular D^{d₁} ⊗ … ⊗ D^{dₙ} is the strict Steiner product, of dimension Σdᵢ, with a unique top atom, and so is Dᵐ ⊗ P for any Steiner pasting shape P.
- **F4 (atom criterion) [cited, verified].** For every (∞,ω)-category W and n ≥ 1, W ⊗ (Dⁿ → ℰⁿ) is the localisation of W ⊗ Dⁿ at the atoms {w ⊗ τ_n}, and dually in the other variable. *In C the same holds with genuine invertibility:* the proof transfers with F1⁻ for its §1 and Campion's Cor. 3.15 at R = 0 for its §3 [argued, 2026-12-23, `reviews/kernel-soundness-53-54-check-2026-12-23.md` §3]. Equivalently, an n-cell of Fun^lax(W, Z) is invertible iff its adjunct inverts every w ⊗ τ_n (`lax-functor-invertibility-2026-12-14.md`, Q1–Q3). Lemma L of `grpd-locality.md` §9.3′ (an invertible cell of a lax hom has invertible components, naturality cells included) is the "only if" half.

## 3. The cell clauses of L

The kernel decides (COH) by the syntax-directed clause list of spec §3.3 (§3.2: "All judgments are decided by the syntax-directed rules of §3.3"). So the soundness of (COH) in X is the soundness of each clause. Exactness is a separate question and not needed here. Throughout, Δ is the coherence's pasting context, γ the point, and g = x₁ ⊗ … ⊗ xₙ a top generator of U(Δ) with factor dimensions dᵢ.

**Gray cells.** The Gray cell g[γ] is an operation-case coherence over Σ D^{d₁} ∨ … ∨ ΣD^{dₙ}. Its strict filler is the top atom of D^{d₁} ⊗ … ⊗ D^{dₙ} (F3). By §1.1 its interpretation is the image of that atom under ⊗ᵢ ⟦xᵢ[γ]⟧ followed by the Gray composition of 𝒱, up to an invertible cell. It is also γ(g), the image of the atom g of 𝔉(Δ), because the shape map Σ D^{d₁} ∨ … → Δ sends the total cell to g.

**Lemma 2.1, weak form [proved here].** Let y : Dᵐ → A be any cell and e : Dᵏ → B an invertible cell, k ≥ 1. Then the image of the top atom of Dᵐ ⊗ Dᵏ under y ⊗ e is invertible, and so with the factors swapped. *Proof.* By F1, e = e′ ∘ q_k. So y ⊗ e = (y ⊗ e′) ∘ (Dᵐ ⊗ q_k). By F3, Dᵐ ⊗ q_k is the strict map Dᵐ ⊗ Dᵏ → Dᵐ ⊗ Dᵏ⁻¹, and the target has dimension m + k − 1. So the image of the (m + k)-dimensional top atom is an identity, which is invertible, and functors preserve that (F2). ∎ The proof in `invertibility-markings.md` §2 differs: it computes Dᵐ ⊗ Eᵏ ≃ Dᵐ ⊗ Dᵏ⁻¹ by colimit-preservation of ⊗. Its conjectural input, Eᵏ ≃ Dᵏ⁻¹, is F1, so that proof is now also complete in the coinductive theory.

- **(INV-fac) [proved here].** Some dᵢ ≥ 1 with xᵢ[γ] inv. By associativity of the Gray composition, g[γ] is (b ⊗ xᵢ[γ]) ⊗ (rest), with b the block before i (possibly of dimension 0). Lemma 2.1 inverts b ⊗ xᵢ[γ]. Then Lemma 2.1 again (invertible first factor) if the rest has positive dimension, or F2 (whiskering) if it does not.
- **(INV-obj) [proved here].** All dᵢ = 0 and every xᵢ[γ] an equivalence. g[γ] is their composite 1-cell, an equivalence by F2.
- **(INV⇒PS) [proved here].** t inv, hd(t) ≥ 1, y earlier with hd(y) ≥ 1. y ⊗ ⟦t⟧ is invertible by Lemma 2.1 with the invertible second factor. That is reading (A).
- **(PS-fac) [proved here].** xⱼ[γ] ps with dⱼ ≥ 1 and some i < j with dᵢ ≥ 1. The block b = x₁ ⊗ … ⊗ x_{j−1} has hom-dimension ≥ dᵢ ≥ 1 and is composed before xⱼ. Reading (A) at W = a₀, y = b inverts b ⊗ xⱼ[γ], and the rest is handled as in (INV-fac). This is `invertibility-markings.md` Prop. 2.4 step 1, which uses nothing strict.
- **(OP-inv) [proved here].** The operation-case coherence is interpreted as γ(T), with T the total cell of U(Δ) in the hom 𝔉(Δ)(a₀, aₙ) = ν(λU(Δ)). There T is a composite, along lower-dimensional cells, of the top atoms and of lower cells (Steiner: every cell of a Steiner ω-category is a composite of atoms and identities). γ is a functor of oriented categories, so on that hom it is a functor of (∞,ω)-categories. It sends the composite to a composite of the images, up to an invertible cell. The images of the top atoms are the Gray cells g[γ], all invertible by the premise, and the lower cells enter only as whiskerings. So γ(T) is invertible by F2.
- **(OP-ps) [proved here].** hd ≥ 1, and every top g has g[γ] inv or a factor xⱼ[γ] ps with dⱼ ≥ 1. Let y be earlier with hd(y) = m ≥ 1. The cell y ⊗ γ(T) is the image of the top atom of Dᵐ ⊗ ν(λU(Δ)), which by F3 is the strict Steiner product. There it is a composite of the top atoms y ⊗ g (one per top generator g of U(Δ)) whiskered by lower cells of Dᵐ ⊗ U(Δ). The image of y ⊗ g is y ⊗ g[γ]. If g[γ] is inv, Lemma 2.1 inverts it. Otherwise (PS-fac) applied to the generator y ⊗ x₁ ⊗ … ⊗ xₙ inverts it: its block before xⱼ contains y and so has positive hom-dimension. Then F2 applies as for (OP-inv). This is Prop. 2.4 step 2.
- **(COH-inv) [proved here].** In the coherence case the strict filler ⟦h⟧ is an identity (supports determine cells; (H3), Agda-checked in `Strict/Recon`). Its lift R_L(h) lies over an identity in the contractible fibre of ε_Δ, so it is equivalent to an identity, hence invertible. γ preserves that (F2). This replaces the appeal to Theorem 2 of `pseudo-vs-gray.md` §3.6 by Theorem L's construction, which has the same inputs ((D)–(F) are what make (H1)–(H2) hold).
- **(OBJ-k) [proved here, for the Cat_{k−1} reading].** The 0-target of t is C, C grpd_k, hd(t) ≥ k. The cell ⟦t⟧ is a cell of hom-dimension ≥ k of some 𝒱(W, C), invertible by the reading. For the datum reading, add §4.3. Read at a time slot in any gap of a multimap, it is the same statement after currying, and Cat_{k−1} is an exponential ideal for both Gray homs (Campion Cor. 3.15; spec §8.1).
- **(OBJ-seg) [proved here].** g = x₁ ⊗ … ⊗ xₙ, p < m with Σ_{p<h≤m} dₕ ≥ k, and the 0-target of xₘ[γ] grpd_k. The block x_{p+1} ⊗ … ⊗ xₘ is a cell of 𝒱(a_p, a_m) of hom-dimension ≥ k with 0-target a_m, so it is invertible by (OBJ-k). Then g[γ] is (front) ⊗ (block) ⊗ (rest), invertible by Lemma 2.1 with the invertible block as a factor.
- **(mark), (CST), (HEAD), (opq-mark).** (mark) is the definition of a point of a marked context. A head's or a constant's declared marks are carried by its chosen filler (condition (a) of C′). The existence of such fillers is the former's row in the existence table, for instance invertible β, η, cone cells for BREP. An opaque definition's marks are those derived for its body, so (opq-mark) is sound by unfolding and the soundness of the body's derivation.
- **(DES), (DES-inv) [proved here].** If t inv, ⟦t⟧ is invertible in 𝒱. Inverse data exists in X: X has every cell of Y, and the composite and identity cells of X are L-coherences, equivalent to 𝒱's by §1.1. So choose t⁻ˡ, t⁻ʳ and λ_t, ρ_t (invertible by F1 and F2: the comparison between X's composite and 𝒱's is invertible, so λ_t can be taken invertible). This is condition (a) for the destructor heads, with their declared marks. (DES-inv): an inverse of an invertible cell is invertible.

**Non-collapse** is unaffected. In the free model it is a syntactic property of derivations (spec §3.3), and in X nothing above inverts an unmarked interchanger.

## 4. The former clauses

Each of these clauses is a mark rule about a former's canonical cells. Its soundness is a property of the object 𝒱 assigns to the former, so it is **relative to** that former's existence-table row.

### 4.1 (LAM-inv)

Soundness in three steps (spec §3.3): E reflects invertibility, cells of Cone(W) are invertible componentwise, and the components are the body cells. Step 2's lax-cotensor case is F4. Steps 1 and 3 are BREP's semantics and the soundness of the other clauses. **[cited, proved on paper relative to BREP (spec §3.3)]**: with F1–F4 now fixed in the coinductive theory, the remaining input is that BREP's comparison E is an equivalence. That is BREP's row (ledger E11/S52), not a mark question.

### 4.2 (FULL-mark) and FULL's term hook

Proposition G of `full-any-mark.md` makes every FULL rule sound in strict models for any mark with a sound reading, using strict factorisation through a sub-ω-category. In 𝒱, Full(L; x. c ms) is the full sub-object on the points satisfying the readings. It is meaningful because the readings of §1.2 are replete (invariant under invertible cells, F2), as `full-any-mark.md` notes after Prop. G. The mark clause itself, (FULL-mark), and its term hook (it reads p = u ; v, spec §6.8) are sound because a whisker of the generic point by maps keeps it among the selected points, up to the associator, which is invertible (spec §6.9's conjugation argument). **[cited, proved for strict models; proved in ∞Cat^coind in §10.2, with Lemma R item 1 proved for X in §10.5.]** (A mono alone does not give the factorisation step; §10.2 uses (M1).)

### 4.3 SUB (S_inv) and the object datum

> **SUB is no longer a rule (spec PR 2294, kernel K_A).** Its soundness below and in §10.3, §10.6 is kept as a record. What the current rules need is the meaning of the data, which no longer goes through SUB:
> - `grpd_k` is the cotensor datum (s_C : C_kC → C_{k−1}C, ε_C : d_C ∘ s_C ⇒ 1 `inv`). It exists iff C ∈ Cat_{k−1}, and its space is contractible (`grpd-k-cotensor.md` §1, from the checked answer filed in `grpd-datum.md` §7.1.4). Its use rule at level k is Lemma U there, a substitution at the universal cell, with F2. (O-colim) and (O-init-g) use that the k-core is a coreflection in 𝒱; in the kernel it is the term T_k (`groupoid-core.md` §1.31, `k-core-theorem.md`).
> - `linv_p` is the datum over V_d(C) = Full([⟦Dᵈ⟧, C]; θ.(λ ∘ θ) inv), d < p. V_d(C) is a full sub-object (FULL's soundness, §4.2 and §10.2), and the datum, a section of it, exists iff every cell of C of level 1 ≤ d < p is invertible (`groupoid-core.md` §1.30).
> - Core(Y) and its rules are derived (spec §6.9), so they need no soundness of their own.

S_inv profiles are invertibility profiles (spec §6.9, adopted 2026-12-22). Proposition W of `groupoid-core.md` §2.2 proves every SUB rule sound for strict Cat_ω and the locally posetal models, with the tail read as coinductive invertibility. Its SUB-uni step uses Lemma L and the collapse q of `grpd-locality.md` §9.3′. Lemma L is a sketch there; F1 and F4 now supply its inputs in the coinductively complete theory, and F4's "only if" half is Lemma L. Its "factors through a sub-object iff on cells" step needs, in (∞,ω), that the selected cells at each level form a union of components of the cell space, contain every invertible cell and are closed under composition. An invertibility profile gives that: F2 for closure, and repleteness because invertibility is invariant under invertible cells. The mark clauses (SUB-mark) and (SUB-tail) with their term hooks (whiskers α ▹ (u ; v′), and left whiskers x ▹ (α ▹ v), spec §6.9) are sound by the spec's conjugation-by-associators argument together with F2. **[cited, proved for strict models; proved in ∞Cat^coind in §10.3, every invertibility profile.]**

**The datum's meaning [proved, given §10.3 and the retract argument of `grpd-datum.md` §5].** With the k-core C^{≃k} = Sub(C; [], …, []; inv):
- *Datum ⇒ C ∈ Cat_{k−1}.* This is the retract argument (for `linv_p` the input is SUB-mark plus reflection of invertibility instead of SUB-tail, §10.3) of `grpd-datum.md` §5: C^{≃k} ∈ Cat_{k−1} by SUB-tail's soundness, the datum exhibits C as a retract of C^{≃k} up to the invertible ε_C, and Cat_{k−1} is reflective, hence closed under retracts. (A direct argument via the Gray cell θ ⊗ ε_C also works. For a j-cell θ with j ≥ 2 the boundary of θ ⊗ ε_C contains the lower Gray cells ∂θ ⊗ ε_C, which are invertible by Lemma 2.1 and cancel.)
- *C ∈ Cat_{k−1} ⇒ datum.* The core's universal property in 𝒱 (the coreflection onto maps whose cells of level ≥ k are invertible), applied to 1_C, gives s_C with ε_C invertible. The rule SUB-uni needs derivable premises, so the semantic universal property is what is used.
So the datum holds iff every cell of hom-dimension ≥ k into C is invertible, i.e. C ∈ Cat_{k−1} at every 𝒱(W, C). This is the semantic counterpart of `grpd-datum.md` §3, whose kernel-level derivation of (OBJ-k) for j ≥ 3 waits on S78(a1). That wait concerns derivability, not soundness. The p-low core and `linv_p` go the same way, with the change noted in §10.3.

**The object-term shortcuts** (the per-former clauses of spec §3.2: (mark), T-lim, T-hom, T-unit, (O-init), (O-init-g), (O-colim), (O-pd), the entailments) are sound in strict models with the per-former facts on paper (`Uniform/ObjectMarks.agda`'s `sound` relative to them). In 𝒱 the entailments follow from the characterisation above. The per-former facts are the closure properties of Cat_{k−1}: limits, cotensors and homs are closed by being a reflective and exponential ideal (Campion Cor. 3.15); (O-colim) and (O-init-g) use that the k-core is a right adjoint (`object-marks.md` §7); (O-pd) is `object-marks.md` §8 (strict; weak sketch via Campion's pasting theorem). **[cited, paper/sketch, relative to the formers' interpretations.]**

### 4.4 BREP's marks, INIT and the h-level witnesses

- BREP's primitive carrier mark (μΔ grpd when Δ asks for it, S78(a3)) is sound under the Cat_{k−1} reading by chapter 9 §9.1's per-former fact. **[relative to S52/S78(a3).]**
- (BREP-mark), "at Φ = X_i the generic model carries Δ's marks", and the head marks of BREP's comparison cells (β, η, cone cells and their inverses, all `inv`) are condition (a) of C′ for these heads. They hold when the formers are interpreted by the representing objects of 𝒱, because a universal property witnessed up to invertible cells provides invertible fillers. **[relative to BREP's row, S52.]**
- (T-init) and (O-pd), which since S78 give a cell clause ("cells of level ≥ max(n + 1, 1) into the object are `inv`"), are sound when μΔ and ⟦Γ′⟧ are interpreted by the initial algebra and the free object, by the per-former facts of chapter 9 §9.1. **[relative to INIT's and ⟦Γ⟧'s rows, UFREE.]**

### 4.5 Chapter 8: A1, C1′, (a′)

- **A1** (I → ⊤ inv). I = μ(X, x : ( ▸ X)) is the free object on a point, which is D⁰ ≃ ⊤ in 𝒱. **[relative to INIT's row.]**
- **C1′** (the gap-marked tensor → A × W inv). This is the verified C1′ (`conjectures/gray-vs-cartesian.md`, researcher §5): A × W is the localisation of A ⊗ W at the mixed cells. Its model scope includes the coinductively complete theory (`no-go-reexamined.md` §4.1, fix F3). **[cited, verified.]**
- **(a′)** (κ_n : C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C) inv). Both sides are Fun^oplax(Dⁿ, C) in 𝒱, by B17-o (`limits-free-soundness.md` §10.8: conventions agree) and chapter 6's lax cotensor. **[relative to lim's row, B17.]**

### 4.6 Gap marks

Reading: §1.2. Gap marks sit in chapter 8's multimap judgment. Proposition C′ does not yet interpret that judgment (S40, multimap judgment; `residuals-unary.md` §9, R5). So this section proves the clauses sound for the semantic reading of multimaps as maps out of Gray tensors, and it becomes part of C′(b) when S40 does. Each clause of spec §8.1:
- *declared*: definition of a point. **[proved here.]**
- *target (graded)*: Theorem 1.3 of `conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md` (verified 2026-12-15) with C1′, and the exponential-ideal step (Campion Cor. 3.15). **[cited, verified.]**
- *source*: `vestigial-review.md` Prop. 9.3 (κ_{A,W} an equivalence when A or W is an ∞-groupoid), stated for the coinductively complete model. A and W are the whole blocks ⊗P and ⊗Q, so the clause asks for `grpd_1` at every input of one block; a tensor of ∞-groupoids is one. (Spec §8.1 asked for one input until 2026-12-23, which is unsound: `reviews/proof-versus-spec-conditions-2026-12-23.md` F1.) **[cited, proved there.]**
- *closure*: precomposition with any map preserves "inverts every mixed cell", since mixed cells go to mixed cells or to their whiskerings, which F2 keeps invertible. A multi-input cut into a block enlarges the block, and the mixed cells of the larger block include the old ones. The clause's last part, that every cut along κ produces the mark, is C1′: κ inverts the mixed cells. **[proved here, with C1′ cited.]**
- *cells*: a reading convention, not a rule that concludes a mark from endpoints. **[nothing to prove.]**
- *(MIX-intro)*: two-sided Lemma L with the collapses q_{k,1}, q_{1,k} (`no-go-reexamined.md` §1.6, independent check §4.5). The citation owed there is completeness of the two Campion models. For the coinductive model it is F1 (and F4 for the two-sided form), and for the inductive one F1⁻. **[cited, checked; both halves of the citation supplied.]**
- *(MIX-iso)* (proposed, `groupoid-core.md` §1.6): an inv cell c : t ⇒ t′ between gap-marked multimaps is gap-marked. In curried form c is an invertible cell of the lax hom Fun^lax(U ⊗ V, T), and the conclusion is that, as a map U ⊗ V → T/⟦D¹⟧ (or out of (U ⊗ V) ⊗ D¹), it inverts every mixed cell u_p ⊗ u_q. By F4, the image of u_p ⊗ u_q in T/⟦D¹⟧ is invertible iff its atoms are: the end atoms are t(u_p ⊗ u_q) and t′(u_p ⊗ u_q), invertible because t and t′ are marked, and the naturality atom c_{u_p ⊗ u_q} is invertible by Lemma L, because c is invertible. Alternatively: an invertible c factors through Fun(ℰ¹, T) ≃ T (F1), so c's adjunct is a marked map composed with a degeneracy. **[proved here, if adopted.]**
- *(MIX-refl)* (proposed, same place): from m ∘ (f, 1_I) mix(W|I), f ∘ θ is inv for every cell θ of level ≥ 1 into W. For a globe θ : Dʲ → W this is Theorem P step 3 of `groupoid-core.md` §1.4: the collapse Y ⊗ I → ΣY of the cylinder onto the suspension sends the mixed cell (f ∘ θ) ⊗ e to Σ(f ∘ θ), and Σb is invertible iff b is. For a cell θ of 𝒦(X, W) with X general, its components θ_x at the cells x of X are globes, so f(θ_x) is invertible for every x, and the "if" half of F4 (the converse of Lemma L) makes f ∘ θ invertible. **[cited (Theorem P, verified at argument level) and F4; if adopted; adoption is the groupoid-core thread's.]**

### 4.7 DESC

DESC's marked clause of CF-L, and the `inv` marks on the cocartesian structure of glue and gp, are condition (a) for those heads. They are sound when 𝒱's colimits satisfy descent in Gepner–Heine's sense (spec §9.2). **[relative to DESC's row, UFREE; S41(b) for its head form.]**

## 5. The evidence layer

Let ⊢ t inv by e. By induction on e, ⟦t⟧ is invertible in 𝒱 at every point of the marked context.
- **`!`**: §3 and §4.
- **inv-intro (`inv₁`, `inv₂`, `invN`) [proved here].** The evidence terms s, s′, l, r are type-checked by the kernel checker (`wt`), so they denote cells of X: s, s′ : v → u, l : s ; t → 1_v and r : t ; s′ → 1_u, where ; and 1 are the L-coherences `rwT` and the disk identity, equivalent to 𝒱's composite and identity (§1.1). By induction, l and r are invertible. In the hom where t lives, t then has a left inverse s and a right inverse s′ up to invertible cells. So s ≅ s ; t ; s′ ≅ s′ by functoriality of composition, and s is a two-sided inverse up to invertible cells. In the homotopy category at that level t is therefore an isomorphism. In a coinductively complete (∞,ω)-category, a cell with a two-sided inverse up to invertible witnesses is invertible: the witnesses are invertible, so the family of such cells is a postfixed point of the coinductive definition, and by completeness coinductive invertibility is invertibility (F1). So ⟦t⟧ is invertible.
- **`can` [proved here].** The upgraded arguments are invertible by induction. Every clause of §3 is proved from the invertibility of argument cells only, not from how it was derived. So the clause's conclusion holds.
- **(INV-clock) [cited, verified].** The clock criterion of the verified r3 answer (`conjectures/answered/invertibility-certificates-r3-2026-11-23.md`; spec §3.7): proved for strict Gray ω-categories, and in the weak case by coinductive completion of the ordinary homs, citations checked against the sources. The four hypotheses are invertible by induction, and the checker has checked the shapes and the word comparisons.
- **ps by conj(θ; e_θ, e′) [proved here].** By induction, ⟦θ⟧ is invertible and ⟦t′⟧ is pseudo, i.e. its Gray cells y ⊗ t′ against the earlier positive cells y are invertible (reading (A), §1.2). θ exhibits ⟦t⟧ and ⟦t′⟧ as equivalent objects of the relevant hom, and the pseudo reading is replete (`full-any-mark.md` Lemma R item 2): y ⊗ t is conjugate to y ⊗ t′ by the Gray cells y ⊗ θ and y ⊗ θ⁻¹, which are invertible by F2 and Gray functoriality. So y ⊗ t is invertible (F2), and ⟦t⟧ is pseudo. Uses of ps evidence in the premises of (PS-fac), (OP-ps) and FULL are sound because those clauses are proved from the readings of their premises only (§3, §10.2).
- **(S-sub) [proved here].** A substitution whose marked images carry checked evidence sends points of the target's marked context to points of the source's, by the induction above. So every judgment of the source transfers. This is the semantic counterpart of `Gray/MarksGEvSubst.admissible` and `Gray/MarksGTermClosure.closure-judge` (ledger S72), which give the syntactic counterpart.

## 6. Schemes

**Lemma T (Inv-towers are invertibility) [proved here].** For a cell x of X, Tow_Inv(x) (`mark-schemes.md` §9.5, towers of cells of X) is non-empty iff ⟦x⟧ is invertible in 𝒱.
- *⇐.* Choose inverse data as for (DES) in §3 (s = s′, l, r invertible), and repeat on l and r. This is a coalgebra on the invertible cells, and the final coalgebra map sends it to towers.
- *⇒.* A tower on x is a map into Y out of the walking tower built with R_L's composites and identities: free generators for x, s, s′, l, r, then the same for l and r, and so on. Its colimit is a walking coinductive isomorphism in ORW's sense, by the argument of the verified r3 answer (its paragraph on the free walking tower with both contractions directed toward identities, via ORW Lemma 5.38 and Cor. 5.39); R_L's comparison cells are invertible, so using its composites changes the stages only up to equivalence. By ORW (arXiv 2603.11005) Lemma 5.20, any such complex classifies coinductive invertibility, independently of the choice of walking object (the verified r3 answer uses this, `conjectures/answered/invertibility-certificates-r3-2026-11-23.md`, verification). So ⟦x⟧ is coinductively invertible, hence invertible by F1. An alternative is the up-to argument of the r3 answer (with R the closure under the comparison cells, R² = R and RX ⊆ Φ(RX)). ∎

With Lemma T:
- **Theorem 9.5** (`mark-schemes.md`) holds in X as stated. It is proved for every model of the unmarked kernel, with towers of cells of that model, and X is one (Proposition C′). So (S-mark), (S-proj), (S-intro), (S-∀), (S-sub), closure and entailment certificates and (S-coh′) are sound.
- **For Inv**, the generic reading (a tower) and the kernel's reading (`inv`) agree by Lemma T. So the kernel may read `inv` as a property, and its projections depend on t only (Inv is a property scheme): this is the "Inv-specific fact" that §9.5 left to (COH-inv)'s soundness, now proved.
- **For Ps**, the kernel's rules are §3's, under reading (A). Ps has no intro (spec §3.7: `ps` is declared, never certified).
- **User schemes** are proof-relevant and get closure and entailment only from checked certificates. Theorem 9.5 covers them.
- **Grpd_k and Trunc_n** are definitions (S78, S74), so their rules are substitutions into §4.3's datum and into chapter 9's telescope. Nothing beyond §4.3 is needed.

## 7. Assembling C′(b)

**The induction.** Propositions G, W and Theorem 9.5 assume a model in which the term judgment is interpreted and the mark judgment sound. Proposition C′ in turn needs the marks of the heads it substitutes, through (S-sub). So the statements are proved together, by one induction on derivations (well-founded by C′'s head order, `limits-free-soundness.md` §12.3): at each derivation step, the terms of its premises are interpreted by C′'s choices so far, their marks hold by the induction hypothesis (with chosen towers for scheme marks), and the step's conclusion holds by the clause's proof above. No step of §§3–6 uses the soundness of a judgment derived later than the one being proved.

Proposition C′ needs (b): each clause of (VAR), (CST), (HEAD), (COH) is sound in X. By §3, (VAR) is (mark), (CST)/(HEAD) are condition (a), and (COH) is its clause list. §4 covers the clauses for formers, §5 the evidence form of the judgment that substitution and the premises use, and §6 the schemes. Marks are properties of cells (§1.2), so C′'s recursion makes every derivable mark hold. That is the conclusion of C′.

**For the consumers.**
- **C3-IK** (`limits-free-soundness.md` §11.9): "the two localisations, at μ and at all derivably marked cells, agree by (b)". By Theorem M every derivably inv cell is invertible in 𝒱, so inverting μ inverts them too. The proviso is discharged for L's clause list, DES and the evidence layer.
- **B4-g (marked L), B4-inv** (§12.10 there): the same proviso, discharged in the same way. Their Δ^K uses only (DES) towers over generators, covered by §3 and Lemma T.
- **C5⁺ / C5a** (spec §8.5): their weak half waited on E11. The marks row of E11 is now closed for the clause list. The other rows of E11 (DESC/INIT, S40, S41(b), S43) are not mark questions.

## 8. What is still open

| Item | What | Owner |
|---|---|---|
| Former rows | BREP (S52) with its carrier `grpd` (S78(a3)), INIT/⟦Γ⟧/DESC (UFREE), lim (B17), S41(b), S43: the rows that §4 is relative to | as in the ledger |
| FULL and SUB in (∞,ω) | **proved in ∞Cat^coind 2026-12-22 (§10)**, SUB for every invertibility profile (via (M3), no borrowed existence), FULL with Lemma R item 1 proved for X (§10.5) | closed: Lemma R1 (§10.5) |
| §10 for a general 𝒱 | **done 2026-12-22 (§10.6)**: in any oriented category with terminal unit and enriched tensors by disks, FULL's and SUB's rules are sound once their represented sub-presheaves are representable by monos. That existence is the formers' row in 𝒱; it holds in ∞Cat^coind (§10.2–10.3) | existence in other 𝒱: recorded in kernel-soundness row 10 ("Prove the whole kernel sound") |
| Gap marks under C′ | §4.6 holds for the semantic reading of multimaps; it enters C′(b) when the multimap judgment is interpreted (S40, `residuals-unary.md` §9) | thread "Settle chapter 8's multimap judgment" (S40 row: Prop. C′(b) for ccoh, cites §2, Lemma 2.1 and §4.6) |
| (MIX-intro), inductive half | **closed 2026-12-22**: F1⁻ in §2 | — |
| (MIX-refl), (MIX-iso) | adoption, and their encoding with the gap marks | groupoid-core thread (S64(c⁗)(v)) |
| S35 Agda | (S-proj) on derived evidence and (S-∀) in `Schemes/Evidence`; entailment certificates as syntax; the abstract kernel instantiated at `MarksG`; RInv's certificate in a non-strict model | T1M |
| Agda for Theorem M | none planned: the theorem is about the (∞,ω) model, which the Agda formalisation does not encode (`semantics-gaps.md` §2: Agda targets syntax and strict models) | — |

## 9. Independent check

2026-12-22, independent reviewer agent: **CORRECT WITH FIXES**, all applied. The core proofs for L's clause list, DES, inv-intro, `can`, (S-sub) and Lemma T ⇐ were confirmed. Fixed: (MIX-refl)'s proof (was circular through F4; now Theorem P step 3 plus F4's "if" half); (MIX-iso) proved the transport of the mark instead of the mark on the cell (now F4 on the atoms of c's image); (OBJ-k) now uses the spec's Cat_{k−1} reading, with the datum agreement marked relative to SUB; §4.3's direct argument covered only j = 1 (now the retract argument of `grpd-datum.md` §5); Lemma T ⇒ cited Benjamin–Markakis outside its setting (now ORW Lemma 5.20 via r3); (OP-ps) and F3 now cite the strict Steiner product and the transfer to the coinductive theory; the circular order of C′, G, W and Theorem 9.5 is now one simultaneous induction (§7); (COH)'s reduction no longer cites Prop. 6.1; FULL's and SUB's term hooks and BREP's carrier mark added; FULL and SUB downgraded to sketches in (∞,ω); Theorem L's (G) is settled by r5 (no new row); the owed citation is half discharged; locations corrected (no-go §4.1, gray-vs-cartesian researcher §5); headline made conditional; gap marks placed outside C′ until S40.

2026-12-22, second independent reviewer agent, on §10 (FULL and SUB in ∞Cat^coind): **CORRECT WITH FIXES**, all applied. (M1) now cites globe detection (M0) directly; the colimit is over Θ/W, not globes; the sub-objects are built by (M3) as sub-Θ-spaces, which removes the (eso, ff) citation and the dependence on §1.7's "plausible" general Y_S; FULL is relative to Lemma R item 1; SUB-uni uses the q_{1,k} induction instead of general collapses; the tail hooks go through SUB-tail; `linv_p`'s datum agreement uses reflection; scope restricted to the reference model.

2026-12-22, third independent reviewer agent, on §10.5 (Lemma R1): **CORRECT WITH FIXES**, all applied: mapping spaces via a simplicial frame and point spaces as iterated Kan fibres (not Theorem L); completeness of the homs, not of Y; fillers chosen by sections of the solution fibrations, jointly for packages contractible only as a whole (DES towers, LIFT with β), which makes every term a simplicial map and fixes the induction; paths in the total cell space with moving boundary; Y presents the univalent 𝒱; INIT/DESC conditional; S defined on the Θ-space object space.

## 10. FULL and SUB in the reference model [proved here; scope and inputs in §10.4]

*SUB is no longer a rule (spec PR 2294). Its parts of this section are kept as a record; FULL's parts are current. The core is derived and the k-cores are terms, so they need no former row.*

Propositions G (`full-any-mark.md`) and W (`groupoid-core.md` §2.2) are proved for strict models: factorisation through a strict sub-ω-category is checked on cells, and ε is an identity. This section proves the same rules in the reference instance 𝒱 = ∞Cat^coind with Fun^lax homs, for the readings of §1.2. Present ∞Cat^coind as the full subcategory of complete Segal Θ-spaces that are local for the coinductive collapses ℰⁿ → Dⁿ⁻¹ (Campion Def. 1.33; ORW Def. 5.25; Rezk's Θ-spaces). "Mono" means a monomorphism: Map(A, C) → Map(A, B) is an inclusion of path components for every A. Following the spec's lax convention, a level-k cell of Fun^lax(W, B) is a map W ⊗ Dᵏ → B, so a mono induces monos on every Fun^lax(W, −).

### 10.1 Three general facts

- **(M0) Globes detect equivalences** in ∞Cat^coind. The functors Map(θ, −), θ ∈ Θ, are jointly conservative on complete Segal Θ-spaces. Each θ is an iterated pushout of globes along globes (the Segal condition), so the Map(Dʲ, −) are jointly conservative. Local objects form a full subcategory, so this holds there too. The density statement (D) of `groupoid-core.md` §1.8 is a consequence of this fact, not its source.
- **(M1) Globes detect factorisation through a mono.** Let m : C → B be a mono and h : W → B. Then h factors through m iff every globe Dʲ → W → B does, and the factorisation is unique up to a contractible choice. *Proof.* The pullback P = W ×_B C → W is a mono. Factorisations of h correspond to sections of P → W, and a mono with a section is an equivalence. By (M0), P → W is an equivalence iff every globe of W lifts to P, i.e. iff every globe Dʲ → W → B factors through m. Uniqueness is monicity. ∎ The same holds with globes replaced by any family of objects A_i with W ≃ colim A_i, because Map(colim A_i, C) = lim Map(A_i, C) is a union of components of lim Map(A_i, B) (a limit of (−1)-truncated maps is (−1)-truncated).
- **(M3) Sub-objects cut out by admissible cells.** Let 𝔄 be a class of θ-cells θ → B (for all θ ∈ Θ) that is
  1. replete (a union of path components of each space B_θ),
  2. closed under restriction along every map θ′ → θ of Θ,
  3. Segal-local (a θ-cell is in 𝔄 iff its restrictions to the globes of θ's spine are), and
  4. collapse-stable (a map ℰⁿ → B whose θ-cells are in 𝔄 has an extension Dⁿ⁻¹ → B, given by B's completeness, whose θ-cells are in 𝔄).

  Then the sub-Θ-space B_𝔄 ⊆ B of admissible cells is an object of ∞Cat^coind, and ι : B_𝔄 → B is a mono. A globe of B factors through ι iff it is in 𝔄. *Proof.* By 1, B_𝔄 is levelwise a union of components, so ι is a levelwise mono of Θ-spaces, hence a mono. The Segal maps of B_𝔄 are the restrictions of B's to unions of components, and these match by 3, so B_𝔄 is Segal. By 4, Map(Dⁿ⁻¹, B_𝔄) → Map(ℰⁿ, B_𝔄) is the restriction of an equivalence to matching unions of components, so B_𝔄 is local; completeness is the case n = 1. The last statement holds by construction. ∎

### 10.2 FULL

Let S be the set of objects x of ⟦L⟧ with ⟦c(x)⟧ satisfying the readings of ms. **S is replete**, i.e. a union of components of the object space, provided c's interpretation is invariant under invertible cells in the point x. That is Lemma R item 1 of `full-any-mark.md` (a sketch there), proved for X as Lemma R1 (§10.5). The readings themselves are replete by Lemma R items 2–3, with F1 and F2.

Interpret Full(L; x. c ms) as L_S := L_𝔄 for 𝔄 = the θ-cells all of whose vertices lie in S. This 𝔄 satisfies (M3): 1 by repleteness of S, 2 and 3 because the vertices of a restriction or of a spine piece are vertices of the cell, and 4 because the extension's vertices are those of the ℰⁿ-cell.
- *FULL-form.* (M3).
- *FULL-uni.* The premise is derivable over Γ, w : ⊤ → W. By the induction of §7, h sends every object of ⟦W⟧ into S. So every globe of W goes to a globe with vertices in S, and h factors through ι by (M1), uniquely up to contractible choice, with ε_h : ι ∘ ⟨h⟩ ≃ h invertible.
- *Higher levels and FULL-η.* Write W ≃ colim_{Θ/W} θ, so W ⊗ Dᵏ ≃ colim θ ⊗ Dᵏ (⊗ preserves colimits in each variable). By (M1) in its colimit form, a level-k cell β : W ⊗ Dᵏ → L factors through ι iff each β|θ ⊗ Dᵏ does. θ ⊗ Dᵏ is a strict Steiner product (F3), whose objects are the pairs (v, ε) with v a vertex of θ and ε ∈ {0, 1}, and whose θ′-cells have vertices among these. So β|θ ⊗ Dᵏ factors iff the two end functors of β send the vertices of θ into S. Hence β lies in Fun^lax(W, L_S) iff its two end functors do: Fun^lax(W, L_S) is the full sub-object of Fun^lax(W, L) on the maps that factor, which is FULL's enriched universal property. η is the comparison of (M1)'s uniqueness.
- *FULL-mark and its term hook.* For p = u ; v with v = ι or such a composite, ⟦p⟧ is equivalent to an object of L_S (via associators), so it is in S by repleteness, i.e. ⟦c(p)⟧ has the readings. The domain check ⊤ is what makes this a statement about an object.
- *Substitution.* The premises are kernel judgments, and marks are properties stable under substitution (§1.2). ∎

### 10.3 SUB at invertibility profiles

Let π have level set J: the levels j ≤ n with ms_j = inv, and every j > n if τ = inv. Let 𝔄_J be the θ-cells θ → L that send every cell of θ at a level in J to an invertible cell. It satisfies (M3):
1. Invertibility is replete.
2. Under a Θ-map θ′ → θ a level-j cell goes to a composite of level-j cells and whiskerings, or to an identity; F2 keeps invertibility.
3. The cells of θ are composites of the cells of its spine globes (θ is strict), so F2 again.
4. The extension Dⁿ⁻¹ → L of a map ℰⁿ → L has as cells the faces of the ℰⁿ-cell and their identities.

Interpret Sub(L; π) as L_J := L_{𝔄_J}. This is the semantic wide sub-object for **every** invertibility profile, so the existence of Y_S no longer has to be borrowed from `groupoid-core.md` §1.7. By §1.7's statement (1), it agrees with the image construction there, whose kernel definability is §1.7's subject and not needed here.
- *SUB-form.* (M3).
- *Universal property.* By (M1), h : W → L factors through ι iff every globe of W goes to a globe in 𝔄_J, i.e. iff h sends every cell of W at a level in J to an invertible cell. The factorisation is unique, with ε_h invertible.
- *SUB-uni.* The finite-level premises give, by the induction of §7, (h ∘ α) inv for every j-cell α of W with j ∈ J, j ≤ n. If τ = inv, the tail premise gives (h ∘ α) inv for every level-(n+1) cell α of every 𝒦(X, W). For a j-cell β of W with j > n, argue by induction on j − n as in the independent check of `grpd-locality.md` §9.3′, which uses only q_{1,k} and the currying 𝒦(Y ⊗ D¹, C) ≃ 𝒦(D¹, 𝒦(Y, C)) instead of a general collapse q_{a,b}. F4's "only if" half (Lemma L) then makes h(β), the top component, invertible. So h sends every cell at a level in J to an invertible cell, and it factors.
- *ι reflects invertibility.* Let β : D^ℓ → L_J with ιβ invertible. By F1, ιβ ≃ β̄ ∘ q_ℓ with β̄ = ιβs, where s is a section of q_ℓ. Since β̄ = ι(βs) factors through ι, monicity gives β ≃ βsq_ℓ, and β is invertible in L_J.
- *SUB-tail.* Let θ be a cell of 𝒦(W, L_J) of level ℓ > n (τ = inv). Its components, the images of the cells α ⊗ top_ℓ of W ⊗ D^ℓ, sit at levels > n. Their images under ι are invertible by the universal property, so they are invertible in L_J by reflection. By F4's "if" half, θ is invertible.
- *SUB-mark and its term hooks* (spec §6.9).
  - Domain ⊤, j ∈ J, j ≤ n: the cell is ι applied to a level-j cell of L_J, invertible by the universal property at h = ι.
  - j > n, any domain W: the whisker α ▹ (u ; v′) is equivalent, by associators, to (α ▹ (u ; u′)) ▹ ι. The inner cell is a level-j cell of 𝒦(W, L_J), invertible by SUB-tail, and whiskering keeps it invertible (F2).
  - x ▹ (α ▹ v): the same after reassociation.
- *(higher) and SUB-η.* The spec's (higher) clause is SUB-uni at W ⊗ Dᵏ, so it holds by SUB-uni with W := W ⊗ Dᵏ, together with monicity for the fixed boundary. SUB-η is (M1)'s uniqueness. For the encoded premise forms of `Binder/Sub` (x ▹ β, β inv, the CylTop component), the reduction runs as follows. By (M1) in colimit form over W ≃ colim θ, factorisation is checked on each θ ⊗ Dᵏ. That is a strict Steiner product, generated under composition by its atoms α ⊗ c, so by F2 the check reduces to the atoms. These are the components that Proposition W's encoded cases inspect, with Lemma L read as F4. The last step uses that strict Steiner complexes are generated by their atoms (Steiner, *Omega-categories and chain complexes*, 2004: the atoms of a loop-free basis generate).
- *Substitution.* As for FULL. ∎

**Consequences for the object marks.**
- *`grpd_k`.* C^{≃k} = L_J with J = {j ≥ k} lies in Cat_{k−1} by SUB-tail. A retract (up to the invertible ε_C) of an object of Cat_{k−1} lies in Cat_{k−1}, because Cat_{k−1} is reflective. The coreflection is the universal property above at h = 1_C. So the datum reading and the Cat_{k−1} reading agree.
- *`linv_p`*, with J = {1, …, p − 1} and τ = ∅. Datum ⇒ property uses SUB-mark's level-j case (ι sends the level-j cells of the core to invertible cells) together with ε_C. A level-j cell θ of C, 1 ≤ j < p, is a retract of ι s_C θ in the arrow object, via ε_C, and a retract of an invertible cell is invertible. Property ⇒ datum is the universal property at 1_C.
- So Theorem M part 1's qualification is discharged for every invertibility profile.

### 10.4 What §10 rests on

- **Lemma R item 1** (`full-any-mark.md` §3, sketch there): the interpretation of a term c over Γ, x : ⊤ → L is invariant under invertible cells x ≅ x′. FULL needs it. SUB does not, because its admissibility uses only invertibility of cells. Proved for X in §10.5.
- **The Θ-space presentation** of ∞Cat^coind used in (M0) and (M3): standard (Rezk; Campion Def. 1.33; ORW Def. 5.25). The Steiner atom generation (Steiner 2004) and F3.
- **Scope.** §10.2–10.5 are proved for 𝒱 = ∞Cat^coind, the spec's reference model 𝒦. §10.6 gives the rules in any oriented category 𝒱 of Theorem M, relative to the existence of the representing objects.

### 10.5 Lemma R item 1 in X [proved here, argument level; independently checked, fixes applied]

**Setting.** Every Y is fibrant in the transferred model structure on 𝒜_or (because UY is fibrant), and F(Sp Δ) is cofibrant (every presheaf is injective-cofibrant and F is left Quillen). Both facts are from `models-comparison-extensions.md` B.2, with Nikolaus's transfer, whose hypothesis holds because the cofibrations of 𝓜_or are monomorphisms. Fix a simplicial frame Y_• of Y with Y_0 = Y (Hirschhorn ch. 16) and put Map^r(A, Y) := 𝒜_or(A, Y_•). For cofibrant A this is a Kan complex whose vertices are 𝒜_or(A, Y), and precomposition with any map is simplicial. The **point space** P(Γ) of a kernel context is built by iterated strict fibres of the restrictions Map^r(F Dₙ, Y) → Map^r(F ∂Dₙ, Y). These restrictions are Kan fibrations, because F∂Dₙ → F Dₙ is a cofibration. Its vertices are Proposition C′'s points, and marked variables cut out unions of components. We also take Y to present the univalent 𝒱, with a complete object space (r5: 𝒪 includes completion of the object space; §1.1).

**Choice of fillers.** Proposition C′ allows any choice of fillers as in its condition (a). Choose them by sections. For each head h, or jointly for each package of heads whose data is contractible only as a whole (DES's tower as one package; LIFT's lift with its β; a former with its comparison cells), the space Sol → P(Δ_h) of fillers with the declared marks is a trivial fibration over a cofibrant base:
- coherence heads are fixed once in R_L;
- formers' universal data is contractible because the object space is complete;
- DES's tower is contractible by F1, since Map(ℰⁿ, B) ≃ Map(Dⁿ⁻¹, B) over the invertible components;
- declared marks cut out unions of components.

So Sol → P(Δ_h) has a section, and C′(a) takes its vertex values. Then, by induction on terms (and on argument tuples σ, whose later components lie over the earlier ones), every ⟦c⟧ and every ⟦σ⟧ is a simplicial map P(Γ) → (cell or object space).

**Lemma R1.** Let c be a term or object term over Γ, x : ⊤ → L, interpreted in X as above. Let (γ, x), (γ, x′) be points that differ by an invertible cell e : x ≅ x′. Then ⟦c⟧(γ, x) and ⟦c⟧(γ, x′) are joined by a path in the total cell space Map^r(F Dₙ, Y), or in the object space, lying over the path of their boundaries. So every reading that is invariant along such paths holds at one iff at the other, and the readings of §1.2 are (Lemma R items 2–3 of `full-any-mark.md`, with F1 and F2).

*Proof.* The fibre of P(Γ, x) over γ is the strict fibre of Map^r(F D₁, Y) over the fixed boundary (⊤, ⟦L⟧[γ]). It is equivalent to the core of the hom 𝒱(⊤, ⟦L⟧[γ]). Since the homs of Y are complete (Thm 2.4.8's morphism condition), and coinductively complete by F1, an invertible cell x ≅ x′ is a path in this fibre. ⟦c⟧ is a simplicial map, so it sends the path to a path. The binder cases are included:
- BREP and FULL, nested in c, are interpreted from their bodies. By the induction, a body is a simplicial map over the total point space, bound variables included.
- For a nested FULL, the inner set S is replete by R1 applied to the inner body, which is a smaller term.
- The universal objects at the two ends are then joined by (M1)'s factorisation, transported along the path.
- SUB has no body.
- INIT and DESC are covered once they are interpreted (UFREE's rows, excluded from C′ for now). ∎

**For §10.2.** R1 shows that the X-points x satisfying the readings form a union of components of P(Γ, x)_γ. That Kan complex is equivalent to the object space ⟦L⟧_pt of the Θ-space presentation. So S, defined as the corresponding union of components of ⟦L⟧_pt, is replete, and FULL-uni's "h sends every object into S" reads through the same equivalence. Only the direction "path ⇒ reading transfers" is used.

This replaces item 1's "a term is a functor out of the free model", which would need the naturality filler for the whole kernel, by homotopy invariance in X. For syntax, the naturality filler is the stronger statement, a kernel term c(e) that exhibits the path. That belongs to the naturality-filler work, and nothing here depends on it.

### 10.6 FULL and SUB in a general oriented category [proved here, argument level, relative to existence; independently checked, fixes applied]

Let 𝒱 be an oriented category as in Theorem M: homs 𝒱(W, L) in ∞Cat^coind, Gray-functorial composition, a terminal unit ⊤ (A1), and **enriched** tensors by disks, 𝒱(W ⊗ Dᵏ, L) ≃ Fun^lax(Dᵏ, 𝒱(W, L)) in the spec's orientation (the kernel's ⊗ and the clauses (higher) presuppose them). In particular a level-k cell of 𝒱(W, L) is a map W ⊗ Dᵏ → L. A general 𝒱 need not have full or wide sub-objects. Interpreting FULL and SUB in 𝒱 means asking for objects that represent the following presheaves of spaces. That is the formers' existence row in 𝒱, exactly as for lim or BREP.

- **FULL.** With S ⊆ π₀ Map(⊤, L) the replete set of points satisfying the readings (Lemma R1), let Full_S(W) ⊆ Map(W, L) be the union of components of the maps h with h ∘ w ∈ S for every point w : ⊤ → W. It is natural in W. **(E_FULL):** an object L_S with ι : L_S → L such that ι ∘ − : 𝒱(W, L_S) → 𝒱(W, L) is fully faithful (an equivalence on all homs of these (∞,ω)-categories) with essential image Full_S(W), naturally in W. Since FULL is a full sub-object, the enriched form is part of what the former means.
- **SUB.** Let Adm_J(W) ⊆ Map(W, L) be the union of components of the **admissible** maps h. These are the maps with (h ∘ α) invertible for every cell α of 𝒱(⊤, W) at a level j ∈ J with j ≤ n, and, if τ = inv, for every level-(n+1) cell α of every 𝒱(X, W). These are SUB-uni's premises read semantically. Admissibility is replete, and it is natural in W because precomposition preserves it. **(E_SUB):** an object L_J with ι : L_J → L such that ι ∘ − is an equivalence Map(W, L_J) ≃ Adm_J(W), naturally in W.

Under (E_SUB), the k-cells of 𝒱(W, L_J) are the maps W ⊗ Dᵏ → L_J, i.e. Adm_J(W ⊗ Dᵏ), by enriched tensoring. ι ∘ − is a mono on homs: it is a mono on every Map(W ⊗ Dᵏ, −), and globes detect diagonals (M0). So the image of 𝒱(W, L_J) in 𝒱(W, L) is a sub-(∞,ω)-category whose k-cells are the admissible maps out of W ⊗ Dᵏ. That this is a sub-category is a consequence of (E_SUB), not a premise. For FULL, the enriched statement is (E_FULL) itself.

**Proposition 10.6.** Given (E_FULL) and (E_SUB), every FULL and SUB rule is sound in 𝒱 for the readings of §1.2.

*Proof.* Every rule is a statement about the represented presheaf, and the representing equivalence replaces (M1).
- *FULL-uni and SUB-uni.* By the induction of §7, the premises say that h ∈ Full_S(W) (resp. Adm_J(W)). So h factors through ι, uniquely up to contractible choice, and ε_h is invertible.
- *Higher and η.* For SUB, a k-cell of 𝒱(W, L) lies in the image iff it is admissible as a map W ⊗ Dᵏ → L. That is SUB-uni at W ⊗ Dᵏ, the spec's (higher). Monicity handles the fixed boundary. For FULL, (E_FULL) is stated enriched: ι ∘ − is fully faithful, so a cell of 𝒱(W, L) lies in the image iff its ends do. η is the uniqueness of the factorisation.
- *FULL-mark.* ι ∘ p ∈ Full_S(⊤), so ⟦p⟧ ∈ S (take w = 1_⊤).
- *SUB-mark, domain ⊤.* 1_{L_J} corresponds to ι ∈ Adm_J(L_J), so ι is admissible. This gives the cases j ≤ n with domain ⊤.
- *ι reflects invertibility.* Let β be a level-ℓ cell of 𝒱(W, L_J) with ι ∘ β invertible. By F1 in the (∞,ω)-category 𝒱(W, L), ι ∘ β ≃ (ι ∘ β s) q_ℓ, where s is a section of q_ℓ. Now β s q_ℓ is a cell of 𝒱(W, L_J), and ι ∘ − is a mono on cells, so β ≃ β s q_ℓ, and β is invertible. Only F1 and monicity are used.
- *SUB-tail.* By induction on ℓ − n, for cells θ of 𝒱(W, L_J) of level ℓ > n, over every domain W.
  - Base ℓ = n + 1: ι ∘ θ is a level-(n+1) cell of 𝒱(W, L), and it is invertible by admissibility of ι at X := W. Then reflect.
  - Step ℓ > n + 1: put θ′ := θ ∘ (W ⊗ q_{1,ℓ−1}), an (ℓ−1)-cell of 𝒱(W ⊗ D¹, L_J) ≃ Fun^lax(D¹, 𝒱(W, L_J)). It is invertible by the induction hypothesis at domain W ⊗ D¹. F4's "only if" half (Lemma L) holds in the (∞,ω)-category 𝒱(W, L_J), and it makes the top component, θ, invertible.
- *SUB's tail hooks.* These come from SUB-tail and F2, as in §10.3.
- *Substitution.* As in §10.2. ∎

In ∞Cat^coind, (E_FULL) and (E_SUB) hold, with L_S and L_J from §10.2–10.3. At level 0 the tail condition at n + 1 is equivalent to "every level > n": one direction is §10.3's SUB-uni induction, the other is its SUB-tail. Whether another oriented category has these objects is a property of that model, not of the rules. It is the existence part of FULL's and SUB's row in `kernel-soundness.md` (row 10).

*Check (2026-12-22, fourth independent reviewer agent): CORRECT WITH FIXES, applied: presheaves of spaces with representability in place of an asserted sub-category, enriched disk tensors, SUB-tail by induction via q_{1,ℓ−1} and Lemma L in the hom, reflection by F1 and monicity only, §1.1's description of 𝒪 completed, kernel-soundness row 10 updated.*

## 11. Lifts of invertible cells (LIFT-inv) [proved here, argument level; independently checked, fixes applied]

*Added 2026-12-22 for spec §3.3 (LIFT-inv). The C5⁺ span-translation check asked for (FULL-inv) and (DESC-inv) (`kernel-soundness.md` §§33–35). They are stated here once, for every primitive lifting head.*

Some primitive formers state their universal property as lifts against a comparison functor R : X → Y between (∞,ω)-categories. This is the shape of the LIFT schema of spec §7.1. A *lift* of θ : R u → R u′ is a head v : u → u′ together with invertible cells that exhibit R v as θ, up to conjugation by invertible comparison cells on the boundary. Those cells are β for BREP and ε for FULL and SUB. The primitive lifting heads are fixed and syntactic:

| Former | R | head v |
|---|---|---|
| BREP, Λ on cells (spec §9.3) | E : 𝒦(W, ∀Δ.Φ) → Cone(W) | Λc |
| FULL (higher) (§6.8) | ι ∘ − onto Full_S(W), fully faithful | ⟨α⟩ |
| SUB (higher) and (SUB-cons) (§6.9) | ι ∘ − onto Adm_J(W), mono | ⟨β⟩, ē |
| DESC_{k+1} (§9.2), every marking μ | R_μ, mono (§11.2) | v |
| (G-abs) at k ≥ 1 (§6.10) | restriction Sect(P → Y) → Sect_g(P_g → Y_g) | the lifts of G-abs |
| (tr-lift) at k ≥ 1 (§9.2) | R_{χ,T′}, χ distinguished | its fillers |

Several formers are derived through BREP: FREE, INIT (Proposition B.1), colimits (initial models, §6.3), and the localisation of §9.7, which is a pushout. Their lifting cells are Λ-terms, so (LAM-inv) covers them, with body-cell premises. They need no clause of their own. The clause is:

    (LIFT-inv)   v a lifting head of θ,   θ inv   ⟹   v inv.

**Proposition 11.1.** Let R : X → Y be a functor of (∞,ω)-categories. Let v be a cell of X such that R v is θ up to conjugation by invertible cells, with θ invertible. Then v is invertible in either of two cases:
- (a) R satisfies LIFT_{k+1} at invertible θ at every level k;
- (b) R is a monomorphism, that is, (−1)-truncated on every Map(D^ℓ, −).

*Proof.* R v is invertible. Conjugation by invertible cells preserves invertibility (F2), and invertibility transfers along an invertible higher cell R v ≅ θ′, because the invertible cells form a union of components (F1).
- **(a)** Let P be the class of cells w of X with R w invertible. Take v ∈ P, with v : u → u′. Let ψ be an inverse of R v in Y, with invertible witnesses λ : R v ; ψ ⇒ 1 and ρ : ψ ; R v ⇒ 1.
  - ψ is invertible, so LIFT gives w : u′ → u with R w ≅ ψ.
  - R preserves composites and identities up to invertible cells. Composing with λ therefore gives an invertible cell R(v ; w) ⇒ R(1_u) between images of the parallel cells v ; w, 1_u : u → u.
  - LIFT at the next level, at this invertible cell, gives l : v ; w ⇒ 1_u with R l isomorphic to it. So R l is invertible, and l ∈ P.
  - Symmetrically, r ∈ P, using a second lift w′ of ψ.
  - So every v ∈ P has a left and a right inverse up to witnesses in P. That is, P ⊆ Φ(P) for ORW's coinductive-invertibility functor Φ (ORW §5). By the coinduction principle every cell of P is coinductively invertible, hence invertible by F1.
  - Only lifts of invertible cells are used. This is the coinductive form of "an equivalence reflects invertible cells" (F2's line).
- **(b)** This is the reflection argument of §10.6. By F1, R v ≃ (R v) s q_ℓ = R(v s q_ℓ). R is mono, so v ≃ v s q_ℓ, which is degenerate and hence invertible. ∎

**Which case applies.**
- BREP and FULL satisfy (a): their rules give lifts at every cell, so in particular at invertible ones.
- SUB satisfies (b) by (E_SUB) (§10.6).
- DESC_{k+1} satisfies (a) when μ marks every positive-dimensional variable, because then there is no side condition on θ.
- For partial μ, DESC lifts only cocartesian θ, so case (a) would need ψ and the later witness cells to be cocartesian. Case (b) needs no such thing: R_μ is mono at every μ (§11.2).

**Reading the premise θ inv.**
- **Y a hom of the kernel.** θ inv is the mark judgment, or evidence for it (§3.7).
- **Y = Cone(W), or Diag(Γ, C).** θ is a tuple of components, and θ inv means every component is inv, comparison and naturality components included. This is step 2 of (LAM-inv)'s semantics (spec §3.3): Y is a lax limit of homs (for Diag, also Diag(Γ, C) ≃ 𝒦(⟦Γ⟧, C)), so a cell is invertible iff each of its images is, and in each lax cotensor iff its adjunct inverts every atom (Lemma L).
- **Y = Desc^μ(Γ; γ), at any μ.** Y is a sub-(∞,ω)-category of such a lax limit, cut out by inv marks and the cocartesian structure. Its inclusion is mono, so it reflects invertibility by (b). The inverse of an invertible cell stays in it, because equivalences preserve cocartesian structure and inverses of inv cells are inv. So the componentwise reading holds there too.

**Evidence at premises.** The inv premises of FULL-uni (at ms ∋ inv), of (LAM-inv) and of (LIFT-inv) may be met by evidence, as SUB-uni's already are. So may DESC_{k+1}'s cocartesian side condition at a partial μ: "θ inv", by mark or evidence, meets it (an inv cell read componentwise with its comparisons is cocartesian, §11.2 (ii); §11.3). This is sound because evidence is sound (§5), and these clauses are proved from the semantic reading of their premises only.

**The rows G-abs and tr** *[added 2026-12-22, ledger S88(d); argued, checked by "Settle the kernel mark judgment"].* Both rows admit every θ, so LIFT holds at every level and case (a) applies.
- *G-abs.* Y is a limit over the space G of the section spaces of the fibres. A cell of a limit is invertible iff its components are. So "θ inv" judged in Γ, g, at the generic point, says that θ is invertible in Y. This uses that G is `grpd_1`: every arrow of G is invertible, so the lax naturality cells of a cell of Y are too. Over a base like D¹, a cell that is `inv` at each point need not be invertible, which is the (INV-pt) collapse of E26. The conclusion is a mark in Γ and not a new term, so the standing constraint of spec §6.10 is not touched.
- *tr.* X and Y are categories of 2-cells between fixed maps, so for k ≥ 1 θ is a cell of dimension k + 2 of the kernel, and its mark is the judgment. At k = 0, θ is an object of Y, a 2-cell over c. R_{χ,T′} is an equivalence between categories whose objects are lax 2-cells, and this says nothing about whether the 2-cell R⁻¹θ is invertible as a 2-cell. That mark is the derived (tr-cc), at a distinguished θ, and (LIFT-inv) must not be read at k = 0.
- *Why the clause is needed.* The cell that joins two lifts of one θ, and η for G-abs, are lifts at k = 1 of `inv` cells. Without the clause, LIFT gives inverses for them up to further lifts at every level, but no finite derivation of the mark.

*Check (2026-12-22, independent reviewer agent): CORRECT WITH FIXES, applied.*
- (a) is weakened to lifts at invertible θ, with the F1 transfer step and the coinduction principle named.
- Mono is made precise in (b), and (a)'s remark about SUB is dropped.
- A sentence on boundary conjugation is added for BREP and FULL.
- The derived formers (FREE, INIT, colimits, localisation) are moved under (LAM-inv).
- DESC is restricted to full μ, with partial μ left open.
- The componentwise reading is justified for Desc.
- The Agda claims for (SUB-cons) are qualified.

### 11.2 DESC at partial markings [(i) proved here relative to the oriented-straightening citations of DESC's soundness and the cell-match assumption; independently checked, fixes applied. (ii) settled, positive, same assumptions; adopted as (DESC-cc); not needed on C5⁺'s path]

*Revised 2026-12-22. BREP-β in the gluing needs DESC's marks at a partial marking inside a binder body (`kernel-soundness.md` §36.1; `archive/reviews/c5plus-brep-reduction-check-2026-12-22.md` item 1). An earlier prompt overclaimed an invertibility rule for descent over partially lax colimits. This section separates what holds from what does not follow.*

**(i) The filler of an invertible θ is inv, at every μ.** Let θ be invertible, and cocartesian as DESC_{k+1} requires, and let v be its filler, with R_μ v ≅ θ. By case (b) of Proposition 11.1, v is invertible once R_μ : Fib(S) → Desc^μ(Γ; γ) is a monomorphism. R_μ is one, by the semantics on which DESC's soundness already rests (`kernel-soundness.md` §2.1 and §22.2; the verified lax-straightening answer, round 2, Q3; Gepner–Heine 2608.02592, Def. 3.3.6, Thms 1.8.1–1.8.2, Cor. 1.8.4):
- **The equivalence.** Restriction to the pieces is an equivalence of (∞,ω)-categories Fib(S) ≃ Desc^μ_cc. Here Desc^μ_cc is the sub-(∞,ω)-category of descent data whose cells at every level are cocartesian: their components are cocartesian functors, and their comparison cells along the unmarked variables are invertible.
- **The inclusion.** R_μ is this equivalence followed by the inclusion Desc^μ_cc ⊂ Desc^μ. The inclusion is cut out by replete conditions on cells, so it is (−1)-truncated on every Map(D^ℓ, −), i.e. mono.

*Assumed, as for DESC's own soundness row:* the kernel's componentwise k-cells of Fib(S) and of Desc^μ are the higher cells of the cited mapping objects, oriented as μ prescribes. *Update 2026-12-22:* this is now proved in `desc-cell-match.md` (Theorem and §4; argument level, checked). *(An earlier draft argued monicity by "the first factor of a mono is mono", which is false for ∞-categories; the route above avoids it.)*

Case (b) needs neither θ⁻¹ nor any witness cell to be cocartesian. So the clause holds at every μ: **θ inv ⟹ v inv**. The componentwise reading of θ inv in Desc^μ is as above: the inclusion reflects invertibility, and Desc^μ is closed under inverses (§11.1).

**Its components.** Once v is inv, each of its components is inv. That includes its components on ℓ^♮, the unit, ε^♮ and the CF-hom data, which are the rule's "mates". This is the componentwise reading again. Syntactically it is (INV-fac) wherever a component is formed as a Gray cell with the inv factor v. If the kernel names a component by a separate head, that head needs the clause "v inv ⟹ component inv", which is sound by the same reading. That is to be checked against how the DESC heads are encoded.

**Route (B) needs only (i).** The induction of `reviews/c5plus-gluing-fourth-reading-2026-12-22.md` §3.1 proves two things:
- the vertex components of an inv t are in D;
- the transition cells of every t^J are in D, including fillers v of a θ that is cocartesian but not invertible.

For the second, the transition cell of v^J at an arrow of J is a DESC lift, by pointwise DESC (`kernel-soundness.md` §18.3), of the transition cell of θ^J. That cell is in D by the induction hypothesis, so (i) applies to it. (ii) is not used. *Assumed earlier:* the translation of the DESC filler heads realises their transitions as such lifts. §11.3 shows that t^J can be defined so: v^J's transition lifts the conjugate ϑ_τ of θ^J's transition, given the base-change comparison β in D (sketch, checked with fixes).

**(ii) Mates at a θ that is cocartesian but not invertible [settled 2026-12-22, positive, relative to the same citations and cell match; independently checked, `archive/reviews/desc-partial-marking-check-2026-12-22.md` §3; adopted as (DESC-cc), spec §9.2].** Is v then cocartesian, meaning its naturality cells at ℓ^♮ are inv? Yes, with the filler interpreted as follows.
- **The interpretation.** DESC_{k+1}'s side condition (at a partial μ) puts θ in Desc^μ_cc. Interpret the filler as v := E⁻¹(θ), with E : Fib(S) ≃ Desc^μ_cc the equivalence of (i). Then R_μ v ≅ θ, as the rule requires. The filler is a named head, so this choice is ours.
- **The mates.** v is a cell of Fib(S), read componentwise. Its component on ℓ^♮ is typed into the marked cotensor (spec §9.2), so its 1-cell components there are pseudo squares and its naturality cells at ℓ^♮ are inv. The same holds at every level of the CF-hom tower, by the all-degree reading of spec §9.2. Equivalently: a map of cocartesian fibrations over S preserves cocartesian lifts.
- **Scope.** At the full μ, DESC_{k+1} has no cocartesian side condition, and θ, v may be any maps over S. There the clause needs "θ cocartesian" as an extra premise, and without it the clause is false. v itself is not inv unless θ is (the reflection argument above).
- **Why the earlier worry did not apply.** The review checks the unmarked-arrow case directly. Conjugating θ's comparison c gives the inverse's comparison in the wrong direction, so c itself must be inv. It is, both as a component of θ and by the side condition. So "θ inv" in (i) must be read as including its comparison cells, as above.

Uses: not on C5⁺'s path. It does serve the surface conservativity argument (`reviews/r222-further-steps-check-2026-12-22.md` §4), which needs DESC's action on an inv cylinder of descent data. That case is (i), not (ii).

### 11.3 The DESC fillers' transitions in route (B) [sketch, 2026-12-22, T1M; independently checked, PASS WITH FIXES, fixes applied]

Route (B) assumed that, in the span translation t^J (`kernel-soundness.md` §32, DESC item), the transition cells of a filler v^J are DESC lifts (§11.2, "Assumed"). The assumption is not about an existing encoding. t^J is defined in `kernel-soundness.md`, and no Agda encodes it. So the question is whether t^J *can* be defined so that it holds. It can. This needs one comparison cell β, which glue's transitions also need, and one explicit premise clause.

**Setting.** S_r := colim^μ γ_r at each vertex r, with transition σ : S_r → S_{r′}, the translated colimit transition. σ* is the pullback used in Fib(S)^J. u^J and u′^J are k-cells of Fib(S^J), translated already. For k ≥ 1 their transitions are cylinders. For example, at k = 1 with u : E ⇒ F, ψ_u : u_r ; ψ_F ⇒ ψ_E ; σ*u_{r′}, where ψ_E, ψ_F are the transitions of the boundary. ψ_u need not be a DESC lift, since u may be a variable or any term. θ^J is an evidenced J-point of the cell type R_μ u → R_μ u′ in Desc^μ. Its transition cylinder θ_τ is in D.

**The base-change comparison β : σ*R_μ ≅ R_μ σ*.** Its ingredients:
- the colimit former's cocone cells σ ι^r ≅ ι^{r′} γ_τ;
- γ's transition cylinders, which are inv at the unmarked lax cocone cells by (B2);
- pullback pasting and transport along inv 2-cells, on every component of Desc (ℓ^♮, unit, ε^♮, the CF-hom tower, the comparisons).

β is inv semantically. For route (B) it must also be in D, i.e. derivably inv. The pulled-back fibration structure comes from the derived DESC-pb, so these marks must be derived. **This is a (B2) obligation shared with glue's transitions.** §32's glue item uses β without naming it; its phrase "DESC's restriction cells" means R_μ glue(e) ≅ e, which is a different cell.

**Definition.** At r, v_r := the DESC_{k+1} filler of θ_r. Its premise needs θ_r cocartesian at each vertex, so the translation carries θ's cocartesian witnesses vertexwise. These follow from (B2) when the witnesses are marks, which is the case under the premise clause below. The transition cylinder v_τ is the DESC_{k+2} filler, over S_r, of the cell ϑ_τ between the whiskered Gray-cylinder composites

  ϑ_τ : R_μ((v_r ⋆ ψ_{u_t}) ; ψ_{u′}) → R_μ(ψ_u ; (ψ_{u_s} ⋆ σ*v_{r′}))  (k = 1; ψ_{u_s}, ψ_{u_t} the boundary transitions; in general the corresponding whiskered composites),

oriented as θ_τ is. ϑ_τ is θ_τ conjugated by:
- the restriction cells ρ_r : R_μ v_r ≅ θ_r and ρ_{r′} of DESC_{k+1};
- the cells R_μ ψ_u ; β ≅ T(R_μ u^J), the transition of R_μ u^J. These hold by unwinding the translation of R_μ, not by induction;
- β, and its naturality cell at v_{r′}, inv by (INV-fac);
- the composition comparisons of R_μ and of σ*.

The two sides are parallel (k+1)-cells of Fib(S_r), so DESC_{k+2} applies.

**The second output.** ρ : R_μ v ≅ θ is translated too. Its transition ρ_τ is DESC_{k+2}'s restriction cell R_μ v_τ ≅ ϑ_τ, unwound, and it is inv.

**Side condition at a partial μ.** ϑ_τ must be cocartesian. θ_τ is in D. An inv cell is cocartesian when inv is read componentwise with its comparison cells (§11.2 (ii), review §1). Conjugation preserves cocartesian cells, because Desc^μ_cc is a sub-(∞,ω)-category that contains the invertible cells and is closed under composition and whiskering, and the whiskering cells are R_μ-images or inv. Syntactically, the kernel must accept "θ inv" (mark or evidence) as meeting the side condition. That is now stated in spec §9.2, DESC_{k+1}, and in §11.1's list of premises that accept evidence.

**In D.** Every conjugator is in D, given β ∈ D, and D is closed under conjugation (`reviews/c5plus-gluing-third-reading-2026-12-22.md` §2). So ϑ_τ ∈ D. By (LIFT-inv) at R_μ, §11.2 (i), applied at the evidenced premise ϑ_τ, v_τ is inv and v_τ ∈ D. Note that v^J's transition lifts the conjugate ϑ_τ, not θ_τ itself.

**Higher faces.** At a j-face of J (j ≥ 1, edges j = 1), the datum is the DESC_{k+1+j} filler (the vertex filler being DESC_{k+1}) of the corresponding cell of θ^J conjugated as above. For j ≥ 2 the conjugators also include coherence cells:
- β against composition of transitions, pasted with S^J's square cells;
- the coherence of the ρ's;
- the coherence of R_μ's composition comparisons.

These must be named uniformly and shown to be in D. This is unwritten, as is the same "one level up" step for glue and gp in §32.

**Strict stability.** t^J commutes strictly with substitution (`kernel-soundness.md` §32.1). This holds provided σ and σ* are exactly the translated colimit transition and the pullback of Fib(S)^J, and β and the composite comparisons are fixed uniformly as composites of named heads. Then the clause uses only named filler heads at translated arguments. §32.1's κ_v for DESC fillers follows the same scheme, and is inv by (LIFT-inv).

**What is left.**
- β ∈ D, and the coherence conjugators in D at j ≥ 2: (B2), shared with glue, owner "Prove the whole kernel sound".
- Adopting this clause in §32's DESC item, and correcting the "restriction cells" citation there: same owner.

## 12. Soundness in C, the inductive (∞,ω)-categories, without F1 [proved here, argument level, 2026-12-22, T1M; requested by "Prove the whole kernel sound", `kernel-soundness.md` §38]

The marked gluing presents the marked core in C (§38, Part I of the marked-gluing response). C is not coinductively complete, so F1 is not available. Marks are read as syntactic derivations, and the displayed side reads `inv` as plain invertibility in C. Three steps above used F1.

**(1) inv-intro (§5), without F1.** By induction, l : s ; t → 1_v and r : t ; s′ → 1_u are invertible. In any (∞,ω)-category, inductive or not, a cell with a left inverse and a right inverse whose cancellation cells are invertible is invertible. The two inverses agree up to invertible cells, s ≅ s ; t ; s′ ≅ s′, so t has a two-sided inverse with invertible witnesses. That is the definition of invertibility in C. No completeness is used: the evidence is finite, so the witnesses are already known to be invertible. Not only coinductively.

**(2) Prop. 11.1, without F1.** Replace its cases by the following.
- **(a′)** R induces an equivalence on the homs in question. An equivalence reflects invertible cells, because its inverse preserves them, and functors preserve invertible cells in C by definition. This covers BREP's Λ, i.e. (LAM-inv), where E is an equivalence on cells.
- **(b′)** R is an equivalence followed by the inclusion of a sub-(∞,ω)-category that is replete and closed under the inverses and cancellation witnesses of its cells that are invertible in the ambient. Then R v invertible gives an inverse and witnesses, which lie in the sub-object, so v is invertible there, and the equivalence reflects it. This covers:
  - FULL: the sub-object is selected by replete readings, and is full above the object level;
  - SUB: invertibility profiles contain the invertible cells and their witnesses;
  - DESC at every μ: Desc^μ_cc is closed under inverses (`archive/reviews/desc-partial-marking-check-2026-12-22.md` §1), and so is the repaired Desc^μ at marked entries (spec §9.2).

  The old (b) used F1 to factor R v through a collapse. (b′) does not.
- Case (a)'s coinduction step, a postfixed point of ORW's Φ, is not used in C.

**(3) Lemma T in C.** Lemma T ⇐ (invertible ⇒ a tower) holds in C: choose inverse data and repeat. Lemma T ⇒ (a tower ⇒ invertible) needs coinductive completeness, and it fails in C. So a clause is unsound in C exactly when it concludes `inv` from an infinite tower or a cyclic family. In the kernel these are:
- **(INV-clock).** Handled by the response's relative localisation.
- **Entailment certificates into Inv, and projections onto Inv-marked clause cells of a user scheme whose evidence is a cyclic certificate** (spec §3.9; `Schemes/EvidenceCert`'s fixE families). A cyclic family is a coinductive tower. Concluding `inv` from it is Lemma T ⇒. For example, a certificate of entailment ps ⊑ Inv, or a closure certificate whose recursion passes through an Inv-marked clause, yields only a tower in C. In C, read such conclusions as Inv-*tower* marks, i.e. as the scheme mark and not as the kernel judgment `inv`, or exclude them from the displayed side.

The following do not depend on Lemma T in C:
- the clause list of §3 (COH-inv, OP-inv, INV-fac, INV-obj, DES, DES-inv, PS-fac, OBJ-k);
- inv-intro with finite evidence, by (1), and `can`;
- (S-sub);
- the former clauses, via (a′) and (b′);
- Theorem 9.5 for user schemes. Their marks are towers by definition in any model, so they need no comparison with `inv`;
- B4-g and B4-inv, which use (DES) towers over generators only, i.e. Lemma T ⇐.

*Caveat (superseded by §12.4).* The proofs in §3 cite F1 and F2. §12.4 checks them clause by clause in C.

### 12.4 The clauses of §3 in C, one by one [argument level, 2026-12-22, T1M; independently checked, holds, corrections applied: `archive/reviews/marks-soundness-12-4-check-2026-12-22.md`]

**What §3 uses, and its form in C.** C is Loubaton's inductive, univalent (∞,ω)-categories with Campion's Gray tensor. In C, `t inv` reads: ⟦t⟧ is an invertible cell, inductively.
- **F1_C (invertible ⟹ factors through the collapse) [cited, confirmed: ORW §5 "Coinductive isomorphisms", an isomorphism of dimension n + 1 factors uniquely through ΣⁿD¹ → Σⁿ∗].** In C an n-cell is invertible iff it factors through σ_n = q_n : Dⁿ → Dⁿ⁻¹. This is univalence (completeness at every level) of Loubaton's model, for the walking *inductive* equivalence (ORW arXiv:2603.11005 §5 contrasts it with the coinductive ℰⁿ). What fails in C is only the step from a coinductive tower to invertibility (§12 (3)). §3 never takes that step: **every use of F1 in §3 is the direction "invertible ⟹ factors through q_k"**, which holds in C.
- **F2_C (closure, preservation, reflection by equivalences).** This follows from F1_C by the same proof as F2. Composites of collapsed cells are images of pastings of collapsed disks, which are degenerate by F3_C.
- **F3_C (Gray products of strict shapes are strict).** Campion's Cor. 3.5 (proved in `strict-equals-weak-steiner.md`, Corollary 7) is a statement about flagged (Rezk-incomplete) categories. The Rezk completion onto C is strong monoidal (Cor. 3.15, R = 0) and fixes strongly loop-free Steiner complexes, which are gaunt. So the statement holds in C.
- **F4_C (the exponential ideal; not the atom criterion F4, which §3 does not use in C).** Cat_{k−1} is an exponential ideal for the Gray homs of C, on both sides. It is used for (OBJ-k), at a gap and also to pass from C ∈ Cat_{k−1} to every 𝒱(W, C). *Cited, confirmed*, and proved in `gray-tensor-and-localisations.md` §4 since his proof has an error: Campion Cor. 3.15 with the constant multi-level ω on [k−1] and R = 0. An argument: W ⊗ σ_m is the localisation at the atoms w ⊗ τ_m (F4), each of dimension ≥ m ≥ k, and an object of Cat_{k−1} inverts them. Only the "only if" half, Lemma L, is unconditional.
- **The model in C.** For the C-side model and its head fillers, §38 (marked gluing, Part I) stands in for §1.1's X. That gives (H1)–(H2), the contractible fibres of ε_Δ, and condition (a).

**The clauses.**

| Clause | Uses | In C |
|---|---|---|
| Lemma 2.1, weak form | F1 (inv ⟹ factors through q_k), F3, F2 | **holds** with F1_C and F3_C |
| (INV-fac) | Lemma 2.1, F2 | holds |
| (INV-obj) | F2 at hom-dimension 0 | holds: a composite of equivalence 1-cells is one |
| (INV⇒PS) | Lemma 2.1 | holds. `ps` reading (A) is read with C's invertibility |
| (PS-fac) | reading (A), Lemma 2.1, F2 | holds |
| (OP-inv) | γ a functor; Steiner decomposition of T; F2 | holds. The decomposition is strict (F3_C) |
| (OP-ps) | F3, Lemma 2.1, (PS-fac), F2 | holds |
| (COH-inv) | the contractible fibre of ε_Δ, F2 | holds, given §38's model (the fibre is contractible in the model, independently of completeness) |
| (OBJ-k), no gap | the Cat_{k−1} reading | holds with F4_C, which gives the reading at every W. The datum reading: the cotensor datum's meaning (§4.3's box, `grpd-k-cotensor.md` §1) and F2; no SUB |
| (OBJ-k), at a gap | the exponential ideal | holds with F4_C (cited, confirmed) |
| (OBJ-seg) | (OBJ-k), Lemma 2.1 | holds, as (OBJ-k) does |
| (mark), (CST), (HEAD), (opq-mark) | condition (a) of C′ | hold, given §38's fillers |
| (DES), (DES-inv) | inverse data from F1 and F2 | **hold**. F1_C factors ⟦t⟧ through q_n, which gives an inverse and invertible witnesses. The inverse of an invertible cell is invertible |

**Result.** Every clause of §3 is sound in C, at argument level, relative to §38's construction of the C-side model. None of them uses Lemma T ⇒. The citations F1_C and F4_C are confirmed in the sources. So §12's caveat is discharged, and the `ps` row of C5⁺ (`reviews/kernel-soundness-39-1-39-4-check-2026-12-22.md` §4) may use §3 in C.
