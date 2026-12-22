# Check of `reversible-cylinder-extension` (S64(1a)): answered, withdrawn

2026-12-22, thread "Verify coherence for homwise Steiner diagrams". No earlier independent check was found. **Verdict: do not send.** All four questions follow from published results. The existence proof for disks is a short induction on Fujii–Hoshino–Maehara (FHM, arXiv:2406.13240v2), Theorem 3.2.12. Status: argued at paper level and not formalised. §1 uses only FHM. §§2–4 also use the r5 model structure and `limits-free-soundness.md` §9.1, and have the status of those results. Read independently, holds: `archive/reviews/reversible-cylinder-extension-second-reading-2026-12-22.md` (its wording points R1–R4 are applied here).

## 1. Disks: existence (Questions 1 and 4)

Let the invertible cylinder on ∂Dᵏ be given, and let u⁰ be the top cell at the 0-end. Let c and d be the invertible cylinder cells on the source and target faces of u. By the cylinder type formula of Benjamin–Markakis–Offord–Sarti–Vicary (arXiv:2501.11620, Fig. 11), the top cylinder cell has type

    ũ : A(u⁰) → B_k(u¹),   B_1(u) = x̃ ∗₀ u,   B_k(u) = c ∗_{k−1} B_{k−1}(u),

where A(u⁰) = (…(u⁰ ∗₀ d₁) ∗₁ …) ∗_{k−1} d is built from the given data, and B_{k−1} uses the lower source cylinder cells. For k = 2 it is A(α⁰) → f̃ ∗₁ (x̃ ∗₀ α¹).

**Lemma.** B_k, as a map from cells p¹ → q¹ (p¹, q¹ the 1-end faces) to cells A(p⁰) → B_{k−1}(q¹), is essentially ω-surjective and preserves invertible cells.

*Proof.* B_1 is whiskering by the invertible 1-cell x̃: FHM Theorem 3.2.12 and Remark 3.2.1. For k ≥ 2, B_{k−1} is a globular map on (k−1)-cells of the relevant hom, essentially ω-surjective by induction. By FHM Definition 3.1.1 so is its action on the hom from p¹ to q¹, which lands in cells B_{k−1}(p¹) → B_{k−1}(q¹). Next, c : A(p⁰) → B_{k−1}(p¹) is an invertible 1-cell of the iterated hom weak ω-category (FHM Remark 2.4.4), and there ∗_{k−1} is ∗₀ (Corollary 2.3.6), so whiskering by c is again covered by 3.2.12 and 3.2.1. Composites are covered by Lemma 3.1.5. ∎

Here FHM's ∗ is the standard pasting operation. It is CaTT's whiskering coherence under the equivalence of CaTT models with Batanin–Leinster weak ω-categories (Benjamin–Markakis–Sarti, arXiv:2405.00398, §7). A different bracketing of B_k changes ũ only by composition with an invertible coherence.

A(u⁰) is a cell A(p⁰) → B_{k−1}(q¹). So there are u¹ : p¹ → q¹ and an invertible cell between A(u⁰) and B_k(u¹). That invertible cell **is** ũ. The prompt said that FHM give the moved cell but not the coherent cylinder; this is the error. The lower cylinder cells are given, so the only cylinder cell to be found is the top one, and it is the witness in "essentially surjective".

## 2. General finite Δ₀ ⊆ Δ

Attach the variables of Δ outside Δ₀ one at a time. If the faces of a new variable are variables, use §1. If they are composite terms t, one needs an invertible cylinder t̃ on t over the cylinder already built, with the prescribed faces.

- The prompt takes these types from arXiv:2501.11620. That is a gap in its definition: the construction there requires every selected variable to have depth at most 1, so with all variables selected it does not cover contexts of dimension ≥ 2. The formula for disks (Fig. 11) is fine in every dimension.
- *Filling the gap.* Let Γ be the pasting context of the head of t, and Cyl(Γ) its cylinder with inverse data attached. The collapse p : Cyl(Γ) → Γ, sending cylinder cells to unit coherences, is a weak equivalence (`limits-free-soundness.md` §9.1, reviewed §10.5; it uses the model structure of `conjectures/answered/catt-models-unit-condition-r5-2026-11-20.md`). It sends A(t⁰) and B(t¹) to two unit-whiskerings of t, which are joined by an invertible coherence. Weak equivalences are essentially ω-surjective on homs and reflect invertible cells (FHM Proposition 3.1.7), so t̃ exists. For substituted t, use the cylinder on the arguments. §1 then applies with these faces, since its lemma uses only that c and d are invertible with the right boundary.

## 3. Uniqueness (Question 2)

Let (u¹, ũ) and (v¹, ṽ) be two extensions over ∂Dᵏ. Then ũ⁻¹ ∗ ṽ is an invertible cell B_k(u¹) → B_k(v¹). By the lemma it is, up to an invertible cell, B_k(w) for some w : u¹ → v¹. B_k reflects invertible cells: FHM Proposition 3.1.7 applies, its conditions (ii) and (iii) being unit and distributivity coherences of whiskering. So w is invertible, and ũ ∗ B_k(w) ∼ ṽ is the relative cylinder of cylinders.

In every dimension at once: Δ⁰ ∪ Cyl(Δ₀) → Cyl(Δ), with inverse data attached, is a cofibration. Both sides receive Δ⁰ by a weak equivalence (§9.1 for Δ, and its pushout form for Δ₀), so it is a trivial cofibration by two-out-of-three. Every object is fibrant, so an extension exists and any two are homotopic relative to Δ⁰ ∪ Cyl(Δ₀) (factor the fold map of Cyl(Δ) over the source as a cofibration followed by a trivial fibration; the second reading, R2, gives the steps). Reading that homotopy as an explicit cylinder of cylinders for general Δ needs §9.1's argument once more, which is not written out; nothing uses it. This also proves Question 1 a second time.

## 4. Uniformity (Question 3)

Apply Question 1 to X = the free model on Δ⁰ ∪ Cyl(Δ₀) with inverse data attached, and the tautological cylinder. The result is a map from Cyl(Δ) into that model, that is, a substitution. Composing with any map to X gives the extension in X. Each new cell u¹, ũ is one term and uses finitely many inverse data. The full coinductive inverse data of ũ is an infinite family of terms, so the substitution as a whole is infinite data.

## 5. Citations

| Statement in the prompt | Result |
|---|---|
| Lafont–Métayer–Worytkiewicz, Lemma 13 (§4.4): transport along parallel reversible cylinders | correct; the proof is the same induction, and FHM present 3.2.12 as the weak form of its whiskering lemma |
| FHM Theorem 3.2.12 | correct |
| "What it does not give is a coherent invertible cylinder" | **false** (§1) |
| Benjamin–Champin–Markakis (2602.16602v2), Proposition 5.4 and introduction | correct; the introduction names cylinders over contexts of *their* type theory (ICaTT) as missing for a model structure there |
| Benjamin–Markakis (2406.12127): closure of invertible cells under operations | correct |
| 2501.11620 gives the types of Cyl(Δ) for every Δ | **only for disks and at depth ≤ 1** (§2) |

## 6. What is left for S64(1a)

The transport lemma holds in any hom of a model of the lax core, since that hom is a weak ω-category. Owner of what follows: "Prove SUB's binder laws".

1. Have §1 read by a second person, then use it in Proposition H.
2. Marks: check that the kernel's rules mark ũ (and w) `inv`. The proof of 3.2.12 builds the witness from coherences, inverse data of c and closure under operations, so the operation, coherence and (DES) clauses should suffice. This has not been traced rule by rule.

## Second reading of §1 (2026-12-22, thread "Prove SUB's binder laws", independent reader): PASS WITH FIXES

The mathematics of §1 is right. The cylinder type formula matches arXiv:2501.11620 Fig. 11, including the direction A → B and the case k = 2. B₁ = x̃ ∗₀ (−) is FHM's X(x̃, y¹). In the (k−1)-fold iterated hom, c is an invertible 1-cell (FHM Remark 2.4.4) and c ∗_{k−1} (−) is X′(c, B_{k−1}(q¹)) (Corollary 2.3.6(2)), so Theorem 3.2.12 applies as stated and its dual is never needed. Lemma 3.1.5 needs only that c ∗ (−) preserves invertible cells (Remark 3.2.1). Lemma T in `groupoid-core.md` §2.2 is a separately written derivation that reduces to the hom at the 0-ends instead, and it was checked separately. Fixes:

1. Essential 0-surjectivity gives B_k(u¹) ∼ A(u⁰), that is, an invertible cell B_k(u¹) → A(u⁰). ũ is its inverse (FHM Corollary 2.4.9: ∼ is symmetric).
2. The witness step uses only essential 0-surjectivity of B_k. Essential ω-surjectivity is needed only to carry the induction.
3. **Comparison, used silently (open).** §1 works in Batanin–Leinster weak ω-categories, which are FHM's setting. Its uses (§4's free models, the lax core in §6, Proposition H, kernel `inv` marks) are in CaTT. These need four things:
   - CaTT models give Batanin–Leinster weak ω-categories;
   - CaTT homs are FHM's X(x, y);
   - the two notions of invertibility agree;
   - CaTT's composites agree with FHM's chosen ∗ up to ∼. If they agree only up to ∼, ũ has to be corrected by a coherence cell.

   Benjamin–Finster–Mimram identify CaTT models with Grothendieck–Maltsiniotis ω-categories. The link from those to Batanin–Leinster has not been checked here. The alternative is to check that FHM's proofs use only operations that CaTT has. Whether a model of the lax core is a full weak ω-category is a separate question.
4. §2 should say that B_{k−1} also uses the iterated lower cylinders ▲ʲc, which §2 builds over the cylinder it has already built. §3 needs B_k to *reflect* invertible cells, which §1 does not state. §3 argues this separately through Proposition 3.1.7, and that argument was not re-read here.
