# Further reading: extension of invertible cylinders (S64(1a))

2026-12-22, thread "Check the DJ over L derivation". This is an independent reading of all of `reviews/reversible-cylinder-extension-2026-12-22.md` (PR 1401, "the first reading" below), including §§2–4 and the form Proposition H uses. The reading of §1 by "Prove SUB's binder laws", recorded in that review, was done separately; this one agrees with it. §3 below is the re-read of the reflection argument that the earlier reading left open. I checked the cited statements against the papers: Fujii–Hoshino–Maehara arXiv:2406.13240v2 (FHM) and Benjamin–Markakis–Offord–Sarti–Vicary arXiv:2501.11620 (BMOSV).

**Verdict: the proof holds, and the retired prompt is not needed.** The disk case (§1 of the first reading) uses only FHM. The general case, uniqueness and uniformity (§§2–4) also use the r5 model structure and `limits-free-soundness.md` §9.1, so they have the status of those two results. One problem is outside the proof. Proposition H (`groupoid-core.md` §2) does not yet supply its input in the form the lemma takes: it gives two face cylinders, not one cylinder on ∂Dᵏ (I1 below). The owner is "Prove SUB's binder laws".

## 1. Citations, checked in the papers

| Use in the first reading | What the paper says | Verdict |
|---|---|---|
| FHM Thm 3.2.12 | X weak ω-category, u : x → y invertible 1-cell; X(u, z) = u ∗₀ (−) : X(y, z) → X(x, z) is essentially ω-surjective | exact. B₁ = X(x̃, y¹) has this form. |
| FHM Rem 3.2.1 | X(u, z) preserves invertible cells, for any 1-cell u | exact. Lemma 3.1.5 needs it for the composite. |
| FHM Def 3.1.1 | ess. (n+1)-surjective = ess. 0-surjective and ess. n-surjective on every hom; ω = all n | exact. The induced map on homs is ess. ω-surjective. |
| FHM Lemma 3.1.5 | f, g ess. n-surjective and g preserves invertibles ⇒ gf ess. n-surjective | exact |
| FHM Prop 3.1.7 | (i) ess. ω-surjective, (ii) units and (iii) binary composites preserved up to invertible cells ⇒ f reflects invertibles. This holds for globular maps, not only strict ones. | exact. FHM apply it to whiskering maps themselves (proof of Thm 3.2.12, X(u, y)). |
| FHM Cor 2.3.6, Rem 2.4.4 | composites and identities of the hom X(x, y) are those of X shifted by one; an n-cell is invertible iff it is invertible as an (n−1)-cell of the hom | exact. This is what allows applying 3.2.12 inside X(x⁰, y¹). |
| BMOSV | the construction t ↑ X requires every selected variable to have depth ≤ 1 (§1, conditions on X; §4 "depth_X Γ ≤ d") | the first reading is right that this does not cover Cyl(Δ) with all variables selected |

R1 (wording). FHM's u ∗₀ (−) is the *standard pasting operation*. Its instruction is defined recursively by the contraction, sp(k) = κ(⟨sp(k′), sp(k′)⟩, k), so its boundary is the standard operations one dimension down (FHM Def 2.3.3–2.3.4). CaTT's whiskering coherence on D¹ ∨₀ Dⁿ is defined by the same recursion. Models of CaTT are equivalent to Batanin–Leinster weak ω-categories (Benjamin–Markakis–Sarti, arXiv:2405.00398, §7, as cited in `conjectures/answered/catt-models-unit-condition-r5-2026-11-20.md`, Known (I)), and under that equivalence `coh` corresponds to the contraction. I did not reread that section of their paper. Granting it, CaTT's whiskering is FHM's whiskering, and ∗ₖ₋₁ in X is ∗₀ in the iterated hom. The first reading uses this without saying so. One sentence should be added. If BMOSV's bracketing of B_k differs from c ∗ₖ₋₁ B_{k−1}(−), compose ũ with the invertible coherence between the two brackettings. Only the top cell is new, so nothing else changes.

## 2. The k-fold step (first reading §1): holds

I re-derived it at k = 2. Write α : f ⇒ g, so A(α⁰) : f⁰ ∗ ỹ ⇒ x̃ ∗ g¹ and B₂(α¹) = f̃ ∗₁ (x̃ ∗₀ α¹). B₂ is the composite of two maps:

- B₁ on the hom (f¹, g¹), which is ess. ω-surjective by 3.2.12 and Def 3.1.1;
- X′(f̃, x̃ ∗ g¹) with X′ = X(x⁰, y¹), which is ess. ω-surjective by 3.2.12 in X′ (Cor 2.3.6) and preserves invertibles (Rem 3.2.1).

Lemma 3.1.5 gives B₂ ess. ω-surjective. Ess. 0-surjectivity of B₂, applied to the 0-cell A(α⁰) of the hom, gives α¹ : f¹ ⇒ g¹ and an invertible cell A(α⁰) ∼ B₂(α¹). That cell is the cylinder cell α̃. The induction for k ≥ 3 is the same: take the hom of B_{k−1}, then whisker by the next lower cylinder cell c.

So the step does give the coherent cylinder, and not only its boundary. All lower cylinder cells are input, and the witness of ∼ is coinductively invertible, so it has an ℰ-labelling. **The retired prompt's sentence "What it does not give is a coherent invertible cylinder" is false.**

## 3. Uniqueness and uniformity (first reading §§3–4): hold, with two notes

- *Disk uniqueness.* B_k satisfies Prop 3.1.7 (i)–(iii), where (ii) and (iii) are unit and distributivity coherences of whiskering. So B_k reflects invertibles, and w : u¹ → v¹ is invertible. Correct.
- R2. *"The space of extensions is contractible"* has no meaning in r5, which is not a simplicial model category. What the argument proves is uniqueness up to homotopy relative to the source, and the proof is short. Let i : A → B be the trivial cofibration Δ⁰ ∪ Cyl(Δ₀) → Cyl(Δ), and h₀, h₁ two lifts. Factor the fold map B ⊔_A B → B as a cofibration B ⊔_A B → C followed by a trivial fibration. The inclusion B → B ⊔_A B is a pushout of i, so it is a trivial cofibration. By two-out-of-three, B ⊔_A B → C is a trivial cofibration, so h₀ ⊔ h₁ extends over C. To read the result as "a relative cylinder of cylinders", take C to be the explicit relative cylinder of Cyl(Δ) rel A. The proof that it is a good relative cylinder object is §9.1's attachment argument, run once more. This should be written out.
- R3. *Uniformity* produces a map into Free(Δ⁰ ∪ Cyl(Δ₀)), and Cyl includes the ℰ-towers. That is an infinite computad (`limits-free-soundness.md` §10.5 point 1). Each cell of the extension is one finite term using finitely many inverse data, as the first reading says. The substitution as a whole is infinite data, because ũ's own ℰ-tower is part of it.
- R4. *Dependency.* §2 (composite faces) and the two-out-of-three proofs of Questions 1 and 2 use the r5 model structure (`conjectures/answered/catt-models-unit-condition-r5-2026-11-20.md`). They also use §9.1's i₀ ∈ W, which was reviewed in §10.5 and passed. The disk case uses only FHM. The first reading should label the two parts separately. Benjamin–Champin–Markakis call reversible cylinders the missing ingredient for a model structure. That is not in tension with this proof: r5 builds its model structure from FHM's walking equivalences ℰⁿ⁺¹ rather than from cylinders over contexts.
- *Composite faces (§2).* Checked. Γ is a pasting context, so T-c holds there (§10.5 point 2: "pass for CaTT contexts"), and the collapse exists. p ∘ i₀ = id, so p ∈ W. The images of A(c⁰) and B(c¹) are parallel and full in Γ, so a coherence joins them. Ess. surjectivity of p on that hom and Prop 3.1.7 then give an invertible c̃. The recursion on term structure for substituted terms is structural.

## 4. The form S64(1a) needs: one gap, in the consumer

Proposition H (`groupoid-core.md` §2, "Boundary") applies (SUB-cons) separately at the source W ⊗ ⟦Dᵏ⁻¹⟧ to each of the two faces of ⟨β̂⟩. It then transports along the resulting cells, each read back as a cylinder on Dᵏ⁻¹.

**I1 (substantive; owner "Prove SUB's binder laws").** The lemma needs one invertible cylinder on ∂Dᵏ. The two face cylinders e_s and e_t restrict to ∂Dᵏ⁻¹ independently. Take k = 2: the source face gives end cells x̃_σ, ỹ_σ and the target face gives x̃_τ, ỹ_τ, and (SUB-cons) has no rule that makes these equal. Both restrictions lift the same cells of ε, but SUB has no uniqueness rule, so they agree only up to invertible cells. The data is therefore a cylinder on ∂Dᵏ only up to a cylinder of cylinders on ∂Dᵏ⁻¹. Two repairs, both available from the proof checked here:

(a) Build the boundary cylinder skeleton by skeleton. Lift ε restricted to each face, keeping the lifts already made on its boundary, by applying the extension (Question 1, general Δ₀ ⊆ Δ) to the lifted lower cylinder. A lift with both ends fixed then needs the fixed-ends form of (SUB-cons) (ends prescribed, ι ▹ ē ≅ e relative to them). This is (SUB-cons) together with transport along a cylinder of cylinders, so it costs one more application of the general extension.

(b) Use (SUB-cons) at the source W ⊗ ⟦∂Dᵏ⟧, if the sphere is a kernel object.

Either way, Proposition H's "transporting ⟨β̂⟩ along them" must name the assembled cylinder.

**I2 (dependency).** For k ≥ 2, reading an invertible 1-cell of 𝒦(W ⊗ Dᵏ⁻¹, Sub) back as an invertible cylinder uses Lemma L, which is at sketch level (an invertible cell of a lax hom has invertible components). It also uses the time-slot reading at level 1. The Gray orientation gives cylinder cells x̃ ∗ f¹ → f⁰ ∗ ỹ, the reverse of the first reading's type. That is harmless, because the cells are invertible, but Proposition H should say that it inverts them.

**I3 (as in the first reading §6.2).** The kernel must mark ũ and w `inv`. This has not been traced rule by rule.

The transport lemma itself applies in 𝒦(W, Sub), because that hom is a weak ω-category (second reading of the transport lemma, S1). Apart from I1–I3, it is in the form S64(1a) needs.

## 5. Not rechecked

Lafont–Métayer–Worytkiewicz Lemma 13 and Benjamin–Champin–Markakis Proposition 5.4 are context only. No step depends on them.
