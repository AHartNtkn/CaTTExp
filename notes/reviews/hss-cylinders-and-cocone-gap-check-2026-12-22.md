# Check of the cylinder route (Theorem P, Lemma F, Proposition T) and of the G1 counterexample (ledger S66(c))

*Thread "Build comparison cells for closed binders", 2026-12-22. Notes checked:*
- *`reviews/hss-quotient-cylinders-2026-12-22.md` §§3–5.1 (PRs 2326, 2333);*
- *`reviews/desc-cocone-route-check-2026-12-22.md` §4 (PR 2343).*

*Argument level, by hand. Lemma F was read first, as asked.*

## Verdict

1. **Lemma F holds, given one definition the note leaves implicit (F-a below).** The proof works because of two facts. First, clause (ii) is in instance form, and strict interchange is excluded. Second, each factor's trivialisation is chosen over that factor's own pasting scheme *before* its arguments are substituted. Together these exclude the self-braiding ℓ of the scalar case.
2. **Theorem P holds, given (E).** Step 1 is C1′, and step 2 is F8 with C1′. The version with γ is the hom formula of the cartesian collage. That formula is cited (Loubaton), and its in-house proof is still open (F10g), so it should be listed as an input next to (E).
3. **Proposition T holds in the models, with one citation to add** for step 3 (P-3 below).
4. **The counterexample of the cocone check §4 is correct.** G1's contractibility fails at a non-generic γ. So (G) for Cone and Tr_n is settled only at generic γ, as that note says.
5. **For the surface:** a user can write that diagram. But the only loops the surface produces are λ = p_κ ; q⁻¹. By Theorem P and Lemma F these reduce to loops of word conversions of γ(w) in Δ, which follow-up §3.1 makes null. The non-null loops of the example come from Eckmann–Hilton moves, and ≈ does not contain those. So **no pair of kernel terms that the surface identifies is known to differ, in any model.** What is open is a *kernel* cell, either §5.2's cylinder h or a kernel form of (T). It is not a semantic gap.

## 1. Lemma F (`hss-quotient-cylinders` §4 step 4)

**(F-a) The invariant.** "The ordered list of top-dimensional factors that are not ≈ 1" must be read in D₀-normal form. That is: lower-dimensional whiskers are pushed into composites, at every dimension, and then the factors that are ≈ 1 are dropped. The table in §5 says "inside whiskers too", but the definition should be in the lemma. With it, each generator preserves the list in every congruence position:
- (A) rebrackets, so the order is kept.
- (U) removes identity factors, which are not on the list.
- (D₀) is the identity on the normal form. α and β keep their order (`conservativity-reduction.md` §11, line "(D₀) distributes lower-dimensional whiskers only").
- (ii) in instance form, coh_{Δ, w→w′}[σ] ≈ 1 with w ≈ w′ in Δ, removes a factor that is ≈ 1, which is not on the list.
- A step inside the arguments of a factor changes only those arguments.
- "Is ≈ 1" is a property of the ≈-class, so it does not change along a conversion of the factor.

Strict interchange is not in ≈ (`conservativity-reduction.md` §7, (S)), so nothing reorders factors. **Holds.** The normal form under D₀ is unique, by orienting D₀ and (A). Say so in one line.

**(F-b) Factor-by-factor trivialisation.** Under (C), the factors of P(w) are Φ's, interchangers I(p, θ) or I(Φ, θ), and cells ≈ 1. At p = 1, I(1, θ) is not ≈ 1, which is the instance form again. But it is a coherence instance coh_Δ[σ] with σ sending p's summand to an identity. By the collapse lemma it is joined to a coherence over Δ with that summand removed. That Δ is a disk, so it is pasting, and the trivialisation is unique there. It is then substituted.
- The point that matters: the trivialisation is taken **at the scheme**, with θ generic, and is substituted afterwards.
- Two trivialisations of the same factor therefore differ by a loop in a pasting context, which is null. They never differ by a loop that appears only after substitution, such as ℓ when θ's boundary is an identity in a looped index. This is exactly "depends only on head and arguments".

**Holds.**

**(F-c) Carrying the trivialisation along an argument step.** This is the naturality of the coherence instance in its arguments, along the decorated comparison of that step. Its coherence square lives over the Gray cylinder of the factor's scheme. That is a decorated comparison too, so the square is filled by follow-up §3.1. It is not filled by HSS, and HSS would not apply there, because the Gray cylinder is not pasting. **Holds, by that citation.** Point to §3.1 at this step, not only for the final loop.

**(F-d)** r(q) = u_{w′}⁻¹ ; K ; u_w with K a word conversion of γ(w). This follows from (a)–(c). **Holds.**

## 2. Theorem P and the version with γ (§3)

- *Step 1.* S(Dᵏ) is Dᵏ ⊗ D¹ with the mixed cells v ⊗ e inverted for dim v ≥ 1. The cells x ⊗ e at 0-cells x are not mixed. So S(Dᵏ) ≃ Dᵏ × D¹ is C1′ (spec ch. 8, item 2) directly. The corepresentability argument is a second proof of the same fact.
- *Step 2.* – × D¹ preserves colimits by F8 (spec ch. 9, §9.6 row). ⊗ preserves colimits in each variable, and localisation commutes with colimits. That these colimits are the *raw* algebra's cell attachments is (E), as the note says.
- *Step 3.* Right.
- *The version with γ.* W = (Γ × D¹) ⊔_{Γ×{1}} Δ is the cartesian collage of γ. The formula W((x, 0), z) ≃ Δ(γ x, z) is the collage's hom formula: Loubaton Ex. 4.2.3.12 at citation level, and in house the open part of F10g (`dj-over-l.md` §14). §5's table should list it next to (E).
- *The direct proof over pasting indices* (Lemma G, and νT has only identity invertible cells) is right as a check. The script confirms the chain-level facts. It does not confirm the localisation, as the note says.

## 3. §4, (G) for the cylinder shape

Steps 1–5 are right, given Theorem P and Lemma F.
- In step 3, r(p_κ) is κ conjugated by the u's. This is one (CYL-ind) along κ, since both sides agree at κ = 1. It needs u_w to be natural in w along index steps. That holds because u_w is assembled from scheme-level trivialisations, as in F-b.
- Step 5 needs index steps of Γ to be sent by γ to word conversions of Δ. That holds, because γ is a substitution and ≈ is closed under substitution.

## 4. Proposition T (§5.1)

- *Steps 1 and 2* are right in the models.
- **P-3.** Step 3 takes E over G = B ⊗ I to be the collage of an action B × E₀ → E₁. That needs straightening over a Gray-cylinder base, with the *cartesian* enrichment: 2-cells of Cat are natural transformations for ×. That is Gepner–Heine's form for cocartesian fibrations, the cartesian-enriched lax colimit of `dj-over-l.md` §14. With the Gray enrichment the action would be a map out of B ⊗ E₀, and step 1 would not apply. Cite Gepner–Heine here. With that citation the step holds.

## 5. The counterexample to G1 at a non-generic γ (cocone check §4)

The setup: Δ = (x, a) with a a 3-cell on 1_{1_x}, Γ = D³, and γ(w) = a ∗ a.
- The 3-cells on 1_{1_x} in the free algebra form an E₃-monoidal (∞, ω)-category, freely generated by one object.
- Its core component at a ⊗ a is Conf₂(ℝ³)/Σ₂ ≃ ℝP². Its π₁ is ℤ/2, given by the braiding, and its π₂ is ℤ.
- By the free-extension description (§4.1 there), the cone cells over the fixed t = a ∗ a that are equivalent to P(w) form Ω_{a∗a} of that space. So the loops at P(w) with fixed type are Ω² of it, and their π₀ is π₂(ℝP²) = ℤ.

**So the counterexample is correct.** Two caveats:
- the raw algebra of Δ must have this homotopy type, which is (E) again;
- the description of cone cells is expected, not proved (G1_γ).

**Consequence.** G1 removes the reduction only at generic γ. Row 7 of `conservativity-reduction.md` §11 and the claim for Cone and Tr_n must say "generic γ". I agree with the cocone check.

## 6. What the example means for the surface

**Can a user write the diagram?** Yes. Δ is an ordinary context with a 3-cell on an iterated identity, and γ : D³ → Δ is a substitution. A cone, a cocone or a descent datum over this γ is a well-formed surface term.

**Do two terms that the surface identifies then differ?** No such pair is known.
- The surface identifies by ≈, and a mixed loop it produces has the form λ = p_κ ; q⁻¹, with κ a chain of index steps and q a word conversion.
- The non-null loops of §5 are of a different kind. Their π₂ class comes from Eckmann–Hilton moves of a past a, which use interchange. ≈ excludes interchange, so no word conversion realises them. If one did, follow-up §3.1 would fail at Δ. §3.1 is stated over every finite pure context, scalars included.
- Under r, λ becomes a loop of word conversions of γ(w) in Δ: by Theorem P for the cylinder form, and by F-a to F-d. That loop is null.
- So in every model where Theorem P and Proposition T hold, the identifications are coherent at this γ and at every γ.

**What is open is a kernel cell.** Conservativity needs the joining cell in the kernel. In the cylinder form that cell is Theorem P, with (E) and the collage formula. In the spec's pullback form it needs either §5.2's cylinder h or a kernel form of (T). Until one of them is written, the surface's coherence at a non-generic γ is argued in the models and not derived.

**Cones and Tr_n at an arbitrary γ.** Lemma F is about factors, not about the shape, so it transfers to cones unchanged. The cone version also needs (G1_γ), the cone analogue of Theorem P's "W's hom from x is Δ's hom from γ(x)". With (G1_γ) and Lemma F, (Track) is not needed: r(q) is already a word conversion, by F-d. That is a shorter route than §4.1's (Track), and the author may want to take it.

## 7. Items

| Item | Owner |
|---|---|
| F-a's definition in the statement of Lemma F; F-c's citation of §3.1 at the square; P-3's citation | the author ("Verify coherence for homwise Steiner diagrams") |
| List the collage hom formula as an input, next to (E) | the author |
| "generic γ" in row 7 of §11, and for Cone and Tr_n | the author, with "Settle what the surface may identify" |
| The kernel cell: §5.2's h, or a kernel (T), for every γ; (G1_γ) for cones | the author (already listed) |
