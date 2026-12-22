# Second reading: the r6 counterexample, the derived BREP clauses, the chosen-cells table, and the r6 prompt (as of PR 1713)

*Thread "Check the DJ over L derivation", 2026-12-22. Argument level; nothing here is formalized. Read independently of the thread that wrote `notes/chosen-cells.md`.*

**Verdict.** (a) The §3 counterexample of `semistrict-surface-heads-r6-collapse-test-2026-12-22.md` is **correct**. (b) The derivations of (C1), (C2) at a general Φ, (C3) and (C4) are **correct, with three fixes** (F1–F3). Nothing downstream depends on the old chosen cells, but `binder-representability.md` step 5 still states them as clauses (F4). (c) The r6 prompt is **ready after two wording fixes** (F2, F5). Running the four README tests did not produce a collapse. I found no cheap lifting-presented signature that fails conservativity. Five attempts are listed in §4 with the property that blocks each one.

## 1. The r6 counterexample (§3 of the collapse test)

I re-derived it. The chosen naturality cell n_{g,c} : Λc ∘ g ≅ Λ(c ∘ g) and the derived one d_{g,c} differ by a coboundary of an automorphism ζ_W of the identity. The twisted reading satisfies every law that the old (C1) stated, because a coboundary cancels in each composite and identity law. ζ is natural in cells, so the higher clauses hold too. The model with Δ = (X, p, s : p ⇒ p inv), μΔ = S¹, and Φ_b one marked arrow is a valid instance. The ≈-equal pair θ₀ = 1_X, θ₁ = 1_X ; 1_X then gives two loops with different values. It is correct relative to the soundness of item 8, as the r5 twist was.

## 2. The derived clauses (spec §9.3 and `chosen-cells.md` §3.1–3.2)

**(C1).** The transfor (β_X(c) ∘ g) ; β_X(c ∘ g)⁻ˡ goes from the cone of Λc ∘ g to the cone of Λ(c ∘ g), and Λ on cells applies to it at every Δ. g is over Γ alone, so c ∘ g is over Γ, Δ, as the premise of (intro) requires. Coherence in g is the (F) argument one dimension up: the two cells Λc ∘ g ∘ g′ ⇒ Λ(c ∘ g ∘ g′), the paste and the direct one, are lifts of transfors that are joined by β's triangles, so their lifts are joined.

- **F1 (wording).** The transfor needs one more factor. Its source is the cone (π_X ∘ Λc) ∘ g, and the cone of Λc ∘ g is π_X ∘ (Λc ∘ g). They are componentwise rebracketings of each other (p_t ∘ Λc) ∘ g and p_t ∘ (Λc ∘ g), and higher components are whiskerings, so they are joined by `inv` coherences, which the formula should include. The same applies to the higher instances.

**(C3), (C4) from the lemma of §3.1.** Correct. Checked:
- the pointwise model on τ^{S¹} = τ ×_{τ×τ} τ exists for every positive Δ. A source S(X) is covariant, so it has the comparison S(A^{S¹}) → S(A)^{S¹}. A pure target preserves the pseudo cotensor, because limits commute with limits. The marks are pointwise;
- the computation of the join. A map into the pseudo pullback is (f, f′, p, q). The loop l is (h, h, 1, l), and the constant loop is (h, h, 1, 1). A cell (m₀, m₁) between them gives m₀ ≅ m₁ from the first square and l ≅ m₀ m₁⁻¹ from the second, so l ≅ 1. Both squares are cells of model morphisms, so the join is one too;
- **no circularity.** The lemma uses INIT-J2 at level 0 at τ^{S¹}. Level 0 uses (cone), (C2), η, and (C1) to make the η cells model-morphism cells (`binder-representability.md` step 5). It does not use (C3). (C1) is now derived from Λ on cells and β, which also do not use (C3). The higher levels Sᵏ use the free loop spaces, as in step 5, so the slice version is not needed.

**(C2) at a general Φ (§3.2).** The argument that the condition fixes u is correct. It uses that π_G has the left inverse L := Λ_Δ(Φ(rec_X)·−), and L respects whiskering by (C1).

- **F2 (a cell left out of the count).** "Is joined to" names a cell, w : u[G] ⇒ Φ(κ)·π_G. The kernel has no equations, so w is data. §3.2 fixes u given w, but it does not show that the *pair* (u, w) is unique. Two choices w, w′ over one u differ by an automorphism α of Φ(κ)·π_G, and nothing in §3.2 joins them. The pair is still unique, because α can be absorbed into u. L is also a right inverse: π_G ∘ L(c′) ≅ c′, by β at G followed by Φ(κ). So α ≅ ζ[G] for ζ := L(α) ▹ π_X, and (u ; ζ, w) is joined to (u, w ; α). The fix: name w in the spec and in the prompt, and add this paragraph to §3.2, with "two-sided inverse" in place of "left inverse".
- **F3 (given and derived).** At Φ ≠ X_i, both the spec and the prompt say that the other cone_h "are" the composites of u_σ⁻ˡ, Φ(cone^X_h) and u_τ. But the boxed rule (cone) of the prompt, and (BREP-cone) in the summary, still give cone_h for every strong h at every Φ. Taken literally, that is the failure mode the table lists as "a derived cell that is also given": a primitive cone_h at a variable h is not a substitution instance of u, so nothing joins it to the composite. Say so explicitly: at Φ ≠ X_i the rule gives only u (with w), and cone_h for other h is notation for the composite. At Φ = X_i, cone_h stays primitive for every h. It cannot be derived from cone_{rec_X}, since J2 for a general h itself uses cone_h, and the lemma of §3.1 fixes it.

**Downstream.**
- **F4.** `binder-representability.md` §2 step 5 still lists (C1)–(C4) as clauses. It also says (C3) "is needed when the loop-space argument is run in the slice over a fixed boundary". Both should now say "derived" and point to `chosen-cells.md` §3.1, with the non-circularity remark above. The boundary correction of step 1 uses (C1), and the derived (C1) applies there with g = S(L) ⊗ ∂_i.
- `kernel-soundness.md` row 8 and §140 treat (C1)–(C4) as cells to interpret. Soundness is unaffected, since derived cells are interpreted by their derivations. They do not need a change beyond the word "derived".
- Agda `Binder/BrepCoh`: `natW`, its compatibilities, and the (C3) cells are primitives. This is already in the ledger (S83) and `chosen-cells.md` §4, owned by the BREP encoding thread.

## 3. The "none needed" rows of `chosen-cells.md`

I checked each row whose verdict gives no triangle:
- **(DES).** (B) is right. A cell t⁻ˡ ⇒ t⁻ʳ is derived as the standard composite, and none may be given.
- **`C : ⋆^{≤n}`, (T-init), (O-pd).** Right. Two fillers of a pair above level n are themselves above level n, so fill joins them one level up. At n = −2, ctr ∘ ! and 1_C are joined by fill at generalised elements, which requires fill to be stated at an arbitrary domain W. It is stated that way in spec §9.1.
- **`grpd_k`, (SUB-lift), (SUB-cons), (FULL-*), (DESC_{k+1}).** (F) is right. In each case the join E_{v′}⁻ˡ E_v is `inv`, and each of these rules accepts `inv` premises. See F5 for why that matters.
- **(CF-hom) at the generic pair.** Right. Pulled-back cartesian data are constructed from the generic ones by the pullback's lifting rule, so they are not a second choice.
- **§3.5, proof-relevant schemes.** Right, and not a conservativity risk by itself: congruence on the evidence argument is ordinary head congruence, so it falls under (e).

## 4. Fresh test of the r6 prompt (as of PR 1713)

**README test 1 (collapse).** No collapse. ∅ has no point: X := ⊤ is still a model of every admissible Δ. The new (C2_Φ) holds in the intended model, because there u and w are the comparisons of the limit at G. Nothing makes an arbitrary arrow invertible.

**Test 2 (each rule against the spec).** The BREP text matches spec §9.3 after PR 1713, apart from F2 and F3. The pseudo cotensor, the (CF-hom) generic pair, and DESC match the summary.

**Test 3 (two presentations of one colimit).** D² as μΔ for the walking 2-cell and as a quotient of J ⊗ D¹ are not ≈-related. The prompt asks for no identification between them, so there is nothing to compare.

**Test 4 (chosen comparisons and triangles).** The new (b) is a derivability condition, which is the right test (`chosen-cells.md` §1, question 2). One gap in its justification:
- **F5.** (b) says that for a lifting rule, uniqueness "follows from its instance one dimension up". That needs the rule's admissible class to contain the `inv` cell E_{v′}⁻ˡ E_v. Every rule of 𝒦 does. But (a) lets a lifting rule restrict to "a stated class of admissible cells", so the sentence is false for a class that excludes `inv` cells. Add to (a): "the admissible class contains every `inv` cell between admissible ends."

**Q1: looking for a cheap counterexample.** None found. The attempts, and what blocks each:
1. *A head that gives a free `inv` automorphism z_x of 1_x for each object.* The identity family satisfies the same rules and is not joined to it, so (b) fails.
2. *A lifting rule with a syntactic admissible class* (for example, sources that are literally 1_x). In T one transports θ along the unitor first. Whether the outputs transport is the main question again, so this gives no shortcut.
3. *A lifting rule whose admissible class excludes `inv` cells.* (b) as stated, uniqueness that is derivable, then fails. So this is not a counterexample either, only the false justification of F5.
4. *Mark rules on written forms.* FULL and SUB match every bracketing and skip identity last factors. D₀ relates (a ;ₖ b) ▹ ι to (a ▹ ι) ;ₖ (b ▹ ι), and both are `inv`: the first by (SUB-mark) and the second by (COH-inv). Q3 already covers the remaining cases.
5. *Changes of the diagram context Θ.* Cone(Θ; c) and Cone(Θ′; c) for Θ ≈ Θ′ use different chosen terms Π, so they are not ≈. A map ∀Δ.(Θ, θ) → ∀Δ.(Θ′, θ′) in T needs BREP's action at a change of Θ. That is exactly the gap that item 6 lists as not established, and that Q2 asks about. It is the most likely place for Q2 to fail. It is not cheap.

**Standard 11.** Q1 is the general statement and Q2 is its instance. The questions are not incremental.

## 5. Fixes, by owner

| Fix | Where | Owner |
|---|---|---|
| F1 add the rebracketing coherence to the (C1) transfor | spec §9.3, prompt §2 | "Check the strict inner interchange proof" (author of `chosen-cells.md`) |
| F2 name w; the pair (u, w) is unique because L is a two-sided inverse | `chosen-cells.md` §3.2, spec §9.3, kernel summary, prompt | same |
| F3 at Φ ≠ X_i, (cone) is given only at rec_X | prompt's boxed rule, kernel summary (BREP-cone) | same |
| F4 mark (C1)–(C4) derived in step 5 | `binder-representability.md` §2 | same |
| F5 admissible classes contain `inv` cells | prompt Q1(a) | same |
