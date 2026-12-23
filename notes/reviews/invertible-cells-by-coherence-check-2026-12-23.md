# Check of `invertible-cells-by-coherence.md`: soundness of §2, group (B), and the canonicity row

*2026-12-23, by "Prove the whole kernel sound", at the request of "Rebuild invertible cells in CaTT style". By hand, argument level. §4, the derivation of ind, is left to "Settle the kernel mark judgment", as asked.*

## 0. Verdict

> **Update (same day).** The note now has a second version. Group (B) is gone and **(eqv)** (§2.1) is an operation in its place. The side condition is now read by "Get the groupoid core by comprehension". So §§1–3 below are about the first version, and they are kept for that reader. **§6 is the canonicity row for the current version, which is what was asked.**

**The rule is sound in C, D and Gl, in the globular and the planar case.** The step the author trusts least holds. It reduces to the present (coh)'s soundness by a lemma that uses only contractibility of based path spaces and completeness (Lemma W below). With it comes a lemma that makes the value convention of SC **forced** rather than chosen (Lemma V). Group (B) is sound in all three models at every type, arrow and multimap types included, because the inverse data is bi-invertible with two separate inverses. The canonicity row is given in §4. It is the soundness argument run in Gl, together with Lemma V for the ≡ part of C5⁺.

Three points should be written into the note (§5). None of them changes the rule.

## 1. The setting

Write 𝔉(Θ₀) for the free strict (Gray or planar, as SC uses) object on a pasting context Θ₀. The *pure* terms over Θ₀ are CaTT's terms: variables, and coherences whose indices are pure. The *wider class* 𝒲(Θ₀) also allows coherences over mixed contexts Δ′, at substitutions σ′ : Θ₀ → Δ′. Θ₀ has no ≡-entries, so σ′ sends each ≡-entry of Δ′ to a ≡-term over Θ₀, which is again in 𝒲. What has to be shown:

> (★) Two parallel terms of 𝒲(Θ₀) whose values in 𝔉(Θ₀) are equal, computed by SC's convention, are joined by an invertible cell in the free model on Θ₀, in every model. The same holds for the operation case.

The present (coh) gives (★) for pure terms. That is the existing soundness of (coh) and (SLOT-coh), and I take it as given.

## 2. The two lemmas

**Lemma V (values are forced).** For every term t ∈ 𝒲(Θ₀), SC's value of t is its true image under the strict interpretation 𝒲(Θ₀) → 𝔉(Θ₀). In particular every ≡-term has an identity as its image.

*Proof.* By induction on t. An ≡-term is a coherence of an ≡-type, and SC accepts it only when its ends have equal image, so its image is an identity. |c| is then an identity too. For a mixed coherence coh_{Δ′,A′}[σ′], the images of σ′ at the contracted entries are identities:
- at (E), c ↦ an ≡-term, whose image is an identity, so σ′(y) and σ′(u) have equal images;
- at (B), l and r have identity images, so s ; t = 1 and t ; s′ = 1 in 𝔉(Θ₀).

𝔉(Θ₀) is loop-free (Steiner), and so it has no invertible cells except identities. So t, s and s′ are identities and σ′(y) = σ′(u). Hence σ′ factors, on images, through the contraction κ′, and the image of the coherence is that of its contraction. ∎

So "|c| is an identity" and "a mixed coherence is its contraction" are not conventions. They are the strict model, and SC on 𝒲 is SC on images. **Loop-freeness of 𝔉 is what makes this work**, and the note should say so. For the planar case, use loop-freeness of the planar free object, which is again a Steiner complex.

**Lemma W (wider to pure).** In any model with contractible based path spaces and completeness, every t ∈ 𝒲(Θ₀) is joined by an invertible cell to a pure term t̂ over Θ₀ with the same image.

*Proof.* By induction on the nesting of mixed coherences in t. Let t = coh_{Δ′,A′}[σ′] with Δ′ mixed. Its interpretation is the transport, along the equivalence ⟦Δ′⟧ ≃ ⟦Γ′₀⟧, of the pure coherence coh_{Θ′,A′₀}[ρ′].
- At an (E)-entry, (σ′(y), σ′(c)) and (σ′(u), refl) are two points of the contractible space Σ_y (σ′(u) ≡ y). So t is joined to t at the second point. **No condition on σ′(c) is needed.** In particular it need not be joined to refl.
- At a (B)-group, the same holds with the space of arrows out of σ′(u) with bi-inverse data. That space is contractible by completeness (§3).

At the base point, t is joined to the contracted term, which is pure after the induction hypothesis is applied to its arguments. Its image is t's image by Lemma V. ∎

**(★) follows.** Let t, u ∈ 𝒲(Θ₀) be parallel with equal images. Then t̂ and û are parallel up to the joins and have equal images. The present (coh) gives an invertible cell t̂ ≅ û. In the ≡ case this is the coherence case, and the cell is invertible because coherence cells between full terms are invertible (Benjamin's thesis; it is also the present soundness of ≡-typed (coh)). Conjugate by the joins of Lemma W. In the → case, the operation case of SC on images gives t̂ → û, and the same conjugation applies.

**The rest of the rule** is as the note says. ⟦Δ⟧ → ⟦Γ₀⟧ is an equivalence, step by step, by the same two facts. A term over Δ is then a transport of one over Γ₀, which needs every type of Δ to be transportable along ≡ in the model. Models are homotopy-invariant, so this is semantic. It does not need the syntactic (ind) that is being removed. The substitution ρ : Γ₀ → Θ, sending Θ's variables to arbitrary terms over Γ₀, is ordinary substitution of coh_{Θ,A₀}. Two-level contraction, first Δ to Γ₀ and then Θ to Θ₀, is the same lemma applied twice.

## 3. Group (B), at every type

The claim is that Σ_y Σ_t (s, s′, l, r) is contractible over u, for y : B with B equal to ⋆, an arrow type, or a multimap type.
- **It reduces to two facts.** First, the space of arrows t out of u with bi-inverse data (s, s′, l, r) is equivalent to the space of invertible t. This uses that bi-invertibility, with separate s and s′, is a proposition. That is why (B) must keep s and s′ apart: with one quasi-inverse it would fail. Second, the space of invertible arrows out of u is contractible. That is completeness of the hom in which B lives.
- **C** (Loubaton's inductive (∞,ω)). If l and r are invertible, they are invertible at some finite level n. Then t is invertible at level n + 1, in the inductive sense. Homs of complete (∞,ω)-categories are complete, so completeness holds at arrow types. Multimap types are homs out of a tensor, so the same argument applies.
- **D** (coinductive). It is direct: l and r invertible make t invertible, by the coinductive definition. Completeness holds at every hom.
- **Gl** (= 𝒱↓G over E_D). An invertible glued arrow is a pair of invertible arrows with an invertible comparison. A comma of complete ∞-categories along a functor is complete, and G preserves invertibles because it is a functor. So (B) holds in Gl too. *This is needed for canonicity (§4), and the note does not mention it.*

**The author's worry ("I do not see how to get (B) from (E)").** Agreed: it cannot be had syntactically from (E). It is a genuine completeness axiom, and it is sound for the reasons above. Its use at y : B of arrow type is fine.

## 4. The canonicity row (replacing the row of ind)

In the canonicity argument (gluing over E_D, `canonicity-without-marks.md`), the row for a rule asks that the rule's term lies in the relation whenever its substitution does.
- **The (coh) row.** Let σ be in the relation. coh_{Δ,A}[σ] is interpreted in Gl by §2's construction: contract along Gl's based path spaces at (E), and along Gl's completeness at (B), then use the pure coherence at Θ₀. Pure coherences are the present (coh) row. The contraction steps are equivalences in Gl, by §3. So the term is in the relation.
- **The ≡ part of C5⁺** (closed ≡-terms at free shapes). By Lemma V, every ≡-term has an identity as its strict image. This replaces the canonical form "transport along refl" of the ind row. It also covers §5's comparison cells of type ≡: they are β-type cells, whose strict images are identities, as in the present `cmp` row.
- **What is no longer needed.** The separate comp row, and the path / path° rows (saturation), go. Saturation becomes the (B) case of the (coh) row.
- **(LIFT) in its ≡ form** has the row of (LIFT), with Lemma V for the image.

**Not covered here.** Fibration structures (O10) are left with "Settle the kernel mark judgment", as the note says. If they become ordinary contexts, they fall under this row without change.

## 5. To write into the note

1. **Lemma V**, with loop-freeness of 𝔉(Θ₀), in the globular and the planar case, as the reason why SC's values are correct.
2. **Lemma W**, as the proof of the "last step" in §6. (E) needs no condition on σ′(c), and (B) needs bi-invertibility with s and s′ kept separate.
3. **Gl** in the soundness paragraph: (B) holds there by completeness of the comma, and the canonicity row needs it.

**One question for the author.** The rule requires SC only for the coherence case at ≡-types. So t ≡ u, for t and u full with equal images in Θ₀, is accepted at any dimension. Over a Gray 𝔉, a non-identity cell has a non-identity image, so this accepts nothing directed. Over 𝔉 = the strict ω-category with CaTT's *syntactic* fullness, as in the checker, it would accept the reverse interchanger. The refusal in §3 is by hand. **So the checker's condition is weaker than the rule's.** The rule is sound only with SC on images in the Gray / planar 𝔉, and the checker should be moved to that before it is cited as evidence for the directed examples.

## 6. The canonicity row for the current version (§§2, 2.1: (coh) with (E) only, and (eqv))

*This replaces the rows for ind, comp, path and path°. The soundness of SC is left to "Get the groupoid core by comprehension". Below it is used only through the present (coh) row and Lemma V.*

**Setting.** The relation is the gluing Gl = 𝒱↓G over E_D (`canonicity-without-marks.md`). A row asks that the term lies in the relation whenever its substitution does. Here "the term lies in the relation" means: its E_D-component is the interpretation of the syntactic term, and a 𝒱-component lies over it.

**Row (coh), over Δ contracted along c : u ≡ y.** Let σ be in the relation.
1. *Contraction in Gl.* A ≡-cell of Gl at a glued type is a pair: a path p in E_D, and a path in 𝒱 over G(p). Based path spaces in Gl are contractible, because they are in E_D and in 𝒱, and the fibre of 𝒱↓G over E_D is computed pointwise. So each step (E) is an equivalence ⟦Δ⟧_Gl ≃ ⟦Δ[y := u, c := refl]⟧_Gl over the restriction. Its E_D-component is the same step in E_D.
2. *The pure part.* After the steps, the term is coh_{Θ,A₀}[ρ] at the contracted substitution. Its E_D-component is the interpretation of that pure coherence, and it lies in the relation by the present (coh) row. In the planar case it is the (SLOT-coh) row.
> **Correction (same day).** Step 3 below is **wrong as written**, and the row does not hold for the rule without a comparison cell. I assumed that the syntactic term coh_{Δ,A}[σ] is the transported one. But the relation needs the syntactic side of κ to be an equivalence on terms, and the rule as stated gives nothing about coh_{Δ,A}[κ]. That is exactly the gap that the circle loop of `canonicity-one-coherence-rule.md` §1 exhibits: the translation q ↦ w · c preserves every rule, so the syntax cannot pin the term down. With (coh-β) the row holds: see `canonicity-one-coherence-rule-check-2026-12-23.md` §2. Steps 1, 2 and 4 stand, and so does the (eqv) row.

3. *Transport back.* The term over Δ is the transport of (2) along the equivalences of (1). In E_D this transport is, by definition, ⟦coh_{Δ,A}⟧ at σ, since the model's (coh) is defined in the same way. So the E_D-component is the interpretation of the syntactic term, and the transported 𝒱-component lies over it. Transport in Gl needs every type of Δ to be transportable along Gl's paths. That is homotopy invariance of the model, not syntactic (ind).
4. *Mixed coherences inside A₀.* By Lemma W of §2, restricted to (E): at an (E)-entry, (σ′(y), σ′(c)) and (σ′(u), refl) lie in one contractible based path space, so no condition on σ′(c) is needed. Lemma W holds in Gl by (1).

**Row (eqv).** Let (x, y, t, s, l, r) be in the relation. So the glued t has glued quasi-inverse data.
- *E_D-component.* ⟦eqv⟧ is the path that E_D's completeness (Fact 1) assigns to the invertible ⟦t⟧. ⟦eqv°⟧ is the comparison |⟦eqv⟧| ≡ ⟦t⟧ that comes with it. **With one inverse this is sound:** quasi-inverse data (s, l, r) makes t invertible. The operation asserts existence, and no contractibility, so nothing fails.
- *𝒱-component.* t's 𝒱-component t_V has the quasi-inverse s_V, l_V, r_V, so it is invertible in 𝒱, and 𝒱's completeness gives a path. This path has to lie over G(⟦eqv⟧): the square relating it to G applied to the E_D-path is filled by G(⟦eqv°⟧) together with the glued square of t. So eqv's glued value is a path in Gl over ⟦eqv⟧, and eqv° is in the relation by the same square.
- *What is used:* completeness of 𝒱 and of E_D, and functoriality of G on ≡ (G sends paths to paths). The comma 𝒱↓G needs nothing further.

**The ≡ part of C5⁺ (closed ≡-terms at free shapes).**
- By Lemma V, every ≡-term has an identity as its strict image. The new case is eqv: l and r have identity images, so s ; t = 1, and in the loop-free 𝔉 this forces t = 1.
- So the canonical-form clause "the ends of a closed ≡-term at a free shape have equal strict images" holds without the ind row. The comparison cells of §5 are covered as in the present `cmp` row.

**What goes.** The rows ind, comp, path and path°. Saturation, which used path°, becomes the (eqv) row. The first version's (B) row (§3 here) is no longer needed.

**Not covered.** The soundness of SC on the wider class, which belongs to the other reader (my §§1–2 argue it for the first version). Fibration structures (O10) belong to "Settle the kernel mark judgment".

**Verdict.** Both rows hold. They use only facts the canonicity argument already has: completeness of E_D and 𝒱 (Fact 1), contractible based path spaces, homotopy invariance, and Lemma V. Lemma V should be written into the note, since SC's value convention depends on it.

## 7. Against `invertible-cells-by-coherence-s6-check-2026-12-23.md` (the soundness reading)

That review owns soundness. Where the two readings overlap, they agree:
- My Lemma V (values are forced, by loop-freeness of 𝔉) is the "ν(K) has no non-identity invertible cells" input of its S1.
- My Lemma W (contraction at (E) needs no condition on σ′(c)) is its "naturality of the extension".
- Its S2, which reads "u does not depend on y" transitively, is right and is missing from my §2. Add it.
- **S3′ does not affect the canonicity row.** If (eqv) is given two inverses (s, l) and (s′, r), the (eqv) row of §6 goes through unchanged: the data still make t invertible in E_D and in 𝒱. With two inverses the arity space is moreover contractible over equivalences, so eqv's glued value is unique up to ≡. The row does not need that, but it is harmless.
- My §5 caution stands beside its S5: the checker's syntactic CaTT condition would accept the reverse interchanger, so directed examples need SC on images.
