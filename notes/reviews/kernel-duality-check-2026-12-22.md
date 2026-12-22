# Independent check of `kernel-duality.md` (DESC^∘, cartesian gluing)

2026-12-22, thread "Build one integrated Agda kernel", at the coordinator's request. Checked by hand at argument level, against spec §9.2 and the criterion of `globe-tests.md` §1 and `reviews/g-abs-check-2026-12-22.md` §§1–2. I did not re-check Lemma R or §3 (the horns). The note asks for that separately.

## Verdict

**DESC^∘ is sound, in every context, and it collapses nothing together with DESC, (LOC-fib), (FIB-tr), (INV-pt) or (G-abs). Adopt it, as one rule schema with a variance parameter (point 2). It covers cartesian (LOC-fib) (point 3).**

Repairs before adoption:
- **F1.** The variance needs an argument; the note only asserts it (point 1, "variance"). The argument is short and goes into §5.
- **F2.** The C5⁺ row and the internal models are claimed "by duality" but not argued (point 1, last items).
- **F3.** Mark DESC-univ^∘ and the μ = all part of DESC_{≥1}^∘ as derived, not primitive (point 2).

## 1. Soundness of the direct rule

**The criterion.** A rule is sound if each instance holds in Cat_ω, in the internal models Cat_ω(𝒳) and in the glued model of C5⁺ (`globe-tests.md` §1).

**Cat_ω, empty context.** The note's argument is right.
- (–)^∘ reverses every positive cell. It is an automorphism of Cat_ω with (A ⊗ B)^∘ ≅ A^∘ ⊗ B^∘ in the same order, so 𝒦(A^∘, B^∘) ≅ 𝒦(A, B)^∘.
- Every ingredient of the §5 statement is the ∘-image of the matching ingredient of §9.2:
  - [⟦D¹⟧, E]^♮ goes to itself, with its ends exchanged, since ⟦D¹⟧^∘ ≅ ⟦D¹⟧;
  - (p ↓ X)^♮ goes to (X ↓ p)^♮;
  - colim^μ_Γ[γ] goes to colim^μ_{DΓ}[Dγ];
  - an adjunction ℓ ⊣ r with `inv` unit goes to r ⊣ ℓ with `inv` counit, because 2-cells of 𝒦 are reversed. This is the Riehl–Verity form of a cartesian fibration: the restriction to the comma has a right adjoint right inverse.
- So an instance of DESC^∘ is the ∘-image of an instance of DESC, and DESC is sound.

**Variance (F1).** §5 says the ∘-image of a Gepner–Heine cocartesian fibration is their cartesian one. In arXiv:2608.02592, cartesian means φ^op anticocartesian, and op reverses 1-cells only. ∘ reverses all cells, so the claim needs an argument. It holds by straightening:
- A cocartesian E → S is classified by F : S → Cat_ω.
- The ∘-image, read over S, is classified by x ↦ F(x)^∘, a functor S^∘ → Cat_ω followed by ∘ on Cat_ω.
- ∘ is an isomorphism Cat_ω ≅ Cat_ω^{(≥2)}: it reverses natural transformations and every higher cell.
- So the composite is a functor S^op → Cat_ω, since reversing dimensions ≥ 2 twice leaves only dimension 1 reversed. That is Gepner–Heine's cartesian variance.
- Check: D(u ↓ S) is classified by x ↦ Hom_{S^∘}(u, x)^∘ = Hom_S(x, u). This is S ↓ u, the free cartesian fibration, as §4.2 says.

Soundness does not depend on this, since the rule is the ∘-image whatever the variance is called. But the uses do: Gap 2 and the contravariant Yoneda lemma need Gepner–Heine's cartesian fibrations. Put this argument into §5.

**Nonempty context.**
- D acts on the whole judgment, the context included. A variable α : f ⇒ g of Γ goes to α : g ⇒ f, and its marks are unchanged.
- An instantiation γ of Γ gives the instantiation γ^∘ of DΓ. DESC holds in context DΓ at γ^∘, and applying ∘ gives DESC^∘ in Γ at γ.
- Kernel terms are functorial along every cell between instantiations, and reversing those cells permutes them. So the naturality that DESC's conclusion carries in DΓ is the naturality DESC^∘ needs in Γ.
- Substitution: both rules are stable under σ : Δ → Γ, and D(σ) is a substitution DΔ → DΓ.
- Nothing about the context breaks the symmetry.

**Internal models (F2).** Cat_ω(𝒳), modelled as complete Segal Θ-objects in an ∞-topos 𝒳, has the same total dual, induced by the automorphism of Θ that reverses every cell. So the argument carries over, given DESC's own status there, which the spec already records. One sentence in §5 is enough.

**C5⁺ (F2).** "C5⁺ soundness row by duality" needs the gluing to commute with D.
- On the syntactic side, D is defined rule by rule. Once DESC^∘ is added, D swaps DESC and DESC^∘ and fixes the rest (§§1–3).
- On the semantic side, it is ∘.
- Points ⊤ → X are maps, so global sections commute with D.
- So DESC^∘'s glued row is the D-image of DESC's row. I see no obstruction, but the row has to be written, as with (G-abs).

**Collapse.** All six rules (DESC, DESC^∘, (LOC-fib), (FIB-tr), (INV-pt), (G-abs)) hold in Cat_ω and in Cat_ω(𝒳). So no combination identifies anything the model distinguishes. The collapses found before (pointwise (tr-cc), θ̂) came from rules unsound in that model. Rule by rule:
- **(INV-pt) and (GLB).** Points and globes are D-invariant (⊤ → W is a map, and 𝔻 is D𝔻 after renaming s ↔ t). The D-image of a lax cell is lax, so θ̂ is not made pseudo.
- **(FIB-tr)^∘.** (tr-cc)^∘ keeps the distinguished-family premise, so the r7 collapse does not recur.
- **(G-abs).** Over a grpd_1 base, cartesian and cocartesian fibrations coincide (the (DESC-tr) swap). (G-abs) sees nothing new.
- **(LOC-fib).** Localisation inverts marked cells, which is D-invariant. So LOC-fib and LOC-fib^∘ agree on their common instances, over groupoid bases.

## 2. Is there really no derivation by duality, and what is the most general form?

**What breaks the symmetry.** No kernel rule is itself asymmetric. Only the rule *set* is: the rules that produce data of Fib(–) are stated for cocartesian fibrations only, namely DESC₀, (FIB-tr) with its clauses, (LOC-fib) and DESC_{k+1} at partial μ. Every other primitive has a derivable D-image (§§1–3). I did not re-check Lemma R or §3. Within that scope I agree with §4.3, for three reasons:
- glue, tr, λ and the LOC-fib data are operation symbols, not BREP terms, so D gives no instance of them;
- the kernel has no former that turns a cartesian fibration into a cocartesian one;
- the retract method gives universality, not effectivity.

It is not proved that no derivation exists. A countermodel would be a model of the whole kernel where cartesian effectivity fails, and none is known.

**An internal duality would not be more general.** A former X ↦ X^∘ would make every dual derivable at once. But ∘ is not a 𝒦-functor, since it reverses 2-cells. Kernel terms in an object variable X are functorial along all cells, so such a former would be a term that is not natural in its parameter. That breaks (d)-transport and the reading of every rule. The spec (§8.7) already keeps dualities as meta-operations. So closure under D is the most general form available.

**One rule schema, not one extra block.** Adding the D-images of the four asymmetric rules is exactly DESC^∘, and it is equivalent to closing the kernel under D. Recommended statement: §9.2's block with a variance parameter v ∈ {cocartesian, cartesian}, where v = cartesian is the D-image entry by entry. It has the same content as the note's DESC^∘. Its advantages:
- one rule instead of two copies;
- D becomes the swap of v;
- the checker dualizes, as §5 already proposes.

**F3.** In that statement, mark DESC-univ^∘ and the μ = all part of DESC_{≥1}^∘ as derived from the cocartesian rules (§4.2), so the primitives are only the four above. The §4.2 derivation of DESC-univ^∘ is only argued, in `truncation-from-homs.md` §8.4. It is fine to adopt the whole parametrised block, since it is sound, and record those parts as derivable.

**Other dualities.** D_odd (op) is semantically sound too. But it reverses ⊗, so it sends lax colimits to oplax ones, and it does not act on chapter 8. Its descent rule is a different statement, and nothing asks for it. I agree with the end of §5.

## 3. Cartesian (LOC-fib)

**Covered.** LOC-fib^∘ is in the DESC^∘ block (§5, "The rules").
- By point 1 it is fibrewise localisation of a Gepner–Heine cartesian fibration (G, q) over C.
- w : W → [⟦D¹⟧, G]^♮ is vertical and stable under cartesian transport, that is, reindexing f* along base arrows, up to `inv` cells.
- The conclusion is the cartesian-fibration data on Loc_w(G) → C, with fibres G_c[w_c⁻¹].
- The localisation is the pushout G ⊔_{W×D¹} W. D¹ is self-dual, so the localisation of the dual is the dual of the localisation.
- Soundness is the ∘-image of (LOC-fib)'s two proofs: straightening, and the Θ-space answer.

This is what the cores work needs, provided it needs Gepner–Heine's variance (contravariant in base 1-cells, covariant above) over the same base. That is the variance of x ↦ Hom(x, s) and of the free cartesian fibrations S ↓ u. If the cores work needs a fibrewise localisation over a lax colimit with transition along the original cocone cells, that is the 1 ∈ J statement of §5, which D does not give.

## Owners

- F1–F3 and adoption into spec §9.2 and the kernel summary: "Extend classifiers and fibration colimits", the author of the note.
- The C5⁺ row: "Prove the whole kernel sound".
- The check of Lemma R and §3 item 5: still open, to be assigned by the coordinator, as §6 of the note says.
