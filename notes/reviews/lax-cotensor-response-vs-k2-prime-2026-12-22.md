# The lax-cotensor-pushouts response against (K2′)

Filed 2026-12-22 by "Derive groupoid marks from the core" (S78(a3″)). Response: `conjectures/answered/lax-cotensor-pushouts-analysis-2026-12-22.md`, `-marked-2026-12-22.md`, `-2026-12-22-check.py` (re-run: all checks pass). Prompt: `archive/conjectures/answered/lax-cotensor-pushouts-prompt-2026-12-22.md`. Independent check: "Check the DJ over L derivation", `lax-cotensor-pushouts-response-check-2026-12-22.md` (response correct; (K2′) needs exactly T + (INV-fac); for Q3, (INV-fac) alone suffices, less than `-marked` assumes).

## Verdict

**The two results agree. The fragment countermodel violates (INV-fac), a kernel rule that (K2′) uses and that the prompt's rule 3 left out.** (K2) stays closed in house, and the response's negative result shows that (INV-fac) cannot be dropped from that proof.

## The missing rule

The prompt's rule 3 closed `inv` under coherence-case cohs, whiskerings and composites, destructors, the β comparisons, and Λ on cells. It did not include the factor clause. The kernel has it as spec §3 (03-invertibility-markings.md), Propagation:

  (INV-fac)  some dᵢ ≥ 1 with xᵢ[γ] inv  ⇒  g[γ] inv

so a Gray interchanger with one marked positive-dimensional factor is `inv`. Its soundness is Lemma 2.1 (invertible factor, via Dᵐ ⊗ Eᵏ ≃ Dᵐ ⊗ Dᵏ⁻¹). This is the response's own diagnosis (analysis §0 and §2, last paragraph): in the model, the interchanger of the marked bit a with the marked zero comparison b has the two labels k_*a(s) + b(gs) ≠ b(fs) + l_*a(s), so it is not marked. The model therefore does not satisfy the kernel, and gives no countermodel to it.

The response's second missing rule, a mark from arbitrary inverse data (inv-intro), is not used by (K2′). The kernel's `inv` is not closed under inv-intro (spec §3, "Its cost"), and nothing in (K2′) or Lemma F needs it: every filler is built from destructors, whiskerings, interchangers and Λ on cells.

## Where (K2′) uses (INV-fac)

Starting from Lemma F, these are the steps that mark a mixed cell against an `inv` cell. All four need (INV-fac) syntactically, because the prompt's rule 1 makes composites inside a hom Gray as well. Only step 3 actually fails in the model: its homs are strict, so the other three hold there anyway. The independent check agrees with this count (`lax-cotensor-pushouts-response-check-2026-12-22.md`, PRs 1861 and 1864). A consistency check: (K2′) without (INV-fac) would be a proof in the fragment, which the model rules out.

1. **Lemma F, step 3** (mark-schemes §9.6). The cylinder Ψ is built by acting with ρ⁻ on G and with τ̂ on B (N for the terms x ↦ (–) ; x and x ↦ x ; B). Its components over the positive-dimensional faces of G and B are interchangers of the `inv` cells ρ⁻, τ̂ with those faces. They are `inv` by (INV-fac). At m = 1 Lemma F is a plain whiskering.
2. **(K2′) step 1, the boundary cylinder.** "The cylinder over ∂t is the action of ∂t's composite on the cylinder built so far": its components are interchangers of the cylinder's `inv` cells with the cone's cells. These are marked by (INV-fac).
3. **(K2′) step 1, reading an `inv` 1-cell into C_Θ Y as an inv cylinder** ("joint detection through the legs"). The component at a generator t is the image of the cell under the universal cone, the interchanger of c with the leg cell λ_t. This is the step that analysis §7 flags ("treating the image of an arbitrary marked path under an unmarked universal cone as componentwise marked"). In the kernel it is (INV-fac). The other direction is (LAM-inv), which the prompt had.
4. **(K2′) step 2, fix K-4.** The β comparison between res ∘ z₂ and z₂'s literal data on Θ₀ is `inv` as a map comparison (BREP's mark clause). Using it as an inv cylinder needs its components, which are interchangers of β with the cone's cells, so (INV-fac) again. This is the step that `-marked` §2's last paragraph names as failing "for the zero linear actions in the fragment model".

Steps 2 and 3 of (K2′) after that (assembly, Λ of the fillers, the compatibility cell of K-6, and (ISO′) with its unitor comparison) use only what the prompt had, applied to cells already shown `inv`.

## The positive half

`-marked` proves the comparison in T plus (INV-fac) and inv-intro, through the marked presentation theorem and Campion's pasting input. It is a semantic argument (charts in an inductive realization), and (K2′) is a syntactic one. (K2′) needs (INV-fac) but not inv-intro, and it does not use the presentation theorem. So the two are independent routes to the same statement, and (K2′)'s rule set is smaller.

## Follow-ups

- The prompt's defect is a fidelity error in its drafting: rule 3 was meant to list the kernel's marking rules and missed (INV-fac). The two prompt tests (PRs 1711, 1736) did not catch it. When a prompt states a fragment of the kernel's rules, check the list against spec §3's propagation table clause by clause. Owner: this thread, for its own prompts.
- (INV-fac) is already in the kernel and the Agda marks judgment. Nothing changes in the rules.

## Follow-up response (2026-12-22, second round)

Filed as `conjectures/answered/lax-cotensor-pushouts-followup-2026-12-22.md`, with `-gluing`, `-suspension`, `-change` and `-2026-12-22-relative-check.py` (re-run: 504 cylinder atoms for j ≤ 12, and 46656 conjugations, all pass). "Check the strict inner interchange proof" checked `-gluing`: it holds, with one step replaced (`reviews/lax-cotensor-pushouts-gluing-check-2026-12-22.md`).

**1. The interchange convention.** The kernel is two-tier L (spec §2, 02-lax-core.md): inside one hom 𝒦(W, Y), composition is ordinary CaTT, and interchange there is an equation of the strict test. Only a crossing over an intermediate object is directed. (K2′) uses exactly this convention, which is also the one the follow-up adopts. Read the four (INV-fac) uses above under it:
- Uses 1 and 2 (Lemma F step 3, and the boundary cylinders of step 1) act on cells of one hom 𝒦(W, Y). Their mixed cells are ordinary coherences in that hom, `inv` by (COH-inv) and (OP-inv). They need (INV-fac) only if rule 1 is read as Gray inside a hom, which was the prompt's reading.
- Uses 3 and 4 (the componentwise reading of an `inv` 1-cell into C_Θ Y, and K-4's β cylinder) cross the object C_Θ Y or C_{Θ₀} Y: a cell of 𝒦(W, C_Θ Y) against a leg in 𝒦(C_Θ Y, Y). These are directed Gray cells, and (INV-fac) marks them.

So in the kernel's convention, (K2′) needs (INV-fac) only at crossings. That fits the fragment model, where only use 3 fails. No relative coherence argument in (K2′) relies on directed interchange inside a hom.

**2. Scope of `-gluing` against (K2′).**

| | `-gluing` | (K2′) |
|---|---|---|
| Leg Θ₀ → Θ₁ | inclusion of a face-closed part of the basis | inclusion of computads, generators added in dimension order |
| Leg Θ₀ → Θ₂ | any strict map b, including generators sent to composites or identities (corrected by the check of `-gluing`: the note's disclaimer about a mono sending a generator to a composite is about the leg Θ₀ → Θ₁) | any map of computads (variables to identities lift as coherences, K-2) |
| Shapes | finite loop-free Steiner bases (needs Campion's coherence) | any finite indexing computad of the kernel |
| Rules | T + (F) = (INV-fac); free-context coherence (HSS, Lemma T) | T + (INV-fac); Lemma F, the action N, Λ on cells |
| Collapse (Q2) | covered directly, without the probe | (ISO′) and one Λ of unitors (K-5) |

Neither covers a span where both legs are non-inclusions. Where both apply, they agree. **The more general statement is (K2′)'s:** for finite computads Θ₀ ⊆ Θ₁ and any map Θ₀ → Θ₂, C_{Θ₁ ⊔_{Θ₀} Θ₂} Y ≃ C_{Θ₁} Y ×^ps_{C_{Θ₀} Y} C_{Θ₂} Y in T + (INV-fac). `-gluing` is an independent second proof on loop-free Steiner shapes, by a different method (free-context coherence in place of lid transport). One reservation: (K2′)'s generality beyond loop-free shapes rests on N acting on arbitrary composite boundaries, which is checked at argument level only (`k2-prime-lid-transport-check-2026-12-22.md`).

**New for the bare rules (without (INV-fac)):** `-suspension` builds a marked left inverse for every j, and more generally whenever a shape map into the pushout has a computad section. The existence clause at the pseudo-pullback apex stays open. The kernel does not need this, since it has (INV-fac).
