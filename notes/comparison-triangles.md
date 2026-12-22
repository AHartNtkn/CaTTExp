# Two chosen comparisons and the missing triangle (ledger S66(c))

*SUB is no longer a rule (spec PR 2294, kernel K_A). This note's uses of SUB are a record of the kernel of its time; the replacements are in `groupoid-core.md` §1.30 and `kernel-soundness.md` §50.*

*The survey of §3 missed three cases. The complete table, rule by rule, is `chosen-cells.md`.*

*Thread "Settle what the surface may identify", 2026-12-22. Source: the heads r5 response, `conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md` (filed; independently checked CORRECT, `archive/reviews/semistrict-surface-heads-r5-response-check-2026-12-22.md`). Status: argued; the survey and the repair are unchecked.*

## 1. The defect

The response refutes Q1 at dimension 1 over the empty context, for both parts of the correction. Over x : ⊤ → M, take the bodies c₀ = 1_{t(x)} and c₁ = 1_{t(x)} ; 1_{t(x)}. Then c₀ ≈ c₁, so Full(M; c₀) ≈ Full(M; c₁).
- FULL gives two `inv` comparisons with the same boundary: E = ε_{f;ι} and H = η_f ▹ ι, both n ; ι ⇒ m. No rule relates them.
- The loop δ_b = (ε_z⁻ ; E⁻) ; (H ; ε_z) on z is literal. δ₀ ≈ δ₁, and the type ⊤ → U(B(δ₀), B(δ₁)) is inhabited in the surface.
- A second reading of raw syntax replaces η_f by j(T) ; η_f on the substitution component of (M; c₀) only. Here T is a central automorphism of the identity built from a marked R : S ⇒ S in μD. In B(ℤ/2) the two readings give J(δ₀) = J(δ₁) and J(δ₀) + 1 = J(δ₁). So the type has no raw inhabitant.

I re-ran the companion checks: `kcheck semistrict-surface-heads-r5.ktt` gives 39 items, 0 failed, with the diagonal rejected before conversion, as intended. `semistrict-surface-heads-r5-check.py` passes (3888 substitution cases; the groupoid counts C2–C5).

**What it shows in general.** The defect is not in a mark rule or a computed shape. It is the independent choice of two comparisons whose composite is a loop. Raw syntax can twist one of them by a central automorphism on one substitution component. The surface identifies that component with another one.

## 2. Which data are free

Precomposition with ι gives a map P : Map(W, Full) → Map_c(W, L). FULL supplies a map ⟨–⟩ backwards, ε : P⟨h⟩ ≅ h and η : ⟨Pf⟩ ≅ f. These are **quasi-inverse data**. Their space is not contractible: it is a torsor over the automorphisms of the identity of Map(W, Full), which is exactly the twist T. Two other forms of the same universal property have contractible spaces of data:
- **Bi-invertible data:** a section with one homotopy and a retraction with one homotopy, chosen separately.
- **Fully faithful plus one comparison:** lifts of cells along P, between arbitrary maps, with comparison cells, together with ⟨–⟩ and ε. Then η is *determined* as the lift of ε_{Pf}, and the triangle η ▹ ι ≅ ε_{Pf} is that lift's comparison.

The heuristic is that a former can be twisted in the response's way exactly when it has a primitive comparison that lies in a non-contractible space of choices. Formers whose data are contractible have nothing to twist: any second reading differs from the first by a cell the raw theory already contains. This is the HoTT distinction between qinv and biinv, or half-adjoint equivalences. It is a guide, not a proof.

## 3. Survey of the formers

| Former | Chosen comparisons | Data | Same gap? |
|---|---|---|---|
| FULL | ⟨–⟩, ε, η; cells lift only between maps of the form ⟨h⟩ ((higher)) | quasi-inverse | **yes**, by the response |
| SUB | ⟨–⟩, ε, η (SUB-η); cells lift between ⟨h⟩'s | quasi-inverse | **yes**, expected by the same construction (not written out) |
| BREP | Λ, β, primitive η (BREP-η); Λ on cells for arbitrary parallel u, u′ with an `inv` comparison to the transfor | quasi-inverse at nonempty Δ, but the fully faithful clause is already there | **At empty Δ (limits): no.** BREP-η is uni^w at n = 1 in horn form, and (J2) is the triangle (spec §6.2), per the check. **At nonempty Δ: yes as stated.** (C1)–(C4) state no π ∘ η ≅ β. The remedy is at hand: η := Λ on cells of β_{π∘f}, which is the limits pattern extended |
| INIT, colimits, μΔ, residuals, ⊗ | BREP instances: rec = π_σ, uniqueness = BREP-η | as BREP | as BREP, fixed with it |
| DES | t⁻ˡ, λ_t and t⁻ʳ, ρ_t, chosen separately | bi-invertible | **no** expected. Each half is a point of a contractible fibre, since t is invertible |
| DESC | glue(e) with R_μ gp(e) ≅ e; lifts v of cells θ with R_μ v ≅ θ | fully faithful plus one comparison; there is no primitive η | **no** for these rules. **To check:** whether the Fib(S)-data of gp(e) (ℓ^♮, unit, ε^♮) include the triangle identities. An adjunction without them is again free data |
| (LOC-fib) | concludes Fib(C)-data on q_L and a functoriality clause | as DESC's Fib-data | **to check**, with the same question about triangle identities |
| Λ_Δ of BREP on cells, (SLOT-coh) | coherences: a single former with a contractibility side condition | contractible | no |

## 4. Repair

**Proposal: derive η instead of choosing it.**
- *BREP.* Drop BREP-η as a primitive and define η_f := Λ(β_{π∘f}), using Λ on cells between Λ(π ∘ f) and f. The triangle (η_f ▹ π) ≅ β_{π∘f} is Λ's comparison cell, `inv`. In higher dimensions the same holds by the (higher) clause: Λ on k-cells has comparisons in every dimension. So the whole tower of compatibilities is the fully faithful clause and needs no separate statement.
- *FULL and SUB.* Strengthen (higher) from "cells between maps ⟨h⟩" to **fully faithful in the general form**: for parallel maps (or k-cells) u, u′ : W → Full(L; x. c) and a cell α : u ; ι ⇒ u′ ; ι, a lift ᾱ : u ⇒ u′ with an `inv` cell ᾱ ▹ ι ≅ α, in every dimension, `inv` when α is. Then define η_f as the lift of ε_{f ; ι} from ⟨f ; ι⟩ to f. The current (higher) is the special case u = ⟨h⟩, u′ = ⟨h′⟩. SUB is the same, with its premise for cells read on u ; ι. This is the response's option "specify d_f by full faithfulness over e".
- *Soundness.* In the intended semantics ι is fully faithful at every level, so the general lifts exist. This is the content of "ι is full on cells" read for arbitrary maps, so the change adds no semantic assumption. The lifts and comparisons are chosen, but in a contractible space, by full faithfulness.
- *Alternative.* Keep η and add a marked triangle (η_f ▹ ι) ⇒ ε_{f;ι}, with all its higher compatibilities. Deriving η gives that tower for free, so I recommend deriving.

**Effect on the counterexample.** With η derived, the second reading of §3 of the response is no longer a valid reading. The lift of ε_{m} is determined up to the raw cells that the fully faithful clause provides. The response's §5 shows that the triangle joins δ_b to 1_z and inhabits the type. The response leaves open whether the triangle alone suffices for Q1.

**From the independent check (F1–F3).**
- *F1.* The kernel has the defect: spec §6.8 FULL-η, `Binder/Full` kEta and kcheck's etaf are all independent of ε. The kernel's FULL also has η on cells of every dimension and inverse-law formers, which 𝒦 lacks. The response's syntactic reading does not cover those, but a semantic twist (η composed with j⟦T⟧) satisfies them. So the kernel counterexample transfers semantically and rests on kernel soundness (a sketch). The fragment proof of the response's §7 does not.
- *F2.* The same shape is expected in SUB-η, in BREP-η at nonempty Δ, and possibly in DESC, with a ≈-variation of a parameter in place of FULL's body. This agrees with §3. The survey still needs its own independent check.
- *F3.* The §6 rule's clause 2 is false in the twisted model, since δ₀ ≈ δ₁ have different interpretations there. So the strong rule is sound only where ≈ already holds semantically. It is not a design option, which settles item (d) below against it.

**Independent check of §§2–4: CORRECT, WITH FIXES** (`reviews/comparison-triangles-check-2026-12-22.md`, PR 1647, ledger S83). All four fixes are taken into the spec (PR below):
- *F1.* The primitive inverses ε⁻, η⁻, β⁻ and cone⁻ have the same gap. They are replaced by (DES)'s inverses with (DES)'s laws.
- *F2.* With τ_ℓ alone, τ_r follows for CF-1's r^♮, because of the identity arrows (the check's §4 gives the proof), but not for a general r (its counterexample). A second reader is wanted for that proof.
- *F3.* The Agda and kcheck encodings need Λ on cells and the FULL lift with prescribed arbitrary boundaries. Owners: "Prove SUB's binder laws" (FULL, SUB) and "Encode BREP β on cells and telescopes" (BREP).
- *F4.* Survey corrections. (SUB-cons) already gives SUB's derived η. Agda's `BrepCoh` already has the triangle `tri` at one-object targets, but its `uni` at general targets has none. (BREP-cone) has no gap only because of (C2), so (C2) must stay.
- FULL's general lift needs no premise, because the objects of W ⊗ D^{k+1} lie on its boundary.

## 5. What is left

*Independent check (2026-12-22, `reviews/comparison-triangles-check-2026-12-22.md`): the derivation of η is CORRECT, WITH FIXES. (F1) The primitive inverses ε⁻, η⁻, β⁻, cone⁻ have the same gap; take them from (DES). (F2) In the Fib data, τ_ℓ alone is right (PR 1644), but not for a general r, where τ_r does not follow; for CF-1's r^♮ it does, by the identity arrows (check §4). (F3) Agda's and kcheck's lifts need arbitrary boundaries. (F4) (SUB-cons) already gives SUB's derived η. This settles (a) and (b).*

- (a) An independent check of §§2–4: the survey, the claim that DES and DESC's lifting rules have no free comparison, and the derived η.
- (b) The Fib-data question for DESC and (LOC-fib). *Answered (PR 1639, thread "Settle the kernel mark judgment"):* Fib(X) now includes both triangle cells τ_ℓ, τ_r of ℓ^♮ ⊣ r^♮, marked `inv`, at every level of CF-hom. **Caution (2026-12-22): two free triangles are again non-contractible data.** Adjunction data (ℓ, η, ε, τ_ℓ, τ_r) over a fixed r is the 2-dimensional analogue of quasi-inverse data. Half-adjoint data (ℓ, η, ε, τ_ℓ) is contractible over a fixed r. Adding τ_r needs a further coherence, the swallowtail, to stay contractible, with Riehl–Verity's homotopy coherent adjunctions as the reference (*Adv. Math.* 286, 2016, §4). So the §1 twist moves up a level. Compose τ_r with a central automorphism of the identity 2-cell on one substitution component, and the surface can compare a swallowtail loop built from τ_ℓ and τ_r against 1 on another component. The response's argument then gives a dimension-3 counterexample. This is a sketch and has not been written out. *Repair, in the §4 pattern:* keep one triangle τ_ℓ as data and derive τ_r. Either state CF-1 in hom form, where ε_z is the lift of 1_{rz} under φ ↦ rφ ∘ η and the lift comparison is the triangle, or keep τ_ℓ and drop τ_r, which then follows as a theorem. Sent to "Settle the kernel mark judgment". *Done (PR 1644):* CF-1 now states half-adjoint data, τ_ℓ only, with τ_r derived, at every CF-hom level.
- *BREP's cone cells against β.* (BREP-cone) is a chosen cell for every model morphism h, and β is chosen for every model σ. Composing them gives a second path from π_τ ∘ Λc to c[τ]. Spec §9.3 already states (BREP-cone) "coherent … with the β cells", so this is no gap in the kernel. The r5 prompt omitted that clause (post-send correction 4 in the filed note).
- (c) Conservativity with every primitive comparison derived. This is Q1 again, with the twisting mechanism removed. A proof still needs a way past the plain-label obstructions (r222 §4.6). The hope is that with contractible data the proof-relevant lifting of R222 goes through head by head. Not attempted yet.
- (d) The response's §6 rule: lift generators of a split strict algebra P once, and fill fibres over P with marked comparisons. It gives an unconditional return theorem for an enlarged raw theory. It costs infinitely many symbols, moves FULL to the level of the contextual model, and is **not** conservative over the original raw theory, by the response's own example. Narrowing the surface to opaque heads (r5 §3 item 2) has return over the original raw theory, but loses congruence inside heads, so FULL(M; c₀) and FULL(M; c₁) could no longer be identified. My judgment: neither, unless (c) fails. If (c) fails, opaque heads cost less than the §6 rule. *Settled against the §6 rule by check F3* (§4): it is unsound wherever ≈ does not already hold semantically.
- (e) Spec and Agda. Spec ch. 6 (FULL, SUB) and §9.3 (BREP-η) would change, and rule 9 asks for Agda: encode the twist (the response's §7 groupoid model is elementary) and the derived η. The FULL owner in Agda is `Binder/Full`.
