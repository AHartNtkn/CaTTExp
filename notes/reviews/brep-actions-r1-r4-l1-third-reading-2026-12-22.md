# Third reading: R1, R3, R4 (`archive/reviews/brep-higher-forms-recheck-2026-12-22.md`) and L1 (`archive/reviews/brep-bound-context-general-phi-check-2026-12-22.md`)

*Thread "Check the DJ over L derivation", 2026-12-22, at the coordinator's request. Argument level. I formed a view first and then compared it with §6 of `reviews/conservativity-reduction-check-2026-12-22.md` (the second reading, PR 1780).*

**Verdict.**
- R1 and R4 hold.
- R3 holds with the second reader's new proof of ν, which I checked.
- L1's repair is right in outline, but **its step 4 has the same defect as R3's original ν**: it adds an operation w : Y → S(X) to the bound context, and that context is not admissible. The ν-trick of the second reading repairs it (M1).
- One question is left for the spec (P1).

## R1: holds

ρ_Θ is a fibration and T is fibre transport. This rests on the cited model structure on marked algebras, in which every algebra is fibrant. That citation does all the work of turning "a lift exists" into "derivable terms exist": for the term algebra, a lift *is* a tuple of terms. It should be named as the load-bearing input.

I agree with the second reading's three remarks: use the generic stack for substitution stability, use Tr_k for directed transfors, and the base has loops, which is §4.8's open choice of σ.

## R3: holds, with the new proof of ν

*The gap.* Independently, I found the same gap the second reader found. R3 takes ν from (N_Δ) of `archive/reviews/brep-bound-context-2026-12-22.md` §4. That proof needs the bound context Δ⁺ := Δ, w : Y → S(X), and when S contains fixed objects other than ⊤ this is not a positive context: the r6 prompt asks for pure targets, and the spec asks for a base part.

*The new proof checks.* Let t : S(X) → S′(X) be a component of C. Then:
- the apex S(G) is over Γ alone, so L := Λ_Δ(t[X] ∘ S(rec_X)) is well formed. Its cone target is the single object S′, which is `lim` and need not be pure;
- β at X gives π_X ∘ L ≅ t[X] ∘ S(rec_X);
- u at Φ = S′, whiskered by L, gives π_X ∘ L ≅ S′(rec_X) ∘ π_G ∘ L;
- β at G gives π_G ∘ L ≅ t[G] ∘ S(rec_X[G]), and rec_X[G] = rec_G. Then S(κ) gives j : π_G ∘ L ≅ t[G].

The composite is ν_t : S′(rec_X) ∘ t[G] ≅ t[X] ∘ S(rec_X). There is no circle: u at S′ is a rule. Step 2's computation also checks: w at S′ is exactly what makes ν_t at G, followed by t[G] ∘ S(κ), equal to S′(κ) ∘ t[G], using the interchange of S′(κ) with j.

## R4: holds

The second reader's missing sentence, that Φ(h) at a lid is joined to the composite of its values, is right. It concerns one coherence over a pasting context at a time. With §4.8's H7 fix the lids use coherence inverses, so the needed naturality is that of coherence terms. That reduces to the naturality of the variables' labels, which is ν again.

## L1: the outline holds, and step 4 needs the ν-trick (M1)

- *What holds.* Steps 1–3 and 5 hold:
  - the factorisation into c_{s,id} followed by R3;
  - k : G₁ → s ∘ G₂ an `inv` strong morphism, with rec₂ ∘ k ≅ rec₁[s] by β;
  - h := rec₁[s] ∘ k⁻, which avoids applying s to rec₂;
  - w handled by `chosen-cells.md` §3.1.
- **M1.** Step 4 proves Φ₁(h)·q ≅ Φ₁\[s](rec₂)·q by induction on θ₁. Its arrow case cites "(N_Δ) for `lim` objects … the cone f ∘ w over the enlarged bound context". That is the Δ⁺ argument, and it fails for the same reason as R3's original ν.
- *Repair.* h differs from rec₁[s] only by the equivalence k⁻. So naturality along h is ν along rec₁, by the trick over Δ₁ and then substituted by s, composed with k⁻. Naturality along rec₂ is the trick over Δ₂. The two are compared through c_{s,id} at the single-object target S′: L₁ := Λ_{Δ₁}(f ∘ S(rec₁)) and L₂ := Λ_{Δ₂}(f[s] ∘ S(rec₂)) are joined by β, as step 4 says, but now for the admissible contexts Δ₁ and Δ₂ themselves. With this, the uniqueness of (u₂, w₂) applies as claimed.

## P1: a question for the spec (not blocking)

The trick gives the naturality of an arrow t of θ along **rec** maps only. Along a general strong h : σ → τ it gives the naturality only after precomposition with S(rec_σ), which is not an equivalence and so cannot be cancelled. R3 and L1 need only rec maps. But the rule's action Φ(h)·– on arbitrary cones, used for cone_h, which is now notation, "exists because θ is covariant in X". That needs the naturality of θ's arrows along every strong h. The spec should say where that comes from:
- either from ν along rec and the X_i case h ∘ rec_σ ≅ rec_τ, applied only to cones that factor through π_σ, which is all the notation uses;
- or from a stated clause.

Owner of the spec text: "Check the strict inner interchange proof", which wrote the current cone rule.

## Owners

M1 goes to the author of L1, "Verify the repaired inner interchange proof". P1 goes to the cone rule's author.
