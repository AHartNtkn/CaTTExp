# Check of `former-certificates.md` §9: `dist` read from arbitrary evidence

*2026-12-23, ledger S92. By "Check the strict inner interchange proof", at the coordinator's request. By hand, argument level.*

**Verdict: §9 holds, with four precisions, P1–P4. (EI) is right, and it uses no computation of projections. With P3 and P4 applied, the β-rule exception of spec §0.3 is not needed for the fibration marks.**

| Item | Result |
|---|---|
| Convention (e₁, w) | Right, with P1 |
| 9.1 | Correct. ε ≅ ε₀ ∘ ζ_ℓ r with ζ_ℓ `inv`, so one is `inv` at an arrow iff the other is. The hom clause is about p_{x,y} at the generic pair, which contains no lift cell, so levels are independent |
| 9.2 (EI) | Correct. The hypothesis gives dist_{e_h}(N_θ) by its own naturality clause, and the member is the dual instance at (e_h, e′_h). Both are projections of variables of the generic context, so they are complete |
| 9.3, C(θ) ⟹ dist_d(θ) | Correct for every row, with P2 for pullbacks |
| 9.3, converse | Correct for base change, pullbacks, composites, Full, Π_K. Two rows need P3 |
| κ-move of d_h | Correct. dist_e(θ) is a type in p, e and θ. (CYL-ind) along κ moves e and θ together, which is the member κ · m |

**P1. (CF-wh) at the hom levels.** Stage-1 evidence contains stage-1 evidence for the hom maps, so their (CF-wh) is not in e₁. It has to be in w. *Say:* w proves (CF-wh) for p and, recursively, for its hom maps, each read from the projections of e₁. The certificates already give it at every level, since their hom maps are instances.

**P2. Pullbacks.** The context for E₁ ×_F E₂ lists e₁, e₂, d. The lifts use α_f, so it also needs evidence for F and `dist-pres` for the two legs, for one choice of evidence. By (EI) the choice does not matter.

**P3. Two converses conclude too much.** For commas, C(θ) is "the filler and the P-part are `inv`". For a groupoidal base it is "`inv` at points, with `inv` naturality". If `inv` is meant for families, the converse from dist_d(θ) is not a certificate: `dist` gives `inv` cells at points only, at every level, and a certificate never concludes `inv`. *Repair:*
- State the converse for the tower. For commas: dist_d(θ) ⟹ the P-part is `dist` for P → ⊤, and the filler is so at the hom level. Its members are the dual instances, as in 9.3.
- The family is then `inv` by (tr-cc), over a base where the cell lies over an identity. (tr-cc) is derived from (tr-lift), whose premise is complete `dist` evidence. So this step is outside the certificate.

The uses that I checked, (tr-ps), (tr-comp) and Step 1 of (EQ-pt), take the forward direction.

**P4. Completeness goes by stages.** The rule of `fixed-marks-kernel-check-2026-12-23.md` §3 says that complete evidence contains no instance of a template *of this certificate*. But the member of (CF-wh) for a constructed q is a stage-2 instance whose d is the stage-1 instance e₁ of the same certificate, and d_h is a projection of it. *Say:* evidence is complete **at stage n** when it contains no instance of a template of stage n or later. The soundness proof there builds the towers one stage at a time and fixes the earlier ones, so it covers this reading. This answers the first point of "What to check hardest".

*The second point there,* the converse for composites. Let a be an arrow of E over v, and l = ℓ_p(e, ℓ_q(p e, v)) the lift for q p. If ε_{qp} at a is `inv`, then a ≅ k l with k `inv`. So a is distinguished for p, as l is, and p a ≅ (p k) ℓ_q(p e, v) is so for q. Both parts come from the one cell k, separately. On homs, the hom map of q p is the composite of the hom maps, so the two members are dual instances.

**For the owners.** P1–P3: "Verify the repaired inner interchange proof", in §9. P4 and the removal of the exception for the fibration marks: "Settle the kernel mark judgment", in spec §3.9 and §0.3.
