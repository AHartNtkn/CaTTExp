# Invertibility marks over the uniform core V + S, and what `ord` recovers

> **This note is about an earlier kernel**, which had a judgment for marks. In the present kernel invertibility is data, given by cells of type t ≡ u (`spec/03-invertible-cells.md`). Two of its sections are still cited: §6 (which derived constructions need invertible cells) and §9.5. The rest was the mark system for uniform L and is in [archive/uniform-marks.md](archive/uniform-marks.md).

*2026-11-21, thread MKL. Ledger items S4, E7, S8. Builds on `invertibility-markings.md` §1–3 (two-tier marks), `spec/02-lax-core.md` §2.2–2.3 (the side condition read through the Gray projection π), `archive/design-decisions.md` §1.7 (V and the switches), and the verified r8 answer on the forced base B (`archive/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md`, Response 1). Agda: `archive/agda/src/CaTTExp/Uniform/InnerInv.agda`, `archive/agda/src/CaTTExp/Uniform/Marks.agda`.*

*Markers: **[proved]** proved here; **[Agda]** machine-checked; **[cited]** a verified answer, not re-proved; **[finding]**; **[conj]**; **[hyp]** a hypothesis on models, stated so that it can be checked or refuted.*

## 6. S8: which derived constructions need marks

**Principle.** A construction of spec chapter 5 emits terms built from coherences coh_{Q,B}[γ] whose correctness is proved with CaTT's side condition (equality in ν(λQ)). In a core K (two-tier, or V + S) the same term is valid iff every emitted head is accepted by K. Classify each emitted head by its pasting context Q = ΣΘ₁ ∨ … ∨ ΣΘₙ:
- **(H1) interchange-free**: at most one hom of Q contains cells of hd ≥ 1, and that hom's pasting diagram is, up to suspension, a globe or a chain of globes glued along consecutive faces (a "vertical" chain). Examples: chain contexts C(w) of 1-cells (no cell of hd ≥ 1 at all), whiskerings, vertical composites, unitors and associators of 1-cells. U(Q) has no mixed generator, so 𝔉(Q) = ν(λQ), and on these arities B forces every inner operation to its killed value (r8 Response 1: the hemisphere argument for a moving globe Dᵖ and for "a nonempty consecutive interval of top generators"), so F_{V+S}(Q) = 𝔉(Q). The head is accepted by every core. **No marks.**
- **(H2) one hom with interchange inside it** (n = 1, Θ₁ a wedge of ≥ 2 suspensions with positive cells in two of them): accepted verbatim by two-tier L (E1 conservativity). Under V + S the CaTT head is in the Gray coherence case or Gray operation case of 𝔉, and is accepted iff its V-fibre is connected (§5.3). Needs **`ord` on the hom's target object** and, beyond that, relative coherence RC_{V+S/𝔉} (outbox Q2); in settings without the matching split the strip-shaped heads fail even with `ord`.
- **(H3) across objects** (n ≥ 2 with positive cells in two homs): two-tier L accepts the head only if CaTT's strict equality is already a Gray equality or a Gray operation; otherwise the head uses a mixed cell backwards and needs every mixed Gray cell it inverts to be invertible: **`ps` on every later positive factor, or `inv` on a positive factor** (rules (PS-fac), (INV-fac); top-only `ps` since 2026-12-14, ledger S47, `ps*` before), and then the relative coherence lemma of E5 (Conjecture 3.2's missing step) to produce the term. Under V + S, add `ord` on the target object for the inner letters of the lifts.

**Per construction.** "Inside one hom" means the input context is a suspension ΣΓ′ lying in a hom 𝒦(X, C), which is how the notes use RC, N and cones for elements of objects (spec §5.0). The algorithms commute with suspension (run them on Γ′ and suspend the output), so every head they emit is then a single-hom head Σ Q′.

**Native naturality needs no construction.** For a native lax transformation α in 𝒦(B, C) and any cell c of 𝒦(X, B) (a coherence term or not), the naturality cell of α at c is the uniform Gray cell G(c, α): one op-case coherence over ΣD^{hd c + 1} ∨ ΣD^{hd α + 1}, accepted in every core with no marks. Its boundary is built from the Gray cells of α at the boundary of c, so its "naturality of naturality" is again a Gray cell. The N construction of spec §5.2 is needed only when the transformation is given as cylinder data inside a context rather than as a cell of 𝒦.

| Construction (spec §) | Emitted heads | Two-tier L | Uniform V + S |
|---|---|---|---|
| RC(1) (5.1) | chain contexts C(w), (H1) | no marks | no marks |
| RC(n ≥ 2), inside one hom (5.1) | (H1) and (H2): sequentialization and exchange use interchange heads of 2-cells along 0-cells of the hom | no marks (E1) | `ord` on C, and RC_{V+S/𝔉} (Q2); fails for strip-shaped exchanges without the matching split |
| RC(n ≥ 2), across objects | (H3): the exchange step inverts mixed Gray cells | `ps` on later positive variables (or `inv` on one factor) + E5 relative coherence | the same, plus `ord` on the targets |
| N over Q↑Y, Y without objects, inside one hom (5.2) | RC on the cylinder Q↑Y, which stays in the hom | no marks | as RC inside one hom |
| N with objects in Y (cylinder data across objects) (5.2) | cylinder generators of objects are 1-cells between objects, squares are 2-cells across objects; RC there is (H3) | `ps` on the squares (pseudo cylinder; squares are 2-cells, so ps = ps*) + E5; for a native transformation use G(c, α) instead: no marks | the same, plus `ord` on the target; G(c, α): no marks |
| Explicit cylinders (5.3.1) | context only, no coherence heads | no marks | no marks |
| M ⊗ Dⁿ templates (5.3.2) | boundary and coherence templates by RC in dim ≤ d − 1 on the tensor context, which is across objects when read in 𝒦 | as RC across objects; inside one hom, no marks | as RC across objects / inside one hom |
| Specified cone, globular Γ (5.4.1) | context only (Mikhail's formula); its types use composites of whiskerings, (H1) | no marks | no marks |
| Cones over arbitrary Γ (5.4.2) | Π(Q, B) by RC on the join Cone(Q; c), which spans the homs 𝒦(c, x) and those of Γ | boundaries of hd 0 (the cases `ConeT.cone` builds): (H1), no marks; higher boundaries: as RC across objects | the same; higher boundaries also need `ord` |
| Cocones, transfors (5.4.3) | duals of the above; transfors iterate cylinders | as cones / N | as cones / N |
| Canonical Gray terms (5.5) | Gray tensors of pasting diagrams, computed in 𝔉 itself | no marks (CT is a two-tier statement) | heads with inner letters in their lifts need `ord` on the target, else no marks |

**Worked example (H2 vs H3).** The associator's naturality 3-cell (spec §5.2), generated over the full chain x → y → z → w inside one hom: every head the ladder emits is over a chain or an interchange of 2-cells of the hom along its 0-cells, so two-tier L accepts the generated term as is (and the certified two-tier checker does accept `Generated/AssociatorNaturality.agda`, which is a single-hom instance). Under V the interchange heads inside the hom are inner coherences: with `ord` on the target they are accepted and invertible; the 3-cell itself is accepted when its V-fibre is connected, which for this instance holds iff the inner exchanges it uses are single inner interchangers (no strip), as they are for chains of 1-cells (no composite operand is crossed).

**What remains open for S8.** The verdicts "(H3) needs E5" and "(H2) needs RC_{V+S/𝔉}" are reductions, not proofs; both lemmas are outbox Q2. The table's "no marks" entries are proved (they are (H1) heads or contexts only).

## 9. The Gray partial case (ledger S11 (j), 2026-11-29)

### 9.5 Other translations, and the rule (OBJ-seg) (ledger S11 (j′), 2026-12-14)

*Thread "Settle the uniform-L mark judgment". Input: the exact test at 𝔉 (`conjectures/answered/free-model-invertibility-r2-2026-12-03.md`, verified), here extended to `grpd_k` objects.*

**Proposition 9.3 (exact test at 𝔉 with `grpd_k` objects) [proved on paper].** Let Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ, M a set of positive-dimensional generators, and G a set of pairs (m, k) meaning "aₘ is `grpd_k`". Localize 𝔉(Γ) at M and at every cell of hom-dimension ≥ k in a hom into aₘ, for (m, k) ∈ G. A global (r+1)-cell c in the hom (aᵢ, aⱼ), r > 0, becomes invertible iff every basis tensor b_{i+1} ⊗ … ⊗ b_j in its top row (degrees d_h) has
- (i) a positive-dimensional factor that is the desuspension of a generator in M, or
- (ii) a segment i ≤ p < m ≤ j with (m, k) ∈ G and Σ_{p<h≤m} d_h ≥ k.

*Sufficiency.* For (ii), the atom of the tensor is the enriched composite of the atoms of the blocks (i, p], (p, m], (m, j]. The middle block is a cell of hom-dimension ≥ k into aₘ, which is inverted. Ara–Lucas Prop. 6.4 and whiskering then make the composite invertible. (i) is the r2 argument.

*Necessity.* Take the r2 test algebra A, the free graded algebra on the positive basis elements with slot names, and give the hom (i, j) the cone P_{ij}: arbitrary coefficients on words that contain a marked letter, or contain a segment (ii) inside (i, j] (degree of the letters with slot in (p, m]); nonnegative coefficients otherwise. Then:
- A product of positive chains is positive, since a segment of a factor word stays a segment of the product word.
- The units and the j_h are positive. So the homs ν(A, P_{ij}) with the products form a Gray-enriched category (ν is lax monoidal, as in r2).
- A cell of dimension d ≥ k in a hom (i, m) with (m, k) ∈ G has its top words of degree d, with all their letters in slots (i, m]. So it has an inverse table, and the assignment extends over the localization.
- A tensor failing (i) and (ii) has a strictly positive coefficient on a word in no relaxed class. So, as in r2, no inverse exists. ∎

**Corollary 9.4 (the expected answer to (j′) is false).** Take Γ = ΣD¹ ∨ ΣD¹ ∨ ΣD¹, with 2-cells α, β, δ in consecutive homs, every object `ord`, a₂ marked `grpd_2`, and no cell marks. Consider the Gray cell α ⊗ β ⊗ δ (the operation head over Γ, hd 3).
- *Two-tier rules of §3.3 reject e_can.* (INV-fac): no factor is inv, since β has hd 1 < 2 and a₂'s mark does not reach it. (OBJ-k) at the target a₃: a₃ is unmarked.
- *They accept another translation.* e′ = G(G(α, β), δ), the binary Gray cell whose first factor is the Gray cell α ⊗ β. That factor is a term of hd 2 with 0-target a₂, so it is inv by (OBJ-k), and (INV-fac) makes e′ inv.
- *The cell is invertible* by Proposition 9.3 (ii), with segment (0, 2].

So (PART-ord), the operation clause and (INV-fac) are **incomplete** with `grpd_k` objects: (OBJ-k) at an intermediate object is the obstacle the old analysis named, and it is real.

**The repair: (OBJ-seg).** Add to the two-tier rules (spec §3.3):
```
(OBJ-seg)   g = x₁ ⊗ … ⊗ xₙ, some p < m with Σ_{p<h≤m} dₕ ≥ k and the
            0-target of xₘ[γ] grpd_k                                    ⇒  g[γ] inv
```
- The case m = p + 1 is (OBJ-k) on xₘ followed by (INV-fac).
- *Soundness in (∞,ω).* Write g as the Gray composite of the blocks (≤ p), (p, m] and (> m), by associativity. The middle block is a cell of hd ≥ k into a `grpd_k` object, so it is inv by (OBJ-k). Lemma 2.1 of `invertibility-markings.md` makes each composite with it invertible. The strict case is the sufficiency proof above.
- *Exactness.* With (OBJ-seg), the two-tier clause list decides U1 at 𝔉 exactly, with any `inv`, `ord` and `grpd_k` marks. Per top generator, (INV-fac) ∨ (INV-obj) ∨ (OBJ-seg) is conditions (i) ∨ (ii) of Proposition 9.3, and `design-decisions.md` Proposition 6.1 carries over.
- *Hence (j′) holds after the repair.* If any two-tier term e′ with image π(c) is derivably inv, it is invertible in the localized 𝔉(Γ) by soundness. By Proposition 9.3, (PART-ord) with (OBJ-seg) accepts the head.
- *Without `grpd_k` marks* this holds already without (OBJ-seg), by the r2 test alone.

**Over V + S.** The analogue is (OBJ-node_V): in (INV-fac_V), a node of the bracketing tree whose leaves are the slots (p, m], with Σ dₕ ≥ k and the 0-target of xₘ[γ] `grpd_k`, counts as an invertible leaf of dimension Σ dₕ in criterion (1). It is sound in every V + S-algebra, **argued, not yet written out**: the lift along the tree is the lift along the collapsed tree with the node's Gray cell substituted (closure under substitution), that cell is inv by (OBJ-k), and (G1) applies to the collapsed tree. It is adopted with this status.

Since dimensions are ≥ 0, the best segment starts at the first factor, so (OBJ-seg) is a test on prefix sums: some m with 0-target `grpd_k` and Σ_{h≤m} dₕ ≥ k.

**Agda.** `Gray/ObjSeg.agda`, by evaluation on factor data: the Corollary 9.4 shape is rejected by the old (INV-fac)/(INV-obj) test (`cor94-old`) and accepted with (OBJ-seg) (`cor94-new`); one factor of hom-dimension 2 into a `grpd_2` target fires (`single-objk`, the case m = p + 1); a `grpd_3` middle target is not reached (`cor94-k3`). Soundness is the paper argument above.
