# Whole-kernel soundness (ledger E11; C5⁺)

*Thread "Re-derive DJ and its consequences over L", 2026-12-22. It owns E11 (whole-kernel soundness), the DESC and INIT row, and C5⁺ (spec §8.5). Starting point: `limits-free-soundness.md` §3 (the existence table) and §§10.1, 12.3 (Proposition C′).*

## 0. The target theorem

**Theorem K (to prove).** Let 𝒱 = ∞Cat^coind be the oriented category of coinductively complete (∞,ω)-categories with lax homs (Gepner–Heine), and let X = S_L(Y) be the strict-substitution L-model of Theorem L for an algebraically fibrant presentation Y of 𝒱. Then the whole kernel of `spec/kernel-summary.md` has an interpretation in X, strictly compatible with substitution, under which every rule is sound. "Every rule" means §§1–9 of the summary, i.e. every term former, every head, every binding former, every mark clause and the multimap judgment. Each former is read as the universal object of the existence table (§1 below).

The proof has three parts:
1. **(E) Existence:** one existence statement per rule family (§1).
2. **(M) Marks:** soundness of the mark judgment. This is Theorem M of `marks-soundness.md`, at argument level, relative to the formers' rows.
3. **(C) Combination:** an extension of Proposition C′ that assembles (E) and (M) into one interpretation. It needs a well-founded order on the formers, and it must handle formers that C′ does not cover (§3).

## 1. The existence table, brought up to date (2026-12-22)

Against `kernel-summary.md`. "Owner" is the ledger thread that owns the row's open part. "Status" is the weakest link.

| # | Rule family (summary §) | Interpretation in 𝒱 | Status | Owner of the open part |
|---|---|---|---|---|
| 1 | Structural rules, substitution (§1) | S_L(Y) with strict substitution | **[cited, verified]** Theorem L, (H1)–(H3) | — |
| 2 | (coh), two-tier side condition (§2) | lifts in 𝔉(Δ) → 𝒱 | **[paper]** `pseudo-vs-gray.md` Thm 2, (D)–(F) discharged | — |
| 3 | Contexts as bases (§3) | functors out of Free_∞(Γ) | **[paper]** free-objects-proofs §4.2, B17 closed at argument level | — |
| 4 | Cell marks, DES, (COH) clauses, evidence layer, schemes (§4) | invertible cells, Gray-invertibility reading of `ps` | **[argument]** Theorem M parts 1–3, independently checked | — |
| 5 | Object marks as data: grpd_k, linv_p via SUB (S74, S78) | the k-core datum; agrees with Cat_{k−1} membership | **[argument]** Theorem M §10.3, in ∞Cat^coind | S78: "Derive groupoid marks from the core" |
| 6 | trunc n as a datum (§9) | the filler of the universal parallel pair over P_{n+2}(C) | follows from rows 5 and 8 (finite limit) and INIT for ‖A‖_n (row 11) | this thread (to write out) |
| 7 | Heads: Inv projections, trinit_Δ, trpd_{Γ′} (§5) | as DES; T-init and O-pd witnesses | DES under row 4. (T-init) and (O-pd) are **[paper]** spec §9.1 (F10d) | this thread (check T-init's soundness reference) |
| 8 | BREP: form, leg, cone, intro, β, η, higher (C1)–(C4), mark (§6) | ∀Δ.Φ := Φ evaluated at the initial model μΔ, i.e. the limit over Mod(Δ) of Φ; for Φ = X it is μΔ | Φ = X: **[cited]** Adámek–Rosický, spec §9.3 Semantics. General Φ and the higher clauses (C1)–(C4): **[open, to check]** | semantics: this thread. Syntax (S52(b…)): "Encode BREP at general diagrams" |
| 9 | Instances of BREP: lim, colim, ⟦Γ⟧, ⊗, residuals (§6, §8) | lax limits, oriented colimits, free objects, Campion's Gray tensor and its closures | lim: Loubaton's lax completeness + B17 **[paper]**; colim: Theorem A′ **[paper]**; ⟦Γ⟧: free-objects-proofs §4.2; ⊗/\: Campion 2311.00205 **[paper]**. That BREP's reading of each *is* that object is spec §§6–8 at argument level | — |
| 10 | FULL, SUB (§6, §6.9) | full sub-object on a property of points; wide sub-object by invertibility profile | **[argument]** Theorem M §10, in ∞Cat^coind | — |
| 11 | INIT (derived from BREP, B.1) | initial models for limit-preserving accessible targets | **[cited]** Adámek–Rosický; Kerodon 9.4.9, 9.5.1–2; spec §9.3 | this thread (row DESC/INIT) |
| 12 | DESC₀, DESC_{k+1} (cocartesian θ), DESC-univ, DESC-tr (on all maps); heads glue, gp, DESC_k fillers (§7) | gluing of GH cocartesian fibrations over oriented colimits | see §2 below | this thread |
| 13 | CF-L's marked clause (ε^♮ inv) | the counit of the marked adjunction is invertible | **[argument]** Theorem M part 4 relative to row 12 | — |
| 14 | Multimap judgment, planar substitution, GB-cut/dcut (§8) | lax multimaps (Gray tensor of inputs) | **[open]**: C′ does not cover the judgment (S40) | S40: **unowned** |
| 15 | Chapter 8's inv clauses A1, C1′, (a′); gap marks (§8) | I → ⊤, A ⊗ W → A × W localisation, κ_n | A1, (a′): **[argument]** Theorem M §4; C1′: **[paper]** (Campion cube density, spec §8 Semantics); gap marks wait on S40 | S40 |
| 16 | Sealed definitions (§5) | interpretation of the body | eliminable by unfolding (S76, Agda given mark stability) | S76: "Build one integrated Agda kernel" |

**Differences from the old table (`limits-free-soundness.md` §3.3):**
- The old "⟦Γ⟧, lim, colim, ⊗" rows are now *instances* of BREP. Their soundness splits into the soundness of BREP's rules (row 8) and the identification of each instance with the intended universal object (row 9).
- New rows: FULL and SUB (10), the datum forms of grpd_k, linv_p and trunc n (5, 6), DESC-tr on all maps (12), the multimap judgment (14), and sealed definitions (16).
- The old uniform side-condition row (D-gen) is moot under two-tier L, and so is L-×, which is now the gap-marked C1′ (row 15).

## 2. The DESC and INIT rows (this thread)

### 2.1 DESC (row 12)

Read Fib(S) as Gepner–Heine cocartesian fibrations over S (CF-L is their notion, spec §9.2), and Desc^μ(Γ; γ) as the partially lax limit of the Fib(γ(x)), computed from the Gray cylinder.
- **DESC₀ and DESC_{k+1} for cocartesian θ.** Straightening over oriented colimits: Fib(colim^μ_Γ γ) is the partially lax limit of Fib(γ(–)) on cocartesian maps and their cells, at every level. This is round 2, Q3, of the lax-straightening answer (descent for right morphisms with strong cone comparisons), verified and independently checked. Gepner–Heine Col Thm 3.4.6 and Def. 3.3.6 give the mapping objects. **[cited, verified]**. The restriction to cocartesian θ, with cocartesian components and invertible comparisons, is exactly the spec's clause (R1 of the round-2 check).
- **DESC-univ.** Base change along a cocartesian fibration preserves pseudo colimits. Cocartesian fibrations are exponentiable (Gepner–Heine Col Thm 4.7.3), so pullback is a left adjoint. **[cited]**
- **DESC-tr.** Verified soundness answer, `conjectures/answered/universe-free-descent-and-initial-models-2026-11-21.md` Q1(c), including maps (spec §9.2, S64(a′)). **[cited, verified]**
- **The heads glue^μ_Γ, gp^μ_Γ and the DESC_k fillers.** Under C′ (a), each needs a filler at each point. Take the glued fibration given by straightening, together with its cocartesian structure. CF-1's ℓ^♮ and its unit exist because GH fibrations have marked lifts, and the CF-hom tower exists by GH Def. 3.2.3. The fillers of DESC_{k+1} are the inverse of the equivalence at the given θ. Their declared marks (invertible R_μ comparisons, ε^♮ `inv`) hold because those maps are equivalences. **[argument, from the citations]**
- **What DESC does not claim.** There is no all-map DESC_{k+1} at partially lax μ (false: the Gray square and the triangle). The mixed all-map form is not a rule (`dj-over-l.md` §16.10).

**Status of row 12:** sound at citation level, every source verified or checked. *Remaining:* (i) write out that S_L(Y)'s points over Desc^μ are exactly the 𝒱-points of the partially lax limit. This is the same transfer as for lim (row 9): Desc^μ is a finite limit context computed by chapter 5's cylinder. (ii) For k ≥ 1, the DESC_{k+1} fillers are cells of Fib(S) read componentwise (spec §9.2), and their component on the CF-hom data must be the mate. That is GH's statement that maps of fibrations preserve the lift structure. Both are routine.

### 2.2 INIT (row 11)

INIT is derived from BREP at Φ = X (Prop. B.1), so its soundness is BREP's at Φ = X. **Semantics (spec §9.3):** for a context Δ positive in X, with targets limit-preserving and accessible and sources accessible, the forgetful functor Mod(Δ) → 𝒱 creates limits and is accessible, so Mod(Δ) has an initial object (Adámek–Rosický 1.66/2.48; Kerodon 9.4.9, 9.5.1–2 for ∞-categories), extended to finite contexts with cells. INIT-J1 is existence of the map to each model, and INIT-J2 is uniqueness with cells, i.e. initiality in the lax hom (spec §9.3, Theorem L of `marked-init.md`). **[cited]**

*Remaining:* (i) the citation is for presentable ∞-categories. It needs to be stated for 𝒱 = ∞Cat^coind with lax homs: Mod(Δ) is an (∞,ω)-category, and initiality must hold in the lax hom at every level. `marked-init.md` gives the comma argument for cells, and the higher levels need the same argument iterated. (ii) **The positivity check must imply the semantic hypotheses.** Targets built from X, ⊤, Hom, cotensors by X-free objects and finite limits preserve limits. Sources "any accessible covariant operation" requires every kernel term to define an accessible functor of X, which needs (C) below.

## 3. Combination: Proposition C′ extended (the main new step)

Proposition C′ (`limits-free-soundness.md` §10.1, §12.3) interprets *heads* by pointwise choice of fillers, in a well-founded head order. Since §12.3 the kernel has gained formers that C′ does not cover:

1. **Binding formers (BREP, FULL, SUB).** These bind an object context Δ (or a point x : ⊤ → L) and form an object from the *whole family* of interpretations of Δ's types as the bound variables vary. Pointwise choice is not enough. To form Mod(Δ) and its initial object, the interpretation of an open object term t(X) must be a **functor** of X, i.e. it must act on cells X → X′, coherently. C′'s choices f_op(a), made independently per point a, give no such action. Positivity's "covariant source" is then not even meaningful semantically. **This is the main gap.**
   - *Proposed fix (C″).* Interpret every term over a context Γ by its value at the **generic point** of Γ, i.e. as a map out of the representable y(Γ) in S_L(Y)'s presheaf category. Choose fillers *once, at the generic point of each arity*, and get every other point by substitution. Then a term over (X : ⋆) is a map y(X : ⋆) → X(⋆), and since S_L(Y)(X : ⋆, X′ : ⋆, f : X → X′) contains the generic cell, the action on f is the interpretation over the larger context. With strict substitution this is functorial on the nose for composable strings, because the context (X₀ → X₁ → X₂) restricts to both. Higher coherence comes from the contexts of all pasting shapes in the ⋆-variable: Θ-shaped object contexts give an Θ-indexed family, i.e. a functor out of the free ω-category on the bound sort, read through S_L's nerve. This is how S_L interprets CaTT terms already, and C′'s recursion goes through unchanged if "point" is replaced by "generic point".
   - *What must be checked:* (a) that a filler chosen at the generic point of a head's arity, transported by substitution, is still a filler at every point (yes, by strict substitution, since types are stable); (b) that heads with object outputs (lim, colim, ⟦Γ⟧, glue) give *functorial* object assignments, because the universal object is functorial up to coherent equivalence, and choosing at the generic point of the diagram context makes it strict; (c) that Mod(Δ) built from these functors is the semantic category of models. Owner: this thread.
2. **The multimap judgment (S40).** A fifth judgment form, with planar substitution. C′ needs a multimap version: multimap terms are interpreted as cells of 𝒱(X₁ ⊗ … ⊗ Xₙ, Z), and planar substitution is composition. S40 is unowned. The theorem needs from it only the interpretation clause and soundness of cut and dcut, plus the gap marks under C′.
3. **DESC.** Now in head form (S41(b) closed: glue^μ, gp^μ and the DESC_k fillers are named heads). Covered by C′ given §2.1.
4. **Sealed definitions.** Interpreted by unfolding (row 16).

**The dependency order.** C′'s rank (§12.3: rank = 1 + the maximal rank of the heads in arity and output type) extends to binders. A binder occurrence ∀Δ.Φ gets rank 1 + the maximal rank of the formers occurring in Δ and Φ. Then:
- BREP's instances (colim := μ(Cocone), ⟦Γ⟧ := μ(Δ_Γ), ⊗ := μ(X, m : (U, V ▸ X))) are BREP terms whose Δ mentions earlier formers only. Cocone(Γ; X) mentions Γ's diagram, and the multimap entry m mentions U and V. So the order stays well founded.
- *One cycle to rule out.* ⊗ is defined by BREP over a multimap context, and the Gray cylinder used by DESC's Desc^μ and by BREP's higher clauses (C1)–(C4) ("Λ on cells via W ⊗ Dᵏ") uses ⊗. So (C1)–(C4) at a term of rank r use ⊗ applied to W and Dᵏ, where W has rank ≤ r and Dᵏ = ⟦Dᵏ⟧ has rank 1. ⊗ itself is a BREP instance of fixed small rank (its Δ is (X, m)). There is no cycle, provided (C1)–(C4) use ⊗ only at already-interpreted arguments. They do, by their statement.
- Marks: Theorem M is proved by a simultaneous induction with C′ (marks-soundness §7), so the order includes marks at the same rank.

## 4. C5⁺ (spec §8.5): ownership and next step

C5⁺: for every pasting context Θ, every cell of ⟦Θ⟧ in the whole kernel is the image of an L-term over Θ, up to invertible cells. Its non-collapse half is proved under L in the strict Gray model 𝔖. Its weak half is C5a's argument (`limits-free-soundness.md` §3.4, Proposition C5w), which needs Theorem K (an interpretation in S_L(∞Cat) with ⟦Θ⟧ := Free_∞(Θ)) plus (U) (verified). The ledger row C5 is closed, and C5a has no open row. So **C5⁺ is unowned, and this thread takes it.** Plan: once §3's fix is in place, re-run Proposition C5w for the whole kernel. Its one extra point is the review check "⟦t[η]⟧ is literally e(t)". Under C″ this holds, because the coherence fragment is interpreted by S_L's own structure at the generic point.

## 5. Open items (all owned)

| Item | Owner |
|---|---|
| §3.1: C″, generic-point interpretation for binders (the main gap) | this thread |
| §2.1 (i)–(ii), §2.2 (i)–(ii): DESC and INIT routine transfers | this thread |
| Row 8: BREP for general Φ and (C1)–(C4), semantically | this thread (semantics); "Encode BREP at general diagrams" (syntax) |
| Row 6: trunc n as a datum, written out | this thread |
| Row 14/15: the multimap judgment under C′, gap marks | S40, **unowned**; flagged to the coordinator |
| Row 5: grpd/linv data | "Derive groupoid marks from the core" (S78) |
| Row 16: sealed definitions | "Build one integrated Agda kernel" (S76) |
| C5⁺ | this thread, after §3 |
