# Independent check of `notes/dj-over-l.md` §5.1 "second pass" and §9.6 (ledger S58 (i), S59(a))

*Thread "Check the DJ over L derivation", 2026-12-16. Fourth round. Checked the text as merged (PRs 959, 963) from CF-L (spec §9.2), the definition of strongly cocartesian (§4.2), and the reading of cells of a computed context, not from the author's reasoning.*

## 0. Verdict

| Claim | Verdict |
|---|---|
| §5.1 second pass: DJ-sec_L's h is strongly cocartesian in a general (non-posetal) ambient | **sound structure, one genuine gap.** Reductions 2–3 and steps (a)–(d) check out at sketch level (§1). Reduction 1 needs ε ≅ ε^♮ in general, which is not proved: the posetal proof used antisymmetry (§1.1). Step (a) also needs one coherence fact about lax adjunctions (§1.2). |
| §9.6(A): Fib^{cc}(S)'s higher cells are automatically pseudo along cocartesian arrows | **the mechanism given does not work as stated; a repair is plausible.** The ℓ-component of a k-cell is a *directed* cell, so it does not identify [D¹, α] ∘ ℓ with ℓ′ ∘ (α ↓ S) up to invertible cells (§2). The property more plausibly comes from the ℓ^♮-component, whose components must be 1-cells of the marked cotensor. That depends on chapter 5's reading of cylinders over variables of marked-limit type, which has to be written. |
| §9.6 new: at μ = all, DESC_{k+1} over all maps follows from DESC-univ plus universal properties | **correct for the underlying maps over S and their cells over S** (§3). This is a good simplification: it supersedes the HHLN route at μ = all and is independent of AGH. **Not yet for the full Fib(S) cells.** For lax 1-cells the comparison κ_i is free data, not the mate, and the argument covers it only if Fib(S)'s 1-cells are restricted to κ_i = mate. For cocartesian maps κ_i is forced, so Fib^{cc}(S) is covered. |

## 1. §5.1 second pass

Reductions 2 and 3 are correct. With k = 1, A₁ = Z ∘ G₁ and A₂ = G₂ ∘ F₃ are both (χ_φ, k′σ, λφ), the 2-cell component included. Steps (c) and (d) are correct bookkeeping. The comma 2-cell (1, λ) : F₃ ⇒ F_{σ′} satisfies the comma condition (1 ∘ λφ = λφ). ℓ sends it to a 2-cell of the lax cotensor whose top component is h(λ), and the cotensor's 2-cell condition gives ζ = Σ_{ℓF_{σ′}} ∘ (h(λ) χ_φ).

Step (b) holds as follows. For squares χ^σ → hσ′, an isomorphism after precomposition with ℓ(G₁) lifts to an isomorphism before, provided its base components are whiskerings of base cells. That is the 2-dimensional cocartesian property of χ_φ and of ℓ̄(G₁) ≅ χ^σ. In the computation of (c)–(d) the base components are identities. The 2-dimensional cocartesian property follows from (♮) at ζ = 1_Y, as noted in the second review (`dj-sec-strong-cocart-2026-12-16.md` §3). (a) needs only *some* isomorphism V ∘ ε_{hσ} ≅ Φ(Z), because for an adjunction with invertible counit the unit at x is invertible iff x is in the essential image of the right adjoint. So (b) suffices.

### 1.1 The gap: ε ≅ ε^♮ in general

Reduction 1 needs ε's naturality cell at the pseudo square h(W) to be invertible. (♮) gives that for ε^♮, not for the lax ε. In the posetal case ε = ε^♮ was proved from ε^♮ ≤ ε, using antisymmetry and injectivity. In general one gets a cell c : ε^♮_ζ ⇒ ε_ζ, the unit of r ⊣ Φ at ε^♮_ζ, since Φ(r ε^♮_ζ) = Φ(1) = ε_ζ. By (a), c is invertible iff ε^♮_ζ lies in the essential image of Φ. That is the claim itself, so (a) does not give it. A cell the other way is missing. Options:
1. Prove ε_ζ pseudo directly. Its filler composed with c ℓ(rζ) is the invertible filler of ε^♮_ζ (cotensor 2-cell condition), so it would suffice to show c ℓ(rζ) is invertible. By the 2-dimensional cocartesian property, that is equivalent to c being invertible: circular as it stands.
2. Restate strong cocartesianness with ε^♮ along pseudo squares and ε along the rest. Reduction 1 only needs the pseudo square W.
3. Add "ε restricts to ε^♮" to CF-L. It holds in Cat_ω, where ε is unique up to equivalence.

Option 2 is the cheapest: in reduction 1, compose ε^♮'s invertible cell at h(W) with the identity-bottom case. That would need the identity-bottom case stated for ε^♮ as well, so it is not free either. I recommend option 3, or a proof of ε ≅ ε^♮, as the next step. Filed in S58 (i).

### 1.2 Step (a): the hom-adjunction

For a lax adjunction with identity unit and strict triangle identities, r : [D¹, E](ℓy, ζ) → (q ↓ C)(y, rζ) has right adjoint Φ = ε_ζ ∘ ℓ(–). The unit is ε's naturality cell and the counit is r Φ = 1. The triangle identities need ε's modification axioms. The claim that "the naturality cell at V ∘ ε_{hσ} is n precomposed with ε_{hσ}" also needs ε's naturality cell *at its own component ε_{hσ}* to be the identity. That follows from the triangle identity ε ℓ = 1 and the modification axiom for ε, but it should be stated. This is a coherence point, not a gap.

## 2. §9.6(A)

Read Fib(S) as a computed context. A 1-cell (i, κ_i) is a Gray cylinder: over the variable E a map i, and over the 1-cell variable ℓ a 2-cell κ_i between [D¹, i] ∘ ℓ and ℓ′ ∘ (i ↓ S). A 2-cell between (i, κ_i) and (i′, κ_{i′}) has over E a cell α : i ⇒ i′. Over ℓ it has a **3-cell** between the two pastings of κ_i, κ_{i′}, [D¹, α] ℓ and ℓ′ (α ↓ S). That 3-cell is directed unless it is marked. So even with κ_i, κ_{i′} invertible it relates [D¹, α] ∘ ℓ and κ_{i′} ℓ′(α ↓ S) κ_i⁻¹ by a possibly non-invertible cell. At y it gives a 2-cell of [D¹, E′] between α's naturality square at ℓ(y) and a pseudo square. A 2-cell between squares does not make the first square pseudo: the cotensor condition only shows that the first filler factors through the second via the top component. So "identifies … up to invertible cells" does not follow.

**Plausible repair.** Fib(S) also has the variable ℓ^♮ : (p ↓ S)^♮ → [D¹, E]^♮. Its cylinder component in a 2-cell compares [D¹, α]^♮ ∘ ℓ^♮ with ℓ′^♮ ∘ (α ↓ S)^♮. For that to type-check, α's naturality squares at the arrows ℓ^♮(y) must be 1-cells of [D¹, E′]^♮, i.e. pseudo. This is exactly "pseudo along cocartesian arrows", Gepner–Heine's condition. If chapter 5's reading of a cylinder over a variable whose type is a marked limit of earlier variables imposes this, (A) holds by typing. If it instead requires α pseudo at *every* arrow (because [D¹, –]^♮ is applied to α before restricting along ℓ^♮), Fib(S)'s 2-cells would be the pseudo transformations, which is smaller than Gepner–Heine's. Which of the two holds is the point to write. Filed as S59(a)(A).

## 3. §9.6 new: μ = all

The argument runs as follows:
- DESC₀ and its uniqueness give E ≃ glue(R E), and DESC-univ gives colim_x E_x ≃ E with E_x = γ(x) ×_S E.
- Maps E → E′ over S are a limit of maps E_x → E′ over S, because colimits in the slice are computed in the ambient. These are maps E_x → ι_x^* E′ over γ(x), by the pullback.
- For k-cells, (–) ⊗ Dᵏ has a right adjoint, so E ⊗ Dᵏ ≃ colim (E_x ⊗ Dᵏ) over S.

**Correct.** It needs no straightening, holds for (∞,ω) data, and makes the HHLN argument unnecessary at μ = all. It is consistent with AGH: descent for all maps over S is a statement about restriction, not about which maps straighten to lax transformations.

**The ℓ-data.** A 1-cell of Fib(S) also has κ_i. The note says κ_i is "the mate of the identity, so determined by i, *as long as Fib(S)'s 1-cells take κ_i to be that mate*". In the computed context κ_i is free. Cells ℓ′(i ↓ S)(y) → [D¹, i]ℓ(y) over the identity are not unique for lax adjunctions: §4.1-type non-uniqueness, where the mate is only the terminal choice. So:
- **For cocartesian maps** (κ_i invertible), κ_i is forced up to unique iso: an invertible square over the identity between two cocartesian lifts of the same comma object is unique up to unique iso by the 2-dimensional cocartesian property. So DESC_{k+1} on Fib^{cc}(S) at μ = all follows from DESC-univ. Good.
- **For lax 1-cells**, either restrict Fib(S)'s 1-cells to κ_i = mate, a definitional choice that matches "maps over S" exactly, or show κ_i descends. The latter needs p ↓ S = colim_x (p_x ↓ γ(x)), and that is not DESC-univ: the comma is a pullback of [D¹, S] → S along E, and that map is not a cocartesian fibration. I recommend the restriction. Filed as S59(a)(C).

## 4. Disposition

- Ledger S58 (i): general step checked. Remaining: ε ≅ ε^♮ in general (§1.1), plus the coherence remark of §1.2.
- Ledger S59(a): (A) reopened with the repair route via ℓ^♮ (§2). (C) at μ = all confirmed for underlying maps and for Fib^{cc}(S); lax 1-cells need κ_i = mate (§3).
- Owner of all items: the author thread.
