# Independent check of `notes/dj-over-l.md` §5.1 (DJ-sec_L's h is strongly cocartesian; ledger S58 (i))

*Thread "Check the DJ over L derivation", 2026-12-16. Second round, after `notes/reviews/dj-over-l-2026-12-16.md`. Checked PR 945 (merged as 3759fa88) from the definitions of CF-L (spec §9.2) and of strongly cocartesian maps (`dj-over-l.md` §4.2), not from the author's reasoning.*

## 0. Verdict

| Claim | Verdict |
|---|---|
| Theorem 5.1, locally posetal antisymmetric ambient, steps 0–4 | **correct**. One line is added (§1): in this setting the lax counit ε equals the marked counit ε^♮. Steps 0 and 2 use facts that CF-L states for ε^♮ but the proof applies to ε. |
| General-𝒢 sketch | **plausible, not a proof**. The local full faithfulness it uses does follow from (♮) (§3). The step left open, that the two cells n χ^σ and m are mutually inverse, is a real coherence obligation, not bookkeeping: antisymmetry did that work in the posetal case. Stays open in S58 (i) and is covered by the outbox prompt's Question 1. |
| Downstream wording | **needs a caveat**. The proof covers models whose objects are locally posetal 2-categories. A kernel derivation of G₁-tot, G, G⁺ and object-indexed colimits needs the general step. Wording tightened in spec §9.4 (Status) and ledger S58. |

The kernel being two-tier L does not change any of this: §5.1 is a statement about the lax ambient in which uniform-L cells are read.

## 1. The step needing one more line: ε = ε^♮ when the ambient is locally posetal and antisymmetric

CF-L gives a counit ε^♮ for ℓ^♮ ⊣ r^♮ that has pseudo components and invertible naturality cells. It does not say that this is the lax counit ε. Step 0 uses "ε's naturality cell at a pseudo square is an equality", and step 2 uses "ε has pseudo components", both of ε. In this setting the two counits agree:
- Lax naturality of ε at the 1-cell ε^♮_ζ : ℓ r ζ → ζ, together with ε_{ℓ r ζ} = 1 (triangle identity, unit identity) and r ε^♮_ζ = 1, gives ε^♮_ζ ≤ ε_ζ.
- Hence ζ = ε̄^♮_ζ ∘ ℓ(r ζ) ≤ ε̄_ζ ∘ ℓ(r ζ) ≤ ζ. The two top edges lie over the same base cell and agree after ℓ(r ζ), so they are equal by step 0. Step 0 for ε^♮ needs only (♮) and ε^♮_{ℓ y} = 1.

So steps 0–4 may use ε and ε^♮ interchangeably. In step 2, e₁ = ε_{hσ} is invertible anyway (hσ is cocartesian), and an invertible 1-cell of a lax cotensor has an invertible filler, so e₁ ∘ χ^σ = h(σ) holds independently.

## 2. Steps 0–4, rechecked

- **Parametrisation.** Up to iso, a square between cocartesian cells of a ↓ C has edges σ : (c, φ) → (c′, σφ) and τ, and k, k′ with k′σ ≤ τk (DJ-cocart_L; in an antisymmetric C an invertible filler is an equality). So the claim covers every square that strong cocartesianness asks about. In a locally posetal setting the naturality cells of ε are unique, so equality of the two composites is all there is to check.
- **Step 0.** (1, a) and (1, b) are pseudo squares ℓ(y) → a ℓ(y) with the same r-image (1, w), and ε^♮'s naturality at them is an equality. ✓
- **Step 2.** (a) (χ_φ, 1) and (1, σ) are pseudo comma 1-cells. ℓ̄(χ_φ, 1) = 1 by step 0 at y = (e, φ), using the normalisation ℓ(x, 1) = 1_x, which is harmless because strong cocartesianness is invariant under replacing ℓ by an isomorphic structure. ℓ̄(1, σ) = χ^σ since the square is pseudo with identity source. (b) See §1. (c) e₂ ℓ̄(χ_ψ, 1) χ_{τψ} = e₂ χ^τ χ_ψ = h(τ) χ_ψ = χ_{τψ}, where h(τ) χ_ψ = χ_{τψ} because ℓ(1_e, τ) is pseudo. Then step 0 at y = (e, τψ). ✓
- **Step 3.** Z = (hk, k′) is a comma 1-cell since k′σ ≤ τk = τ p(hk). (1_e, k′σ) : (e, φ) → (e, τψ) needs k′σφ ≤ τψ, which follows from k′σ ≤ τk and kφ ≤ ψ (the note leaves this implicit). A₁ ≤ A₂ is the filler hk ∘ χ_φ ≤ χ_ψ of ℓ(1_e, k). ℓ is a 2-functor, so ℓ̄(A₁) ≤ ℓ̄(A₂). h is functorial because (1_e, k′) ∘ (1_e, σ) = (1_e, k′σ) in the comma. ✓
- **Step 4.** The two inequalities after χ^σ give equality. Both a = h(k′) e₁ and b = e₂ ℓ̄(Z) lie over k′ (p ℓ̄(Z) = k′ since r ℓ = 1), so step 0 at y = (E_φ, σ) applies. ✓

The S56 interchange is indeed not used. Its role is played by monotonicity of ℓ on the comma 2-cell A₁ ≤ A₂. That is legitimate, because ℓ is a 1-cell of the ambient, hence a 2-functor on the full lax comma.

**Finite checks.** `scripts/s58/rv_h_strong_cocart.py` was re-run: 145 2-categories, 45 CF-L instances, 0 failures (three batches of 15). That agrees with the note. These checks are consistent with the proof but add little beyond it.

## 3. The general sketch

- **Local full faithfulness of − ∘ χ^σ on cells over identities.** This follows from (♮), but at ζ = an identity arrow rather than from the lax square (1, b, m) that the note mentions. Hom^♮(χ^σ, 1_Y) is equivalent to E(t χ^σ, Y), and Hom^♮(r χ^σ, r 1_Y) is equivalent to E(E_φ, Y) ×_{C(c, pY)} C(c′, pY). The hom-wise equivalence includes non-invertible modifications, so 2-cells between maps out of t χ^σ over a fixed base cell correspond bijectively to their precomposites with χ^σ. ✓
- **What is left.** n : h(k′) e₁ ⇒ e₂ ℓ̄(Z) is ε's naturality cell. m : e₂ ℓ̄(Z) χ^σ ⇒ h(k′) e₁ χ^σ is built from ℓ on the 2-cell A₁ ⇒ A₂ and the identifications of step 2, which in general are invertible cells, not equalities. The obligation is that n χ^σ and m compose to identities both ways. In the posetal case antisymmetry discharges it. In general it is an equation between pastings involving ε's naturality, ℓ's 2-functoriality and the modification axiom of ε at the 2-cell A₁ ⇒ A₂. I see no reason for it to fail: the same pastings, with the roles of n and m swapped, are what makes classical cocartesian lifts coherent. But it is a genuine computation and is not written. Status: open, S58 (i). The outbox prompt (`fibrations-with-lax-interchange.md`, Question 1, "is the h of DJ-sec_L strongly cocartesian?") already asks for it in the general form.
- **Next steps.** A finite check with non-posetal homs (2-categories whose homs are small categories, e.g. one hom with two parallel non-invertible 2-cells) would test the coherence before a proof is attempted. The script's enumeration extends to that case at modest cost.

## 4. Disposition

- Ledger S58 (i): independent check of §5.1 done; posetal case confirmed; general step open (coherence); a non-posetal finite check is suggested as the next step. Owner: the author thread.
- Spec §9.4 Status, "Over L": G₁-tot, G, G⁺ and object-indexed colimits are derived given CF-L *in locally posetal models*; in general they wait on §5.1's coherence step.
