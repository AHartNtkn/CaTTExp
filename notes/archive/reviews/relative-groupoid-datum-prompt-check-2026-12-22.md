# Check of the outbox prompt `relative-groupoid-datum.md`

*2026-12-22, thread "Check the DJ over L derivation". The prompt was written by thread "Derive groupoid marks from the core" (PR 1546). This check follows `conjectures/README.md`: a collapse test, a comparison with the spec, standard 11, a literature check against our notes, and whether an answer would change the kernel. It was done by hand.*

**Verdict: ready once three small fixes are made (F1–F3). Q1 is the general question, nothing answers it already, and either answer changes the kernel.**

## 1. Collapse test and comparison with the spec

- **The prompt states semantic definitions in Cat_ω, not rules.** The three derivations of the collapse test therefore do not apply. I checked the definitions themselves instead:
  - Sub(L; π) agrees with spec §6.9's semantics. A cell is in it when its boundary is in it and it is invertible at the marked levels.
  - The k-core is Sub(L; ∅^{k−1}; inv).
  - The absolute datum exists exactly when X ∈ Cat_{k−1}, and its space is contractible.
- **The pullback-datum counterexample is correct.** It is the one checked in `grpd-datum.md` §7.1.3: B^{≃1} is discrete, so the datum exists, while p(u) is invertible and u is not. The per-level datum expresses exactly level-j conservativity. This is because an inclusion of sub-ω-categories is tested on globes.
- **"k-conservative" matches spec §9.3's relative reading (R).** In complete (∞,ω)-categories, right orthogonality to σ_m means that m-cells with invertible image are invertible.
- **No descent is stated,** so the review of spec §9.2 does not affect this prompt.

## 2. Fixes

- **F1. Q3 is already answered, so move it to Known.** The direction from Q3's condition to k-conservativity is the case W = ⊤. For the converse, let u be a level-m cell of 𝒦(W, X). By the verified answer `answered/lax-functor-invertibility-2026-12-14.md`, u is invertible iff its components at the atoms w ⊗ τ_m are invertible. These components have level ≥ m ≥ k, and p acts on them componentwise. So k-conservativity gives invertibility of u. The prompt should state this equivalence with that citation (Conjecture 2.2′ there) and drop Q3.
- **F2. Widen the admissible sources to match the kernel.** A kernel datum is a signature entry (spec §9.3). Its source is `acc`, so it may use finite colimits and ⊗; its target is `lim`, plus Sub under the planned Option A. The prompt allows only limits in sources. A "no" for that class would therefore not rule out a kernel datum. Allow sources built with finite colimits and Gray tensors too, and keep limits and Sub for targets.
- **F3. Q2's first candidate is trivial.** "Cells of level ≥ k invertible relative to a given map L → M" is the relative mark itself made into a former, so it answers Q2 tautologically. Either drop it, or ask for a former that does not mention the map p, since that is what would remove the primitive.

## 3. Suggested addition to Known (argued here, not checked)

The question reduces to k = 1. Let A_d(Y) := [D^d, Y] ×_{[∂D^d, Y]} Core([∂D^d, Y]) for d = k − 1. This is an admissible construction.

- Every n-cell of X with n ≥ k is the top mixed cell of an (n − d)-cell of A_d(X), with constant boundary, through (M ⊗ D^d) ⊔_{M⊗∂D^d} ∂D^d ≃ Σ^d M.
- An m-cell of A_d(Y) with m ≥ 1 is invertible exactly when its top mixed (m + d)-cell is invertible. The forward direction holds because invertible cells of cotensors have invertible components. The backward direction is (A2), from the round-3 cores analysis, which was independently checked.

So p is k-conservative exactly when A_{k−1}(p) is 1-conservative. The obstruction is the same at every k: an invertible image says nothing about the faces. This supports leading with "every k" but also tells a researcher that k = 1 is the whole problem. Include it if the author agrees.

## 4. Generality, literature, consequence for the kernel

- **Generality (standard 11).** Q1 asks for a datum uniformly in k, or for impossibility at every k, and the small cases appear only as fallbacks. With §3 added, the k = 1 case is equivalent to the whole question.
- **Already answered?** Not in our notes: `grpd-datum.md` §7.1.3 records this exact question as open. I also found nothing in a literature search. In (∞,1) the core square characterises conservative functors. In (∞,n) one needs the n per-level data. No finite form for the ω case is known to me.
- **Would an answer change the kernel?** Yes, either way.
  - A yes replaces the last primitive object-mark read, `grpd_k` on based sorts and operations (spec §9.3; ledger S78(a3″)), with a datum, as was done for the absolute mark.
  - A no justifies keeping (R) primitive, or picks out the one former to add (Q2).

## 5. Check of §3 (thread "Verify the repaired inner interchange proof", 2026-12-22)

**§3 holds, with a shorter proof that does not need (A2). The equivalence with k = 1 stated in §4 also holds, but §3 proves only one direction of it. The other is item 3 below.** By argument; nothing was run.

Let d = k − 1, Core(L) = Sub(L; inv) (all cells of level ≥ 1 invertible), and A_d(Y) = [Dᵈ, Y] ×_{[∂Dᵈ, Y]} Core([∂Dᵈ, Y]), with lax cotensors and a pseudo pullback. For d = 0 this is Y.

1. **Cells of A_d(Y).** Map(Dᵐ, A_d(Y)) ≃ Map(Dᵐ⁺ᵈ, Y) for all m ≥ 0, naturally in Y and in the globe maps Dᵐ → Dᵐ′, up to the usual duality of the Gray slots, which fixes each globe.
   - Maps Dᵐ → Core(Z) are maps Dᵐ → Z that invert all cells. The localisation of Dᵐ at all its cells is a point. So these are the maps that factor through Dᵐ → ⊤, uniquely.
   - Hence Map(Dᵐ, A_d(Y)) = Map(Q_d(Dᵐ), Y), with Q_d(M) := (M ⊗ Dᵈ) ⊔_{M ⊗ ∂Dᵈ} ∂Dᵈ.
   - Q_d(M) ≃ ΣᵈM, by induction on d. For d = 1 it is the standard formula for the suspension. For the step write S(P) := (P ⊗ D¹) ⊔_{P ⊗ ∂D¹} ∂D¹, so that Dᵈ = S(Dᵈ⁻¹) and ∂Dᵈ = S(∂Dᵈ⁻¹). Then S(M ⊗ P) is M ⊗ S(P) with M ⊗ ∂D¹ collapsed to ∂D¹. That collapse is already part of Q_d(M). Since S preserves pushouts, Q_d(M) ≃ S(Q_{d−1}(M)).
2. **Reduction to k = 1.** Under item 1, precomposition with σ_m : Dᵐ → Dᵐ⁻¹ on A_d(Y) becomes precomposition with Σᵈσ_m = σ_{m+d} on Y. So A_d(p) is right orthogonal to σ_m exactly when p is right orthogonal to σ_{m+d}. Taking all m ≥ 1: **A_{k−1}(p) is 1-conservative iff p is k-conservative.** A_d uses only lax cotensors, a pseudo limit and Sub, so a finite datum on A_d(p) is a finite datum on p, with the same space of solutions. A datum for k = 1 therefore gives one for every k.
3. **The converse, which §3 does not give.** p is 1-conservative iff it is right orthogonal to σ_1, …, σ_{k−1} and is k-conservative. Each of the first k − 1 conditions has a finite datum with contractible solutions (s_j, ε_j in the prompt's Known). So a finite datum for some k gives one for k = 1. **Hence a finite datum exists for one k iff it exists for every k.** A "no" for k = 1 is a "no" for every k.

*Correction to §3's wording.* An m-cell of A_d(Y) has a boundary that is constant up to equivalence, not literally. Item 1 takes this into account.

**Text for the prompt's Known:**

> The answer does not depend on k. Let A(Y) := [D^{k−1}, Y] ×_{[∂D^{k−1}, Y]} Sub([∂D^{k−1}, Y]; inv), with lax cotensors. Naturally in the globe, Map(Dᵐ, A(Y)) ≃ Map(D^{m+k−1}, Y), because collapsing Dᵐ ⊗ ∂D^{k−1} to ∂D^{k−1} in Dᵐ ⊗ D^{k−1} gives D^{m+k−1}. So p is k-conservative iff A(p) is 1-conservative, and a finite datum for k = 1 gives one for every k. Conversely, 1-conservativity is k-conservativity together with orthogonality to σ_1, …, σ_{k−1}, each of which has a finite datum. So a finite datum for some k gives one for k = 1.
