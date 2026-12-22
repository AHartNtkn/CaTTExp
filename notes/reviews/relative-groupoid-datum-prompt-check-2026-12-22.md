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
