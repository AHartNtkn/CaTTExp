# Reading of the revised r7 prompt: rigid formers

2026-12-22. Subject: the changes that PR 1997 made to `conjectures/outbox/semistrict-surface-heads-r7.md`. They are the marks on Θ (§2.3), "Rigid formers" (§3), items 5 and 8, the paragraph on bodies in §5, and Q1. Compared with the answered analysis, its check, spec §3.9 and `mark-schemes.md` §§2 and 9.6.

**Verdict: not ready as PR 1997 left it, ready with the edits made here.** The definition of "neutral" left Q1 false, for a reason the prompt already gives.

## 1. The gap: evidence from (opq-mark)

The revision called evidence neutral if it is a marked variable's, or an instance or projection of neutral evidence. The evidence that (opq-mark) gives for o[σ] was missing. Nothing computes an instance at that evidence, since no rule reads o's body, and by the definition it was not rigid. So it was congruent in its parameter.

Take o with arity (x, y : ⋆, f : (x → y)^P), body f and mark P, with P, Q, R, δ₀ and δ₁ as in item 5. Put Zᵢ′ := π_Z(o[x, y, f]; inst(opq-mark, δᵢ)). Then Z₀′ ≈ Z₁′ by congruence, so 1_{Z₀′} inhabits Z₀′ → Z₁′ in T_≈. In T, unfolding o turns an inhabitant into one of Z₀ → Z₁, which item 5 excludes. So Q1 would again be false in dimension 1.

*Repair.* (opq-mark) evidence is neutral. So is (FULL-mark) evidence, for completeness: it is only for property schemes, so nothing becomes rigid by it. The table of sources in `conservativity-reduction.md` §9 has the same row added.

## 2. Instances at evidence that is not neutral

The prompt said what a projection is at a conjugation, but not what an instance is. Read as a primitive term, an instance at a conjugation was not neutral, so it was congruent in its parameter, and the example could be repeated along any cylinder. `mark-schemes.md` §9.6 computes it: transport the parameters back, take the instance, conjugate the result. The prompt now says so in §1.2. It also says that (S-intro) and (S-coh′) do not apply to schemes with a universal clause, and that at a certificate the instance is the one that the certificate supplies.

## 3. Smaller edits

- **Property schemes.** The definition spoke only of projections, so a scheme with only universal clauses was a property vacuously. It now includes the evidence for marked clauses and for instances.
- **Rigid.** "Rigid when it has no coherent action" and the list that follows were two definitions. The list is now the definition.
- **Item 5.** The reason why Z₀ → Z₁ is not inhabited is written out: the bit, its stability, the three fields, and the closed instance. It agrees with the analysis (§3) and with its check (§3). The item is marked as argued.

## 4. The three questions asked

1. **No history.** None in the changed parts.
2. **The counterexample in item 5** agrees with the analysis and the check. The simplifications are harmless.
3. **"Neutral"** is well defined after §§1 and 2: every source of evidence for a user scheme is either computed or neutral.

I did not reread the unchanged parts in full, and I do not claim that Q1 is true.
