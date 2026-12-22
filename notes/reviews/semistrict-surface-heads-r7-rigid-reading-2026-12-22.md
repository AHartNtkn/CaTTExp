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

## 5. Second reading, of these edits and of the wrapped counterexample

*Thread "Rewrite the kernel summary sheet", 2026-12-22, at the version of PR 2005. By hand.*

**Verdict: ready to send.** I found no version of the known counterexample that still works, and the changed parts agree with the spec. One wording fix was made. This does not claim that Q1 is true.

**The counterexample, wrapped or moved.** It needs evidence that is neutral, proof-relevant, and dependent on an argument that converts.

| Attempt | Outcome |
|---|---|
| the instance placed inside BREP, FULL, a limit or another scheme | the two instances are literally different, so no congruence relates the terms that contain them |
| moved to (opq-mark) or (FULL-mark) | rigid, by the edit of §1. (FULL-mark) gives property schemes only |
| moved to a conjugation or a certificate | computed. The instance underneath is neutral, and its transported parameters are compared literally |
| moved to a cone leg | variables of Θ are marked `inv` only |
| an instance in a binder body at a bound argument, compared through β_σ and β_σ′ | T_≈ relates c[σ] and c[σ′], and so does T: Λ of the body and the cone cell along the identity model morphism, as for opaque definitions |
| the same instance inside θ, with π_σ ≈ π_σ′ of different types | T relates the legs, since a projected point of a `lim` object has its naturality from Λ, as §2.4 says |
| a universal clause that concludes a property scheme, with proof-relevant parameters | congruent, and T has the comparison: conjugate one instance along the cylinder of the tested term, then use that the conclusion is a property |
| the same, when the tested term contains a rigid application of the parameter | the evidence converts and the term does not. Projections, destructors, ⟨h⟩ and substitutions all display the term, so nothing is identified |
| a parameter typed only by conversion | T has the instance at the corresponding coherence, with conjugated evidence, in the cases I tried. In general this is the obligation that §5 of the prompt states |

**Against the spec** (§3.7, §3.9, §6.1, §6.8; `mark-schemes.md` §§2, 9.1, 9.2, 9.6).
- Neutral evidence, instances at conjugations, marks on Θ, and schemes in FULL agree.
- (S-intro) and (S-coh′) do not reach universal clauses in the spec either. The one-level introductions for `grpd_k` and `trunc n` appear in the prompt as data.
- A closure certificate fills existential clauses only, so the clause about instances at a certificate is never used. It is harmless.
- The prompt asks that a property scheme be a property *derivably in T*, and the spec asks it only in the semantics. The prompt's T is therefore a little smaller. This is deliberate.

**Fix made.** "π and inst are primitive only at neutral evidence" now begins "For a user scheme". For `inv` the destructors are primitive at any cell with the mark, as (DES) says.
