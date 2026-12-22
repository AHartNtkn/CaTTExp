# (S-∀-nat) after its repairs: second check (2026-12-22, ledger S66)

*Checked: `notes/s-forall-nat-draft.md` §§1–2 as merged in PRs 2161 and 2168 (§3 is treated in F). By the independent-review thread that raised the original objections. Method: by hand; nothing here is machine-checked.*

## Verdict

**Not yet. The rule should not go into the spec or the encoding in its present form.** One gap makes it unsound (A), one wording admits an unsound reading (C), and one repair is not stable under substitution (B). All three have short fixes, and none touches what conversion needs from the rule. D and E are side conditions to state.

| Earlier point | Status |
|---|---|
| Parameters must carry comparisons of proof-relevant evidence | met for ∃-clauses, **not for ∀-clauses** (A) |
| Every dimension, with comparisons at composites | stated, but the admissible faces are not defined (C) |
| A ∀-clause then means a natural section | met (§1, "Meaning") |
| R1, no tower evidence | stated, **not stable under substitution or unfolding** (B) |
| R2, no reduction | met: nat and can are heads |
| R3, finite bound | met, given E2 |
| R4, joins are checked cells | met |

## A. Unsound at a scheme with only a ∀-clause

Fix 3 and §1 ask for a comparison "for each ∃-clause of Q". A proof-relevant Q can have no ∃-clause of its own:

- R′ := ∃ Z : ⋆, for objects.
- Q(a) := ∀ (k : ⋆), a carries R′.
- P := ∀ (a : ⋆^Q), t carries R″, with R″ := ∃ Z″ : ⋆.
- e : P-evidence, given by the certificate that sends (a, h) to Z″ := Z of inst(h; ⊤).

Take the identity cylinder on an object a, with two unrelated Q-hypotheses h and h′ at its ends. Q has no ∃-clause, so nothing is asked. The rule gives an `inv` cell between Z(inst(h; ⊤)) and Z(inst(h′; ⊤)). Choose h with Z := ⊤ everywhere and h′ with Z := μ(X). This is ⊤ → 0. It is the original counterexample, moved one ∀ down.

**Fix.** Define the comparison of Q-evidence by recursion on all of Q's clauses:
- ∃-clause: an `inv` cell between the projections, as now, and then a comparison of the evidence on the later clauses along it;
- ∀-clause over Π′: a comparison of inst(e₀; δ′) and inst(e₁; δ″) in the context extended by a generic cylinder (δ′, δ″) of Π′;
- `carries`-clause at a property mark: nothing.

The recursion ends where fix 3 already makes it end. A cyclic Q takes conj evidence, as in fix 3. An alternative that is enough for conversion is to admit only target evidence of the form conj(d|_a; e_a) at every proof-relevant entry, cyclic or not. Then no comparison datum is needed at all.

## B. R1 is not stable under substitution or unfolding

R1 asks that each cell of the cylinder be `inv` by evidence that uses no tower. Evidence can have leaves that are hypotheses (a variable marked `inv`) or (opq-mark) marks. Both pass R1 as written.

- *Substitution.* Let v be a variable marked `inv`. Then nat₁(e; v) is well formed. Substitute for v a cell that is `inv` by the clock or by a cyclic fixE. The result nat₁(e; c) violates R1, so the substitution lemma fails.
- *Unfolding.* An opaque o whose body is `inv` by a tower exports `inv`. A cylinder that uses o passes R1, and its unfolding does not. That breaks the theorem on which design decision §19 rests.

**Fix, either of:**
1. *Restrict to unconditional evidence.* Require each cell of the cylinder to be `inv` by evidence with no hypothesis leaf, no (opq-mark) leaf and no tower: coherence cells and their composites, conjugates and transports. This is closed under substitution, because the evidence has nothing to substitute into except the cells' arguments. Unfolding only changes arguments as well. The draft says that the cylinders of A, U, D₀ and clause (ii) are of this kind, so the design loses nothing.
2. *Drop R1.* `kernel-soundness.md` §39.6 shows that in the marked gluing the displayed cell over a tower-sourced cell is an equivalence. If the soundness of nat is argued in that gluing, R1 may be unnecessary. That argument would have to be written, since the present one is in C, where Lemma T ⇒ fails.

I recommend option 1 now. Option 2 would be a later extension, which accepts more and changes nothing already accepted.

## C. "The given lower comparisons" must be generated, not arbitrary

The rule says that nat_k has "the given lower comparisons as its faces". If a face may be any R-comparison, take the 2-cylinder that is the identity on d. Give it the faces nat₁(e; d) and nat₁(e; d) followed by an automorphism φ of the target evidence. Then nat₂ joins φ to the identity. With Z := ⊤ + ⊤ and φ the swap, the two points of ⊤ + ⊤ become equal, which is inconsistent.

**Fix.** Say which comparisons are admissible faces, inductively: nat at the face, identities, composites and inverses of admissible ones, and the changes of face along can and along (C1)–(C5). With composites and identities admitted, the comparisons at composite and identity cylinders are themselves instances of nat₂. The draft says "(C1)–(C5) are the cases of the same block"; it should say whether they are instances or further heads, and give their types.

## D. Conditions on s and on R

- s(d) must exist. It does not if s contains a gap mark or the bare object atom, or a former without an action along evidence changes ((E-act)). The premise should be "s(d) is defined", and it should be a decidable check on s.
- R must itself move along `inv` cells. That excludes the marks of condition C2 of the design check (gap marks and the bare object atom).

## E. Smaller points

1. can_k joins nat_k to a computed comparison whose faces are the computed lower comparisons, not nat_{k−1}. So the type of can_k for k ≥ 2 must be adjusted along can_{k−1}. The draft gives no type for it.
2. Whether Q is a property scheme decides whether data is required. This must be syntactic (a certificate, with proof-relevant as the default), or the premise is not decidable.
3. "Property marks need nothing" rests on uniqueness of (DES) inverses for user property schemes. Cite where this is proved, or list it as owed.
4. Typo in §1: "Let Let P".

## What passes

With option 1 of B and the fixes of A and C, I find no further failure:
- *Soundness:* nat at a generated cylinder is a value of a natural section, which is what C and the gluing read a ∀-clause as.
- *Decidability:* every premise is a finite syntactic check, by fix 3 and E2.
- *Stability:* nat and can are heads applied to substituted arguments, conj(d; e)[σ] = conj(d[σ]; e[σ]), and unconditional evidence stays unconditional.

## F. What this means for (CYL-ind) (draft §3, added in PR 2173 while this check was under way)

(CYL-ind) (`parametricity-axiom.md` §3) is the better target: it removes C, because no lower comparison is supplied as a face. The higher levels come from repeated induction. A and B carry over, and B needs a change to the rule's form.

- **A carries over.** The telescope E_δ must be contractible. It needs the recursive comparison of A at each proof-relevant entry, ∀-clauses included. With ∃-clauses only, the counterexample of A applies: h′ is then free in E_δ.
- **B changes the form of the rule.** The conclusion Γ, E_δ ⊢ ind(d) : A has c as *variables* marked `inv`. A substitution can then put a tower-sourced cell there, so condition 1 (R1) can't be kept as a condition on c. State ind as a head with the cylinder as an argument: ind(A; d; δ′, c) : A[δ′, c], with the side condition of option 1 on c. That form is stable. With option 2 (no R1), the rule can stay as written.
- **D carries over** as its condition 2. The scan for gap marks and the bare object atom must be of A with opaque names tracked, so that unfolding can't bring one in.

This section reads the statement only. The soundness check of (CYL-ind) that condition 4 asks for is still to be done, by "Prove the whole kernel sound".
