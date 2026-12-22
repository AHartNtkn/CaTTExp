# Check of the repair for variables declared `inv` (closed binders, §10)

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams", ledger S79. Object: `conjectures/closed-binder-translation-verification.md` §10. Argument level. The mark verdicts of §2 were run in `kcheck`. No Agda.*

**Verdict.**
1. The repair is **right for the response's signature**: CaTT operations, inverses and laws, with unmarked bound variables. One point has to be stated (§1).
2. It **does not extend to the kernel's mark rules**, and no other choice of pattern would. The kernel has mark rules with alternative premises, such as (INV-fac) on a Gray cell with two positive factors. For these, no strict translation exists whose stored data are marked over parameters with `inv` entries (§2).
3. There is a simpler repair that covers both cases: type the stored data up to marks, and check the marks at each occurrence (§3).

## 1. The repair in the response's signature

There a coherence is inv always, or exactly when all its top cells are inv, so a demand passes down as a fixed conjunction. Points checked:

- **The cut.** Whether a subtree is ambient and whether its position is demanded are both read from the retained structure above it. Substitution changes neither. So the cut pattern is stable.
- **The equations.** With p `inv` and p = t, the witness value of t is marked. The root of t is rigid and only one rule applies to it, so the demanded sub-values are marked too. Two holes for equal ambient subterms, one demanded and one not, are equated only if typing forces it, and then both become `inv`.
- **Termination.** Marks only grow and each solving step removes a variable.
- **To state.** Once parameters can be `inv`, the arguments of a retained inner head at its `inv` parameters are always demanded positions, even when nothing asks for a mark on the head itself. The typing of ρ requires it. §10 lists only demands that pass through a marked position.

## 2. Rules with alternative premises: no strict translation

Take a : f ⇒ f′ : x → y and b : g ⇒ g′ : y → z in the ambient context, a bound arrow h : z → X, and the body

  d = (a ⊗ (b ▹ h))⁻ˡ.

It mentions h, so it is not ambient. It is well formed when a is inv or when b is inv, by (INV-fac). `kcheck` accepts both cases and rejects the case with neither mark. (Test: `inv_l(ich(a, whiskR(b, h)))` over the definitions of vignette 08.)

**Proposition.** Suppose closed occurrences store data D over a parameter context P, D is typed over P with its marks, and P's marks are declared on variables. Then no translation C has ‖C t‖ = t and C(t[σ]) = (C t)[Cσ] on both derivations below.

*Proof.* Let Γ₁ mark only a, Γ₂ only b, and Γ₁₂ both. Let t_i be Λ of d over Γ_i. The substitutions u_i : Γ₁₂ → Γ_i that rename nothing are typed, and t₁[u₁] = t₂[u₂]. So C t₁ and C t₂ have the same label (P, D*), since substitution acts on arguments only. Let ρ_i be their parameter arguments. By ‖C t_i‖ = t_i, D* is (a* ⊗ (b* ▹ h))⁻ˡ with a*[ρ_i] = a and b*[ρ_i] = b. A term whose instance is a variable is a variable, so a* and b* are variables of P. If P marks a*, then ρ₂ is not typed, because a is unmarked in Γ₂. If P marks b*, then ρ₁ is not typed. The same argument excludes any other mark (`ps`, `grpd_k`) on the variables of P that map to the variables of d, because neither Γ₁ nor Γ₂ has one. So D* is not marked over P. ∎

**Where this breaks §10.** "The witness justifies each step" fails: the witness may satisfy either premise. Choosing the first premise that holds reads the witness, and the choice changes under a substitution that makes an earlier premise true. Demanding all premises rejects valid terms. The same happens for (INV-fac) against (PS-fac), (OBJ-k) and (OBJ-seg), and for "x_j ps" against "g inv" in (OP-ps).

## 3. Repair: check marks at the occurrence

Types do not depend on marks. The type of t⁻ˡ is read off t, and `inv` is a judgment on t. So:

- **Labels.** Type the stored data D* over P *up to marks*: every rule is used, but a missing mark is not an error. P has no mark entries.
- **Occurrences.** An occurrence with arguments ρ is well formed when, in addition, the instantiated data D*[ρ⁺] satisfy all their mark requirements in the ambient context extended by the telescope. This includes inner heads, whose data are checked at their own instantiated arguments.
- **The factorization lemma** then cuts every maximal ambient subtree and ignores demands. Both the response's "keep the outer operation at a demanded position" and §10 become unnecessary. All decisions read the unmarked pattern, so naturality is the unmarked case, already checked.

Why it works:
- *Substitution.* Marks are stable under typed substitution, and D*[ρ⁺][u⁺] = D*[(ρu)⁺]. So a well-formed occurrence stays well formed.
- *Section of erasure.* D*[ρ⁺] is the translated body itself, so the check at the occurrence is the premise that the open derivation already has.
- *Presupposition.* The output instantiated at ρ consists of copies of D*[ρ⁺], whose marks have been checked, and generated heads on those data. The demands of generated heads are on the marked input or on heads with an intrinsic mark, as before.
- *The mark of a head.* For Λ, (LAM-inv) reads the instantiated body. This is what the response already does.
- *Decidability.* The check is a finite recursion over the instantiated data.

**Equivalent form.** Store with the label the monotone formula, in the marks of P's variables, that the mark rules compute from D*. In the example it is "a inv or b inv". An occurrence evaluates it at ρ. The formula is computed once per label, so this avoids re-reading the data at every occurrence. It is the better form for the checker, and the first form is simpler to prove correct.

**Cost.** A label alone no longer guarantees that its data are marked, so a closed head is not "valid once and for all". Its validity needs a side condition on ρ. This is a weaker form of CaTT's closed heads, although the condition is still local and decidable. The alternative is to give up strict commutation for bodies whose marks rest on alternative premises.

## 4. Not covered

- **Bound variables declared `inv`.** §3 allows them in the data. But the response's exemplar for declarations uses the arrow L_i(p_l ; x) : B_l → B_i. For a marked x : X_l → X_i its mark needs p_l ; x to be inv, and no rule gives that. So the exemplar, and the declarations that rely on it, need a different argument there. This belongs with item 2 of `closed-binder-stored-outputs-2026-12-22.md` §6.
- **Evidence at premises (§3.7).** A premise met by written evidence adds data to the occurrence. §3 should extend, with the evidence stored and factored like other data, but I have not checked it.
- **`LiftPD`'s guard.** It type-checks the generic output with the kernel's checker, marks included. Under §3 that check has to ignore missing marks, and the marks are checked at the occurrence.
