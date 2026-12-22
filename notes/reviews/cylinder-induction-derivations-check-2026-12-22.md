# Independent check of `cylinder-induction.md` §§2–4 (ledger S89(a))

*Thread "Build comparison cells for closed binders", 2026-12-22. Checked version: main after PR 2191 (with `uinv` and §4 on opaque definitions). Soundness of the rule (S89(b)) is not checked here. Level: argument, like the note.*

**Verdict: CORRECT WITH FIXES.** The structure holds: Lemma 4's pairing and Theorem 5's induction are right, and Theorem 7 is right as stated. There are three gaps to fix:
- Lemma 3's proof is wrong as written, but it can be repaired with the rule's own instances (F1).
- Lemma 4 leaves two steps implicit (F2).
- The claim about BREP at a change of Δ is stronger than what is shown (F4).

## 1. What was checked and holds

**Lemma 1.** Both parts hold.
- (1): the inner term at the base of E_n is built over Γ, E₁, …, E_{n−1} by the induction hypothesis, applied to the type A[δ_n, 1]. Its value at the base of the earlier telescopes is literally A[p], so no literal-equality step is hidden.
- (2) follows by (CYL-ind-inv).
- `uinv` makes the generic points of the earlier E_i admissible as instances.

**Lemma 4, the pairing.** I checked it in general, not only at n = 2, 3.
- *Every simplex is paired exactly once.* The simplices that contain n are in bijection with the pairs (S, S ∪ {n−1}) where n−1 ∉ S, starting with S = {n}.
- *The faces of the filler come first.* Let F = S ∪ {n−1} have dimension k. Its faces are:
  - the face without n, which lies in Θ_{n−1};
  - the face without n−1, which is S itself;
  - for each other vertex v, the face (S − {v}) ∪ {n−1}. That is the filler of a pair whose S has lower dimension, so ordering by dimension puts it first.
- *S has the right orientation.* In S ∪ {n−1}, the vertex n−1 is in position k−1, the second from last. In the oriental O_k, the face d_j lies in the target exactly when j ≡ k−1 mod 2. For example, d₁ in O₂, and d₀ and d₂ in O₃. So S is always in the *target* of the filler, once, as E requires: the free entry is the end of the cylinder.

**Theorem 5.** The induction holds given Lemma 4. The table's rows (C1), (C2′) and (C5) are correct. In particular, the (C4) row is a direct instance of (CYL-ind), on the telescope of cylinders with fixed ends. It does not depend on Lemma 4, and the repairs below use it.

**Lemma 2 and `uinv`.** The type A at dimension n > 0 mentions ind at the generic c, for the faces. That is well formed only because the cells of c are `uinv`. So PR 2191's addition is needed, and it is sufficient for this lemma. "A face shared by two others gets the same term both times" holds literally, provided the lid lemma's output is a function of its input. Lemma F is a construction, so it is.

**Theorem 7 (opaque definitions).** Correct as stated. Parts 1, 2 and 5 use only Lemma 2 and Lemma 6, not Lemmas 3–4, so they are independent of F1 and F2.
- *The body is never read.* Lemma 2's construction reads the type of o and its head name. At dimension 0, d is 1_{o[σ]}. At higher dimension, d comes from the lid lemma on the faces' actions.
- *Well-formedness.* The type A mentions o at the generic point δ′ of E_σ. That is well formed because Π := Δ_o is a marked telescope, so δ′ carries Δ_o's marks, with its Q-evidence as telescope data.
- *Lemma 6.* At a ∀-clause, Cmp_R over a generic `uinv` cylinder of parameters is a (CYL-ind) instance. Its base is reflexivity for R, which has smaller clause depth. The induction is well founded exactly when no scheme is cyclic through a proof-relevant clause, which is what S89(e) leaves open.
- *Part 2.* It moves Lemma 6's comparison along κ. That is a (C4)-type step on an evidence cylinder, and it is again a direct instance of the rule.
- *Part 4.* Unfolding is a substitution under ind, so it is literal. The joining is Lemma 1(2) over the single telescope E_σ. It needs the other action, for example the export b ⊗ P, to be given as a term at the generic `uinv` cylinder. An export defined for `inv` variables is such a term, since `uinv` gives `inv`.

  Part 3 and the higher cells of part 4 go through Theorem 5, so they inherit F1 and F2.

**So Theorem 7 does settle conversion inside opaque arguments without generated exports, under three conditions:** the cylinder is unconditional, a comparison is given at each proof-relevant entry, and the scheme is not cyclic. The note lists the remaining items: S89(e), and whether the surface's conversions supply the comparisons (`s-forall-nat-draft.md` §5.4).

## 2. Fixes

**F1. Lemma 3's proof does not work as written (blocking for Lemma 3; repairable).**

The proof joins the identity of Θ to the constant map at p′ by Lemma 1(2), and then says that Lemma 1(2) "joins that loop to the identity". That step fails. Lemma 1(2) compares two sections over Θ that agree at p. The loop γ[p′] : p′ ⇝ p′ is a closed cylinder, and nothing in the lemma relates it to 1. The proof also says that "A acts along it by Lemma 2", but Lemma 2 gives actions of terms, not of types.

*Repair.* It uses only the rule, cylinder composites and inverses, and the (C4) row.
1. Take any cylinder γ : p ⇝ θ over Θ, where θ is the generic point. It is built entry by entry by Lemma 1(1), like the boundary in Lemma 2.
2. Put γ″ := γ[p′]⁻ ∗ γ, a cylinder p′ ⇝ θ over Θ.
3. Put a := ind(A; d; θ, γ″), using (CYL-ind) on E_{p′} over the telescope underlying Θ.
4. Then a[p′] = ind(A; d; p′, γ[p′]⁻ ∗ γ[p′]) holds literally.
5. The cancellation cell Z : γ[p′]⁻ ∗ γ[p′] ⇛ 1 is unconditional. The (C4) instance of the rule along Z, followed by κ_d, gives a[p′] ≅ d.

The retract case is the same, using the cylinder ε : s ; r ⇝ id at p′.

The lemma's statement is unaffected. The repair needs γ[p′] and Z to be unconditional. They are, because they are built from ind terms (by (CYL-ind-inv) at unconditional d) and from coherences.

**F2. Lemma 4 leaves two steps implicit (wording, with a lemma to state).**
- *Retracts at every step.* Lemma 3 treats a retract of one telescope Θ. Lemma 4 makes a retract at each pair and stacks them. The step that turns a tower of such retracts into a retract of one iterated E-telescope needs to be stated. At each step, the later steps are pulled back along the earlier sections, and the comparison cylinders are combined by composition. Each step is of the same kind as F1's.
- *Which entries are `uinv`.* The cells of each c_{ij} and the fillers must be `uinv`, since they are the bound cylinders of the E's. The base points then have to be unconditional: the composites c_{i,n−1} ∗ c_{n−1,n}, identity fillers, unitors, and the inverses used in the retractions. They are, but the note should say so in Lemma 4, not only under "What it uses".

**F3. The composite base case: the unitor is used, through Lemma 3 (wording).**

"The step that needs care" says that the simplex telescopes avoid the use of (C4) at the unitor. They do not avoid it. They move it.
- The iterated E-structure of Θ_n has its base at the point where c_{in} is the composite c_{i,n−1} ∗ c_{n−1,n}, ending in 1 ∗ 1. At o_n, c_{in} is literally 1.
- Lemma 4 reaches o_n through Lemma 3, along a cylinder from that base to o_n whose components are the unitor 1 ∗ 1 ⇒ 1 and further coherences.
- So the unitor enters as a (C4)-type step inside Lemma 3, as in F1's repair. This is harmless, because that step is a direct instance of the rule, so there is no circularity. The sentence should say where the unitor is used, rather than that it is not.

**Literal equalities (one more, minor).** The (C3) row reads N₂ at the identity filler as a cell N[c] ∗ N[c′] ⇒ N[c ∗ c′]. For F whose type depends on δ, a cylinder-of-cylinders over the filler is built with the filler's whiskers (spec §5.3.1). At the identity filler, the whiskers by 1 are not literally identities. Composing with the unitor coherences gives the stated cell. Those coherences are unconditional, so this is wording only.

**F4. BREP at a change of Δ: settled only for changes through parameters (the claim is too strong).**

The uniqueness paragraph says the result "would settle the open (C3)–(C5) entries for BREP at a change of Δ in `kernel-soundness.md`". The argument applies only to an action given as a term over a generic cylinder of a telescope Π over Γ. There are three limits.
1. **Changes under the binder are not covered.** The changes of Δ in `r222-full-kernel.md` §3.6 let A_d differ from A′_d by ≈ at subterms that mention earlier *bound* declarations: step 1 transports a bound d₀ to its conjugate e(d₀). Δ and Δ′ are then not two points of one telescope over Γ, because there are no universes. So the comparison c_{s,R} is not an action along a cylinder that (CYL-ind) can induct on, and the uniqueness paragraph does not reach it. Its (C3)–(C5) stay with §3.6's own argument (F1, F2 and the contractibility reason there).
2. **What is covered.** A change of Δ in which A_d ≈ A′_d varies only the maximal ambient subterms (the parameters of the canonical closing, `conjectures/closed-binder-declaration-choice.md`) is a cylinder in those parameters. For such a change, ∀Δ.Φ is a closed head over Γ, Π, so Lemma 2 and Theorem 5 give its coherent action directly. No hand-built action is needed, and the uniqueness paragraph is not even used. This covers changes of Δ along unconditional cylinders only. A change along an `inv` hypothesis, such as X ≃ X′ in Γ, is excluded.
3. **It is for a kernel with the rule.** The cells come from ind. In the current kernel, the row in `kernel-soundness.md` §42.4 ("BREP-form, at a change of Δ") stays open until (CYL-ind) is adopted. Even then it stays open for item 1's changes and for changes along `inv` hypotheses.

*Fix:* replace the sentence with "This settles (C3)–(C5) for BREP at a change of Δ through its parameters along unconditional cylinders, for a kernel with (CYL-ind). Changes under the binder, as in `r222-full-kernel.md` §3.6, and changes along `inv` hypotheses are not covered."

## 3. Consequence for comparison cells of closed binders

With canonical closing (R11), every occurrence of a closed binder is a closed head applied to its ambient subterms.
- **What the rule would give.** If (CYL-ind) is adopted, Lemma 2 and Theorem 7 give these heads coherent actions along unconditional cylinders of the ambient subterms, without reading the declaration. R11's L1 makes those actions stable under substitution literally: closing a substituted body gives the same head with substituted parameters. The marks factorization (`rocq/Closing/Reading.v`) gives the marks at both ends. So comparison cells between two occurrences that differ by such a change would no longer need to be built by hand.
- **What still needs hand-built comparison cells.** Changes in the pattern under the binder, such as a conversion of a subterm that mentions bound variables, and changes along `inv` hypotheses or towers.
- **What is unaffected.** The choice of declaration (R11's L1, L2 and L3) is literal syntax, so the rule has nothing to say about it.
