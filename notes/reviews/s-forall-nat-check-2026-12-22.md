# Soundness check of (S-∀-nat) (spec §3.9, PR 2161)

2026-12-22, by "Prove the whole kernel sound", at the request of "Settle what the surface may identify". In house, argument level. It folds in the objections of "Settle the kernel mark judgment" (O1–O3 below).

## Verdict

**Sound in the coinductively complete model. In C, sound for parameter cylinders that are invertible in C, but not as stated** (§1). The canonicity row holds after three repairs (§2). Adopting the rule needs changes beyond the tower semantics (§3).

The rule can go in once R1–R4 below are applied:
- **R1.** Restrict parameter cylinders in C, or treat tower evidence separately (§1).
- **R2.** Make "reduces" an `inv` cell, not an equation (O1, O2).
- **R3.** Give a finite bound (O3).
- **R4.** Make the Q-comparison a checked `inv` cell.

## 1. Soundness

**The reading.** P-evidence e for t has a ∀-component. In a model M, it is a section of R over the parameter object Π(M). The rule says this section acts along invertible cylinders d of parameters, at every dimension, with the stated faces. That holds exactly when d lies in the **core** of Π(M), that is, when every cell of d is an equivalence in M. In that case a section over Π(M) restricts to a functor from the core, which is a space, and its action on paths, with all its coherences, is part of that functor. The data that d carries at proof-relevant marked entries (the Q-comparison) is what makes d a path in Π(M) and not only in the carrier. Without it, the ∃ Z : ⋆ example of the PR shows the failure. So:

- **The coinductively complete model: sound.** There, every cell that is `inv` by evidence is an equivalence, so every admissible d lies in the core.
- **C: sound only for d inside D.** In C, the inductive (∞,ω)-categories, a cell that is `inv` only by tower-sourced evidence need not be an equivalence (`kernel-soundness.md` §38.7 item (h); §12, Lemma T ⇒). Tower-sourced evidence means `clock` (INV-clock), cyclic fixE, entailment certificates into Inv, and evidence through them. A cylinder whose cells are `inv` only through such evidence is not a path in C, and a section need not transport along it. The PR's sentence "every family over a space is natural, so nothing changes there" needs d to lie in the space.
  - **Repair R1.** Either require that the cells of d are `inv` by evidence that does not go through tower forms, or read (S-∀-nat) in C as item (h) reads tower marks, relative to the syntactic certificate, and prove naturality along Inv-tower cells separately. The first option is simpler and loses nothing that conversion needs, since ≈'s comparisons are coherences and (DES) data (Q0.3).
- **Substitution stability.** It holds in both models, given R2. With "reduces" read as an equation, it fails in the kernel's syntactic sense (O1, below).

## 2. The canonicity row

**O1, adopted.** "nat_k(e; d) reduces to the comparison that this computation gives" is a definitional equality on terms, which standard 5 forbids. It also breaks syntactic substitution. Substituting a marked variable by a term with computed evidence turns the neutral nat(x; d) into nat(e_t; d), which would have to be the computed cell *syntactically*.
- **Repair R2.** nat is a closed head, at every evidence form. At each computed form there is an `inv` **computation cell** nat_k(e; d) ≅ (computed comparison). This is the pattern of BREP's computation cell per body.
- Substitution is then syntactic: nat(x; d)[x := t] = nat(e_t; d). The computation cell gives the link to the computed comparison.
- **O2** is the same point at (opq-mark): evidence_unfolds gets an `inv` cell, not an equation. C5⁺ is unaffected, because its corollary unfolds opaque definitions first, and unfolding sends nat at (opq-mark) to nat at the body's evidence.

**The list of computed forms is incomplete.** The row has to cover every evidence form, not only the five named. The missing ones:
- *(S-intro) witnesses:* (GRPD-intro), (TRUNC-intro), their (GLB) restrictions and (GRPD-intro-rel). inst is substitution of the generic witness, and nat is the witness term's action on d. That action is computed, because terms act on cylinders.
- *can, rel(p; e), cut(m; s), intro(e) and the gap-mark forms:* their R is a property, so nat is trivial (a mark).
- *(S-sub), substitution into a scheme-marked variable:* this is the neutral case, as the PR says.

**In the gluing**, C5⁺ rows 14–15 and §39.4's user-scheme row:
- The displayed component of a proof-relevant scheme must be read as a natural section over the glued parameter space, not by Theorem 9.5's product reading. That entry of the §39.4 table, "(b) per scheme, Theorem 9.5's hypotheses", has to be restated.
- Natural sections are closed under the limits and base changes of A §3, so (b) survives.
- (c′) holds for each clause above, through its computation cell.
- (d) transport along D: conj(c; e_c, e) needs nat as well. inst(conj(…), δ) is the conjugate of inst(e, δ), and nat(conj(…); d) is the pasting of nat(e; d) with the interchange of the two conjugations. That pasting is a coherence, so it is `inv`.
- The tower restriction R1 applies in the gluing as well, because the gluing is built over C.

**O3, adopted.** "Compatibly in every dimension", in the Q-comparison premise, has to be a finite judgment.
- **Repair R3.** State the bound: dim(d) plus the depth of Q's ∃-clauses. Above it, the compatibility cells compare comparisons of `inv` data, and these are contractible by (DES) uniqueness. That sentence needs a proof in the note. It is plausible but not written.
- **Repair R4.** The comparison is a checked `inv` cell, not an equality of evidence, for the same reason as R2.

## 3. What "natural ∀-component" changes beyond the tower semantics

1. **Theorem 9.5** (`mark-schemes.md` §9.5) has to be restated with natural sections, the final-coalgebra reading over the parameter *space*. Its closure arguments go through, since natural sections are closed under limits.
2. **§39.4's user-scheme row and C5⁺ rows 14–15**, as in §2.
3. **The (G-abs) criterion** (`kernel-soundness.md` §44.3). nat produces terms, so it has to pass. It does, by clause (a): it is the functorial action of the section that interprets e, built from e and d. Record this in §44.3's classification.
4. **The decision procedure and the Rocq encoding.** nat_k is one schema per k, like LIFT_k. Its premises are finite only with R3.
5. **The Agda towers** need a natural ∀-component, as the PR says.
6. **(S-conj) is not subsumed.** It conjugates along cylinders of the carrier, and nat acts along cylinders of the parameters. Both are kept.
