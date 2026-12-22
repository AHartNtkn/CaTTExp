# (S-∀-nat): draft rule (2026-12-22, ledger S66) [proposed, not adopted; soundness check pending with "Prove the whole kernel sound"]

*This draft moves into spec §3.9 once it passes its soundness check. Context: `conservativity-reduction.md` §9, "Design after the fourth answer", and `design-decisions.md` §19. Reviews: `reviews/faithfulness-modulo-unfolding-check-2026-12-22.md`, `reviews/faithfulness-modulo-unfolding-attack-2026-12-22.md`, and the mark-judgment reading of 2026-12-22, and the soundness check (PR 2166), whose points are taken in below (§2).*

## 1. The rule

Let Let P have a ∀-clause "∀ δ : Π, s carries R", and let e be P-evidence for t.
  - *Parameter cylinders.* An invertible k-cylinder of parameters (k ≥ 1) is an invertible cylinder d of substitutions into Π, in the sense of (S-conj), every cell `inv` by evidence. It also carries, at each marked entry a : A^Q of Π, a comparison of Q-evidence: the evidence at the target end is joined to the conjugate of the evidence at the source end along d.
    - For a property Q the comparison is automatic.
    - For a proof-relevant Q it is part of the data: for each ∃-clause of Q, an `inv` cell between the projections, compatibly in every dimension.
    - Without it the rule is unsound: Q := ∃ Z : ⋆ with Z := ⊤ at one end and Z := μ(X) at the other.
  - *The rule, in every dimension.* For each k-cylinder d of parameters whose faces already have their comparisons, nat_k(e; d) is an R-comparison cylinder from conj(s(d); inst(e, ∂₀d)) to inst(e, ∂₁d), with the given lower comparisons as its faces. s(d) is s's action on d. The comparisons at identities, composites and inverses of parameter cylinders are the cases (C1)–(C5) of the same block, in each dimension. A single level is not enough.
  - *Canonicity.* At evidence built by (S-coh′), a certificate, a conjugation, a (DES) form, a Trunc filler, a witness intro, can, rel, cut or a gap form, inst(e, −) is computed (S-∀ above), and an `inv` computation cell can_k(e; d) joins nat_k(e; d) to the comparison that this computation gives (§2, fix 1). Nothing reduces. So nat is primitive only at neutral evidence: that of a marked variable, of (opq-mark), and their instances and projections.
  - *Meaning of a ∀-clause.* With this rule, a ∀-clause of a user scheme denotes a *natural* section of R over the space of parameters, not a plain product over instances.
    - In C and in the coinductively complete model, the two models that the kernel's soundness uses, every family over a space is natural, so nothing changes there. This is (S-conj)'s scope.
    - Theorem 9.5's generic reading (a product over instances) does not validate the rule. Neither do the Agda towers (`Schemes/Tower.agda`), which would need a natural ∀-component.
  - *Not derivable from the other rules.* (S-∀) instances are syntactic, so nothing else relates the instances at two parameters.
  - *What it is for.* With nat, inst(e, −) has an action along the comparisons that conversion produces. So the surface may convert inside the parameters of a ∀-instance (Q0.3; `notes/conservativity-reduction.md` §9, design decision §19).

## 2. Repairs from the soundness check and the mark-judgment reading

The soundness check (`reviews/`, PR 2166) admits the rule after repairs R1–R4. R2–R4 are fixes 1, 3 and 4 below. R1 is fix 0.

0. **R1: non-tower evidence only.** Every cell of a parameter cylinder is `inv` by evidence that uses no tower (no clock, no cyclic fixE). Cells invertible only through tower evidence are not equivalences in C, so naturality along them is not sound.
   - **≈'s own cylinders satisfy R1.** The cylinders that elaboration of A, U, D₀ and clause (ii) produces are coherence cells, `inv` by (S-coh′), and conjugates and (S-conj) transports of them. None uses a tower. So the design in `conservativity-reduction.md` §9 gets everything it needs from the restricted rule.
   - **Gluing.** In the gluing argument, a user scheme's evidence is read as a natural section, so (S-∀-nat) holds in the model.

1. **nat is a head with an `inv` witness, not a reduction.** nat_k(e; d) is a closed operation head, and its type is the comparison cylinder. So substitution stays syntactic: nat_k(e; d)[a := t] is nat_k(e[a := t]; d[a := t]). Canonicity is not a definitional equality. At evidence built by (S-coh′), a certificate, a conjugation, a (DES) form or a Trunc filler, a second head can_k(e; d) is an `inv` cell between nat_k(e; d) and the comparison that the computation of inst gives, in CaTT style. The canonicity sentence of §1 is to be read this way.
2. **Unfolding.** A neutral nat at (opq-mark) evidence becomes nat at computed evidence once o is unfolded. That is again a well-formed head application, so the unfolding theorem extends (fix 1 covers it).
3. **A finite bound.** A parameter cylinder of dimension k carries comparison data and the cases (C1)–(C5) up to dimension k, and the proof-relevant clauses of each Q down to the depth at which only property marks remain. Property marks need nothing. If a Q's proof-relevant marks refer back to Q (a cyclic proof-relevant scheme), the cylinder must carry, at those entries, target evidence of the form conj(d|_a; e_a), which needs no comparison. With this, every premise is a finite judgment.
4. **Joining Q-evidence is checked cells, not an equality.** At the target end, the join is a checked `inv` cell between the projections, carried by the cylinder. The kernel never compares two pieces of evidence.

## 3. Decision on (CYL-ind) (`parametricity-axiom.md` §3)

(CYL-ind) states induction on invertible cylinders instead of naturality. Given Γ, E_δ ⊢ A and d : A[δ, 1], it gives ind(d) : A with an `inv` computation cell ind(d)[δ, 1] ≅ d. **Decision: (CYL-ind) is the target rule, because it is the more general one (standard 4). (S-∀-nat) stays as its instance at A = the cylinders inst(e, δ) ⇝ inst(e, δ′), and it is what the §9 design uses.** It replaces (S-∀-nat) in the spec once the following four conditions are checked.

1. **R1 carries over.** The cells of c must be `inv` by non-tower evidence. Otherwise E_δ is not contractible in C, for the same reason that the soundness check gives.
2. **A must be invariant.** A may not mention gap marks or the bare object atom. Those do not move along cells (condition C2), so ind(d) would have no meaning there. With formers in A, ind needs exactly (E-act). So (CYL-ind) is sound in the scope where (E-act) is established, and it does not shrink that obligation.
3. **(C1)–(C5) by repeated induction.** This is argued, not checked. For a composite cylinder d·d′, induct on d′ first. At d′ = 1 both sides are ind(d) up to the computation cells, which gives (C4) at that level. Each higher level is again (CYL-ind) on the next cylinder, using only the computation cells of the levels below. This is the usual J argument for higher coherence. It still has to be checked in every dimension.
   - *Derived 2026-12-22 (`cylinder-induction.md` §3, argued, not independently checked).* Two changes to the sketch. The base case of the composite needs (C4) at the unitor, since 1·1 is not literally 1. The rule also needs a mark clause, d `inv` ⟹ ind(d) `inv`. Its §4 shows that (E-act) follows from the rule, so condition 2 is an obligation of the soundness check and not a premise.
4. **Soundness check.** A fresh check is needed of (CYL-ind) with conditions 1–2, in the natural-section semantics. It goes to "Prove the whole kernel sound" with the next reread.

Lax cylinders are excluded, as the proposal notes: there ind would reverse cells.

## 4. Repairs from the second check (`reviews/s-forall-nat-second-check-2026-12-22.md`, PR 2178)

The second check found three gaps, A–C. The rule stays out of the spec until a recheck passes. The repairs apply to (S-∀-nat) and, where noted, to (CYL-ind).

- **A. Comparison through ∀-clauses.** The Q-evidence comparison is defined by recursion on the clauses of Q:
  - at an ∃-clause, a checked `inv` cell between the projections (as in fix 4);
  - at a ∀-clause "∀ δ′ : Π′, s′ carries R′" whose R′ is proof-relevant, the comparison of the two instances at a generic parameter cylinder of Π′, which is again this definition one clause deeper;
  - at property clauses, nothing.

  This recursion ends at the clause depth of Q (fix 3's bound). If Q is cyclic through a proof-relevant clause, the recursion does not end. Those entries admit only target evidence of the form conj(d|_a; e_a), as fix 3 already says. This closes the ⊤ → 0 case. A Q whose only clause is a ∀ over a proof-relevant mark now needs a comparison at the generic cylinder. Applies to (CYL-ind) as well, in the definition of E_δ.
- **B. Closed evidence.** R1 becomes stable once every cell of the cylinder is `inv` by **closed** evidence: evidence with no hypothesis leaf (no `inv` variable), no opaque leaf (no (opq-mark) cell) and no tower. Substitution and unfolding preserve closed evidence, so a tower-sourced cell can no longer enter later.
  - ≈'s cylinders are closed. They are coherence cells, `inv` by (S-coh′), which has no leaves whatever is substituted, together with their composites and (S-conj) transports.
  - For (CYL-ind), the cylinder is an argument rather than variables in the conclusion: from Γ ⊢ c : δ ⇝ δ′, closed, with its comparisons, and Γ ⊢ d : A[δ, 1], it gives Γ ⊢ ind(c; d) : A[δ′, c]. The computation cell is ind(1_δ; d) ≅ d, and it is `inv`.
- **C. Lower comparisons are generated.** nat_k(e; d) takes no lower comparisons as data. Its boundary is the nat_{k−1} that the rule itself gives on the faces of d, and so on down. A face twisted by an automorphism can no longer be supplied. (CYL-ind) has no such data.
