# (S-∀-nat): draft rule (2026-12-22, ledger S66) [proposed, not adopted; soundness check pending with "Prove the whole kernel sound"]

*This draft moves into spec §3.9 once it passes its soundness check. Context: `conservativity-reduction.md` §9, "Design after the fourth answer", and `design-decisions.md` §19. Reviews: `reviews/faithfulness-modulo-unfolding-check-2026-12-22.md`, `reviews/faithfulness-modulo-unfolding-attack-2026-12-22.md`, and the mark-judgment reading of 2026-12-22, and the soundness check (PR 2166), whose points are taken in below (§2).*

**§5 does not pass its soundness check as written (2026-12-22, `reviews/cyl-ind-check-2026-12-22.md`); see §5.8.**

**Merged into spec §3.9 on 2026-12-22** (with PR 2167). §6 is the final statement as merged. §5 is its derivation and record: (CYL-ind) as the rule, with (S-∀-nat) derived from it. §§1–4 keep the earlier form of (S-∀-nat) and the repairs that led to §5.

## 1. The rule

Let P have a ∀-clause "∀ δ : Π, s carries R", and let e be P-evidence for t.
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

## 5. Current statement: (CYL-ind), with (S-∀-nat) derived

This section supersedes §§1–4. It is the one statement to check and encode. It takes in the second check (A–F), the recheck (`reviews/cyl-ind-recheck-2026-12-22.md`, PR 2189) and the soundness check (`reviews/cyl-ind-check-2026-12-22.md`, PRs 2190 and 2194).

### 5.0 No tower restriction: the comparison and the decision

Three reviews found the same defect. The first restriction, R1 (cells `inv` by evidence with no hypothesis leaf, no opaque leaf and no tower), forbids variables. So A cannot mention ind at the variable cylinder c. Then the higher levels are ill formed: nat_k for k ≥ 2, (C1)–(C5), the comparisons at ∀-clauses, and the laws in `cylinder-induction.md`. Only level 1 survives. The opaque exception fails for exports too, because their cells are `inv` through their marked arguments. There are two repairs.

**Option 1: a second mark `uinv`** ("`inv` by evidence with no tower"). This is proposed by "Find unbiased rules for the kernel" and "Review the Rocq port", and the recheck calls it `inv°`.
- *Cost.* One new mark in the whole kernel. Variables and interfaces carry it, substitution must respect it, and every closure rule must say whether it preserves it.
- *Models kept.* C taken absolutely, for every rule that uses the mark.
- *Consistency.* (S-conj) is adopted and checked, and it already takes cylinders `inv` by any evidence, towers included. It would have to be cut back to `uinv`, or the kernel would be sound for (S-conj) but not for its generalization. The same holds for the other rules that already accept tower-sourced `inv` (`kernel-soundness.md` §38.7, item (h)).

**Option 2: no restriction.** Cylinders are `inv` by any evidence. The soundness check recommends this.
- *Cost.* No new mark and no new rule.
- *Models kept.* The coinductively complete model, and C read through the marked gluing. That is exactly the scope that (S-conj) already has (spec §3.9, Status). The soundness check finds (CYL-ind) sound in the coinductive model, and in C for the kernel without tower-sourced cells.
- *What already fails in C.* Tower-sourced `inv` is not an equivalence in C taken absolutely (Lemma T ⇒, §38.7). This already affects (S-conj), entailment certificates into Inv, cyclic fixE projections and (INV-clock). The kernel handles them in the marked gluing: by §39.6 (checked, with A1–A4 applied), the displayed cell over a tower-sourced `inv` cell is an equivalence.

**What canonicity and conservativity need.** For canonicity, either option needs only the comp cells and computed instances, and nothing reduces. Conservativity (Q1) is proved in the marked gluing. There, every displayed `inv` cell is an equivalence (§39.6), so the displayed E_δ is a based path space and is contractible, under either option. Option 1 would also have to check that the mark is preserved everywhere.

**Decision: Option 2.** Existing adopted rules are already unrestricted on tower evidence and are sound only in the gluing. Option 1 would therefore mean cutting back (S-conj) and the item (h) rules. Option 2 gives (CYL-ind) the same scope as (S-conj).

**What would overturn it:**
- (i) The displayed version of ind fails in the gluing where (S-conj)'s holds. This is the next check, and §1 of the soundness check is the argument for it.
- (ii) §39.6 is withdrawn, which would break (S-conj) too.
- (iii) The project needs a model where `inv` cylinders are not paths, such as C taken absolutely. Then Option 1 is needed, for (S-conj) and ind together.

### 5.1 Cylinders and the comparison judgment

**Cylinders.** A k-cylinder c : δ ⇝ δ′ of parameters of Π is a cylinder of substitutions, all of whose cells are `inv` by any evidence. It may be a variable.

**Comparison of evidence** (the soundness check's repair (iii)). For a proof-relevant scheme Q, a cylinder c : a ⇝ a′, and Q-evidence e for a and e′ for a′, there is a judgment q : e ≈_c e′.
- It can be declared in a telescope.
- It has one introduction rule, refl_e : e ≈_1 e.
- Its reading is a path over c in the space of Q-towers, with ∀-clauses read as natural sections.

The clause-by-clause comparisons are not data. They are derived from refl by (CYL-ind): the `inv` cells between ∃-projections, and at ∀-clauses the comparison of instances, which is (S-∀-nat). So there is no recursion on Q's clauses, no depth bound and no special case for cyclic Q. A bare clause "Z carries R′" is a ∀-clause over the empty telescope.

**Which entries need a comparison** (attack on (CYL-ind), PR 2221). At each entry marked by a **user-defined** scheme, a cylinder carries such a comparison. This includes schemes certified as properties. A property certificate may rest only on the intended semantics, and then the gluing has no argument that the evidence at the free end is determined. Without the comparison, ind could give an `inv` that the gluing cannot justify.

Only the built-in schemes need no comparison: Inv, Ps, and the defined Grpd_k and Trunc_n. Their uniqueness is proved, not certified. For a user property scheme the comparison is cheap, because refl and (CYL-ind) supply it whenever the certificate's uniqueness is argued in the gluing.

**Projections at ind evidence.** When A is a judgment of evidence, so that ind(A; d; δ′, c, q⃗) is Q-evidence, its projections and instances are defined to be ind of the projected or instantiated families. This follows (S-proj) at conj evidence (`mark-schemes.md` §9.6).
- At an ∃-clause i, πᵢ(t; ind(A; d; …)) := ind(Aᵢ; πᵢ(d); …), where Aᵢ is the type of the i-th clause cell over E_δ.
- At a ∀-clause, inst(ind(A; d; …), δ″) := ind(A_∀; inst(d, δ″); …).

These are definitions of terms, as at (S-coh′) evidence, not equalities. comp gives the cell between them and the base at (δ, 1, refl⃗). Projections are heads only at neutral evidence.

**Second introduction rule, (≈-coh)** [**withdrawn, 2026-12-22**: not adopted, per `reviews/approx-coh-check-2026-12-22.md` (PR 2233). Its ∀-clause argument misread (S-coh′), which does not cover ∀-clauses (`mark-schemes.md` §9.1). If ∀-clauses were admitted, it would fail at telescopes that are not pasting contexts, by an Eckmann–Hilton choice. It would also need a version at every level, with a law for its clause cells. Use §5.8 instead. The text below is kept as a record; originally proposed; `reviews/cyl-ind-check-2026-12-22.md` §11, PR 2202]. My earlier guess that conversion needs no such rule was wrong. In the r7 counterexample, a₀ (a composite) and a₁ (an identity) are related by clause (ii), and each carries its own (S-coh′) evidence at an entry marked by a proof-relevant Q. refl and ind give conj(c; cohS(a₀)) as evidence for a₁, but nothing compares that with cohS(a₁), so the r7 case would come back.

*Rule.* Let c : a₀ ⇝ a₁ be a coherence between cells that both pass the generic check for Q. Then (≈-coh) gives cohS(a₀) ≈_c cohS(a₁).

*Why it should be sound.* On both sides, every clause cell is a coherence chosen from a contractible space. The comparison is a path between two points of a contractible space of towers over the path c.

*∀-clauses.* For (S-coh′) evidence, inst(cohS(a), δ) is again a coherence, over the scheme's context extended by δ. Q's parameters Π are the same on both sides. So the ∀-instances on both sides lie in the same contractible family over c × δ, and as far as I can see no extra condition is needed. This holds only if the generic check builds every clause cell, ∀-instances included, as a coherence of a pasting context. That is how (S-coh′) is stated, and it is the point to check.

*Owed.* The soundness check of (≈-coh), including the ∀-clause argument above.

**(≈-coh) can be derived instead [argued, checked 2026-12-22; `cylinder-induction.md` §5].** As a rule it would also need laws at every level, and a law that ties its clause cells to the coherences between them. Neither is needed if (S-coh′) is stated only at the generic identity 1_u, where its check is made anyway, and the evidence of a coherence κ : p ⇒ q is defined as conj along κ of the evidence of 1_p. Then a₀ and a₁ carry transports of one piece of evidence, and refl and (CYL-ind) compare them, with all higher levels. The judgment ≈ itself is needed at every level (§1 there).

### 5.2 The rule

**(CYL-ind)**
- *Telescope.* E_δ := (δ′ : Π, c : δ ⇝ δ′, q⃗), where q⃗ is the comparisons of §5.1 at the proof-relevant entries.
- *Premises.* Γ ⊢ (δ′, c, q⃗) : E_δ. Γ, E_δ ⊢ A, so A may mention ind at the variables. Γ ⊢ d : A[δ, 1_δ, refl⃗].
- *Conclusion.* Γ ⊢ ind(A; d; δ′, c, q⃗) : A[δ′, c, q⃗].
- *Computation.* comp(A; d) : ind(A; d; δ, 1, refl⃗) → d is an `inv` cell. When A is a judgment of evidence, comp is instead a comparison ≈_1. Nothing reduces.
- *Marks.* ind(…) carries every mark that d carries, `inv` and user schemes included.
- *Range of A.* Cell types, mark judgments, comparison judgments, and cylinders of these.
- *Side condition, stated relative to the entries of E_δ.* The forms of A that depend on δ′, c or q⃗ must not be gap marks or the bare object atom (C2). Opaque names are tracked through their interface. Forms that do not depend on these variables are unrestricted, so substitution cannot break the condition. It is decidable.

(E-act) is **not** a premise. The rule implies it: take A := (t[δ] → t[δ′]) and d := 1. Soundness instead needs (Core) of the soundness check §5: each former's interpretation is natural on the core of its parameters. The two weakest rows there are BREP with an open body and the ∀-clauses. (E-act) thereby turns into the soundness of this rule, former by former.

No lower comparison is supplied as data. Lax cylinders are excluded.

### 5.3 (S-∀-nat) and (S-conj) derived

Let P have a ∀-clause "∀ δ : Π, s carries R", with P-evidence e.
- **Level 1.** A₁(δ′, c, q⃗) := the R-comparisons from conj(s(c); inst(e, δ)) to inst(e, δ′). Its base point d₁ comes from comp for conj, below. Then nat₁ := ind(A₁; d₁; …).
- **Level k.** A_k has as faces the derived nat_{k−1} at the faces of c, which are ind at variables. This is now allowed. Its base point is the identity conjugated along comp at level k−1.
- **(C1)–(C5)** are instances of ind, not further heads. Their types are the A_k at the composite, identity and inverse cylinders.
- **Canonicity.** At computed evidence, the computed comparison and nat are joined by ind at the type of comparisons between them, with base point comp. The can_k need not be rules, since both sides restrict to the reflexive comparison at (δ, 1).
- **(S-conj)** is ind at A := Q-evidence for the target, so conj(1; e) ≈_1 e is comp. That closes §9's item (b), reflexivity of the (S-conj) transport.

### 5.4 ≈'s cylinders, and clients that use names

The conversion cylinders of A, U, D₀ and clause (ii) are coherences. They are `inv` by (S-coh′), and so are their composites and transports. They are at fixed evidence, so the comparisons at their entries are refl. They qualify.

Cells used by name also qualify, whatever their evidence. That covers exports o ⊗ P and ind at o's name.

### 5.5 Interface entry, checked at admission

A definition o with body b records that b has no C2 form at positions that depend on its arguments. That is the one flag "o acts", decidable by scanning b. No flag for unconditional evidence is needed.

### 5.6 Consequence for action exports

ind at o's name gives o's action along every `inv` cylinder without reading b. For a term t that mentions o, t(c) := ind((t[δ] → t[δ′]); 1; δ′, c, q⃗).
- So conversion needs **no** exports. This was checked on the Paths client by the recheck: transport, unit, src, tgt, D² and functoriality come from 4 inductions in the client's own term, and 0 exports are needed. Only the base points were checked by name, because kcheck has no ind.
- Exports remain only as a library feature, for actions along lax cells. design-decisions §19 keeps their design for that use.

### 5.8 Plan: (S-coh′) only at 1_u, with transport elsewhere (`cylinder-induction.md` §5, Theorem 9, PR 2218)

**Decision (2026-12-22): adopted as the target, replacing (≈-coh)** (`reviews/approx-coh-check-2026-12-22.md`, PR 2233). refl is the only introduction rule for ≈_c. The checker's findings:
- **Theorem 9 holds at argument level, given (CYL-ind).** One fix to its item 3: the lid uses κ's (DES) inverse. So the lid is joined to the coherence by an `inv` cell through (DES) heads, not by a coherence. Conversion needs only `inv` cells, so nothing breaks.
- **Item 2 (Inv stays primitive)** is agreed. Ps is out of scope anyway.
- **Item 3 (scope)** is only nominal. Every conj step is tower-free, so the evidence is sound in C, in the coinductive model and in the gluing. Only models that are not complete are lost.
- **Counterexamples.** Round 1 is blocked: a₀ and a₁ both carry transports of coh₁(d), and Theorem 9.2 compares them. Rounds 2–4 are unaffected, and (D) still holds.
- **Nothing on the conservativity side needs (S-coh′) in its present form.**

*Still held for the spec:* the move waits for the owed items of §5.7, above all the gluing case for ind. When it is made, the edits are: spec §3.9 (S-proj) and (S-coh′) text (as (S-coh₁) at 1_u), the canonicity wording, the Agda `cohS` and the Rocq `Tower.v`.

**The change.** (S-coh′)'s generic check stays as it is, but it now concludes evidence only at the generic identity 1_u. For a coherence κ : p ⇒ q of the coherence case, its P-evidence is defined as conj along the cylinder from 1_p to κ (sides 1_p and κ, with the unitor as filler) of the evidence at 1_p. Then refl is the only introduction rule for ≈_c, and (≈-coh) becomes a theorem.

**What uses (S-coh′) evidence at coherences other than identities, and what each needs:**
1. **Spec §3.9, (S-proj).** At (S-coh′) evidence, a projection is defined as the recipe's clause cell, which is a literal coh. After the change, it is the projection at conj evidence, a transported clause cell, as in `mark-schemes.md` §9.6 for proof-relevant schemes. This changes the text of the rule. Terms that used the coh as a literal head now see a term joined to it by an `inv` cell. In the kernel nothing compares terms up to anything but syntax, so this is a change of terms, not of power.
2. **Inv itself must stay as it is.** The cylinder from 1_p to κ has cells that are `inv` by (COH-inv) and by can (spec §3.3, line 98). If the Inv evidence of a coherence were itself a transport, the definition would be circular. So the change applies to user schemes and Ps only, and (COH-inv) and (OP-inv) stay primitive. `kernel-soundness.md` §46's derivation (cells `inv` "by can, by cert(…) and by (S-coh′)") is checked against this.
3. **Soundness scope.** Today (S-coh′) evidence is covered by Theorem 9.5, in every model of the unmarked kernel (`mark-schemes.md` §9.1, and Theorem 9.5's step at line 348). After the change it is (S-conj) evidence, so it has (S-conj)'s narrower scope, models where `inv` cylinders are paths. At these cylinders all cells are `inv` by (COH-inv) and can, with no tower, so §46.1's failure in C does not arise. The scope still has to be stated as "C for tower-free cylinders". This is a real cost, and the reviewers should weigh it.
4. **Agda and Rocq.**
   - `Gray/MarkSchemes.agda` builds `cohS` at every coherence.
   - `rocq/Schemes/Tower.v` uses (S-coh′) as a certificate source.

   Both have to be re-encoded, with cohS at 1_u and conj elsewhere. That goes to "Settle the kernel mark judgment" once the change is adopted.
5. **`chosen-cells.md`, the schemes row.** Projections at two pieces of evidence for one t: under the change, coherence evidence at κ is unique by construction. The row's "not related" becomes "related by ind" for coherence evidence.
6. **§9 of `conservativity-reduction.md`.** The r7 cases (lines 535–642) use (S-coh′) evidence at a₀, a composite, and at a₁ = 1_d. Under the change, both are transports of the evidence at 1_d, so round 1's comparison is refl plus (CYL-ind). This simplifies those cases rather than breaking them. The collapse lemma concerns conversion cells, not clause cells, so it is unaffected (§5.7).
7. **Canonicity, §5.3.** "At (S-coh′) evidence, inst is computed" becomes "at conj of evidence at 1_u". That is computed too, so nothing changes.
8. **spec §3.9, line 327.** There, (S-coh′) does not apply at p = 1_X because a clause cell is former-level. That case is unchanged, since it is already about 1_X.

**Fallback:** if Theorem 9 fails its full check, there is no adopted alternative, since (≈-coh) is withdrawn. Its per-level form with the clause-cell law (`cylinder-induction.md` §5.1) would then be the thing to attempt, restricted to pasting telescopes.

### 5.7 Owed

- **If (S-coh′) is restated only at 1_u** (the derivation added after (≈-coh) in §5.1, PR 2218), then the clause cells of coherence evidence are only *joined* to coherences, not literally coherences. As far as I can see, no current use needs them to be literal:
  - the collapse lemma is about the conversion cells κ, not about clause cells;
  - elaboration of ≈ needs only a cell between a derived inverse and the coherence inverse, and the join supplies it;
  - canonicity of inst at (S-coh′) evidence then yields transports of the clause cells at 1_u. These are computed, so §5.3 still applies.

  To check when S89(f) is decided: the spec §3.3 rules that read (DES) inverses of coh cells as coh, and the r7 clause (ii) cases, in Rocq (`rocq/`).

- The gluing case for ind, which is overturn condition (i), building on §1 of the soundness check.
- (Core) for the two weakest formers: BREP with an open body, and ∀-clauses and certificates.
- ~~A check of the derivation of (≈-coh) from (S-coh′) at 1_u~~ Done: `reviews/cylinder-induction-s89f-check-2026-12-22.md`. The derivation holds, given that Inv is exempt from comparisons (§5.1). "Review the conservativity reduction proof" still compares the two versions.
- Uniqueness of (DES) inverses for user property schemes, which "property schemes need no comparison" rests on. *Repair (`reviews/cyl-ind-attack-2026-12-22.md` §1, applied in §5.1):* ask for the comparison at every user scheme, and exempt only the built-in marks.
- What πᵢ is at ind evidence, and that no corecursive instance occurs in the evidence of an ind's cylinder (same review, §2).
- Whether C2 can be dropped from the side condition, since the soundness check's (Core) table lists gap marks as argued natural on cores.
- *Not taken:* a mark `uinv` for cells that are `inv` without towers. It is not sound in C as proposed, and fails transport along D (`reviews/cyl-ind-uinv-check-2026-12-22.md`).

## 6. Final statement of (CYL-ind), for the spec

*Settled 2026-12-22, with the gate check's corrections (a)–(g) applied literally (`reviews/cyl-ind-final-text-check-2026-12-22.md` §2, PR 2249). It consolidates §5 with the decisions of PRs 2221 (attack), 2233 ((≈-coh) check) and `kernel-soundness.md` §39.6. **Merge into spec §3.9 only after "Review the Rocq port" has passed the last two soundness steps, and then together with PR 2167.** After the merge, "Rewrite the kernel summary sheet" updates `spec/kernel-summary.md`.*

### 6.1 Cylinders

A k-cylinder c : δ ⇝ δ′ of the parameters Π is a cylinder of substitutions all of whose cells are `inv`, by any evidence. It may be a variable. There is no tower restriction: the rule has (S-conj)'s scope (§5.0).

### 6.2 Comparison of evidence

At every entry of Π marked by a **user-defined** scheme Q, certified properties included, a cylinder carries a comparison q : e ≈_c e′ between the Q-evidence at its two ends.
- ≈_c is a judgment that can be declared in a telescope.
- Its **only** introduction rule is reflexivity: refl_e : e ≈_1 e.
- Its reading is a path over c in the space of Q-towers, with ∀-clauses read as natural sections.
- *Levels* (`cylinder-induction.md` §1). For Θ : c ⇒ c′, q over c and q′ over c′, there is a judgment q ≈_Θ q′, with refl at every level. An entry of Π that is itself a comparison is compared one level up.
- *Exempt marks.* Inv, Ps, Grpd_k, Trunc_n, `linv_p` and the gap mark `mix` need no comparison. The former schemes `cocart` and `cart` are **not** exempt and are compared.

### 6.3 The rule

**(CYL-ind)**
- Telescope: E_δ := (δ′ : Π, c : δ ⇝ δ′, q⃗).
- Premises:
  - Γ ⊢ (δ′, c, q⃗) : E_δ;
  - Γ, E_δ ⊢ A, so A may mention ind at the variables;
  - Γ ⊢ d : A[δ, 1, refl⃗].
- Conclusion: Γ ⊢ ind(A; d; δ′, c, q⃗) : A[δ′, c, q⃗].
- Computation: comp(A; d) : ind(A; d; δ, 1, refl⃗) → d is an `inv` cell. If A is a judgment of evidence, it is a comparison ≈_1. At an exempt mark there is no comp, and none is needed. Nothing reduces.
- Marks: ind carries every mark of d. For a mark that A may mention, this is derivable: take ind at "ind(A; d; δ′, c, q⃗) carries m", with base d's evidence moved along comp. For `mix`, which A may not mention, it is not derivable. There it rests on the mark being replete, with the transport of `kernel-soundness.md` §39.4's table, and PR 2167 item 8c has to say so.
- Range of A: cell types, mark judgments, comparison judgments, and cylinders of these.
- Side condition, relative to E_δ: the forms of A that depend on δ′, c or q⃗ are not gap marks and not the bare object atom. Opaque names are tracked through their interface flag (§5.5). The condition is decidable and stable under substitution.
- Certificates: a member is `plain e` or `inst j σ`, with e and the evidence in σ complete. ind is a form of complete evidence, so `inst` never occurs under it. Finished certificate evidence fixE may occur anywhere, also in the cells of c.
- Lax cylinders are excluded. (E-act) is not a premise but a consequence. Soundness needs (Core), that each former's interpretation is natural on the core of its parameters.

### 6.4 Projections and instances at ind evidence

When ind(A; d; …) is Q-evidence:
- **Projections.** πᵢ(ind(A; d; …)) := ind(Aᵢ; dᵢ; …).
  - Aᵢ is the i-th clause type, with the earlier clause cells replaced by these projections.
  - d₁ := π₁(d). For i > 1, dᵢ is the lid of πᵢ(d) along the `inv` cylinder made of the comp cells of the earlier clauses (Lemma F, `mark-schemes.md` §9.6). The filler of that lid, composed with comp(Aᵢ; dᵢ), extends the cylinder to clause i.
  - If clause i is marked Q′, its evidence is ind at "clause i carries Q′", with base the evidence of πᵢ(d) moved along the same cylinder by conj.
- **Instances.** inst(ind(A; d; δ′, c, q⃗), δ″) := ind(A_∀; inst(d, δ₀); (δ′, δ″), (c, ĉ), (q⃗, q̂)).
  - δ₀ is δ″ moved back along c, one entry at a time, by the converse half of Lemma F, and by conj along the reversed cylinder at marked entries.
  - ĉ : δ₀ ⇝ δ″ is the cylinder over c that this gives, and q̂ is the comparisons at its user-scheme entries, from refl by (CYL-ind).
  - The telescope is Π extended by the clause's parameters. If they do not depend on Π's entries, δ₀ = δ″ and ĉ = 1. This is what §9.6 already does for conj.

These are definitions of terms. Projections are heads only at neutral evidence. The line in `kernel-soundness.md` §39.6 needs the matching change: its base "the identity cylinder" is right for the first clause only, and for later clauses the base is the identity cylinder of πᵢ(e) moved along comp. That is for "Prove the whole kernel sound" to edit, with §46.

### 6.5 Coherence evidence: (S-coh₁)

(S-coh′) is replaced by **(S-coh₁)**. When P passes the generic check, the generic identity 1_u carries P by coh₁(u). For a coherence-case κ : p ⇒ q of a user scheme P, its P-evidence is conj along the cylinder from 1_p to κ (sides 1_p and κ, the unitor as filler) of coh₁(p). Theorem 9 (`cylinder-induction.md` §5) then compares the evidence of any two coherences by refl and ind. The lid is joined to κ by an `inv` cell through (DES) heads.
- Inv's evidence at coherences stays primitive, through (COH-inv) and (OP-inv), so the definition is not circular.
- At coh₁(u) itself, the projection is still the recipe's coherence.

### 6.6 What the spec change replaces

| Spec rule | Becomes |
|---|---|
| (S-conj) | derived: ind at A := Q-evidence for the target. conj(1; e) ≈_1 e is comp. |
| (S-coh′) | replaced by (S-coh₁) (§6.5). |
| (S-∀-nat), planned and never adopted | derived (§5.3), so it is not added. |
| (S-proj) at (S-coh′) evidence | at coh₁(u): the recipe's coherence, as now. At every other κ: projection at ind evidence (§6.4). |
| (DES) | stays for now, as Inv's primitive. |
| (≈-coh), proposed | withdrawn. |

Also to update at the merge: the canonicity wording (§5.3), the Agda `cohS` (`Gray/MarkSchemes.agda`), the Rocq `Schemes/Tower.v`, and the schemes row of `chosen-cells.md`.

### 6.7 Still owed, not blocking the statement

- The gluing case for ind.
- (Core) for BREP with an open body, and for ∀-clauses and certificates.
- A full check of Theorem 9 (S89(f)).
- Uniqueness of (DES) inverses for the built-in schemes.
- Whether C2 can be dropped from the side condition.
