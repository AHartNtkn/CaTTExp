# (S-∀-nat): draft rule (2026-12-22, ledger S66) [proposed, not adopted; soundness check pending with "Prove the whole kernel sound"]

*This draft moves into spec §3.9 once it passes its soundness check. Context: `conservativity-reduction.md` §9, "Design after the fourth answer", and `design-decisions.md` §19. Reviews: `reviews/faithfulness-modulo-unfolding-check-2026-12-22.md`, `reviews/faithfulness-modulo-unfolding-attack-2026-12-22.md`, and the mark-judgment reading of 2026-12-22, and the soundness check (PR 2166), whose points are taken in below (§2).*

**§5 does not pass its soundness check as written (2026-12-22, `reviews/cyl-ind-check-2026-12-22.md`); see §5.8.**

**Read §5 first.** §5 is the current statement: (CYL-ind) as the rule, with (S-∀-nat) derived from it. §§1–4 keep the earlier form of (S-∀-nat) and the repairs that led to §5.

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

This section supersedes §§1–4 as the statement to check and encode. It takes in the second check (A–F) and uses the same form as the soundness draft (PR 2167).

### 5.0 Restriction to tower-free cells, or none: the comparison and the decision

The recheck (`reviews/cyl-ind-recheck-2026-12-22.md`, PR 2189) found that "unconditional" (no hypothesis leaves) is too strict. A cannot then mention ind at the variable cylinder c, so the higher levels are ill formed. There are two ways to repair it.

**Option 1: a tracked mark `inv°`** ("`inv` by evidence that uses no tower").
- *Cost.* One new mark across the whole kernel. Variables and interfaces can carry it, substitution must respect it, and every closure rule has to say whether it preserves it.
- *Models kept.* All models where `inv` without towers is an equivalence, C included in the absolute sense.
- *Consistency.* (S-conj) already takes cylinders whose cells are `inv` by any evidence, towers included. It would need the same restriction, or the kernel would be sound for (S-conj) but not for its generalization. Restricting (S-conj) is a change to an adopted rule that has been checked.

**Option 2: no restriction** (R1 dropped). Cylinders are `inv` cells by any evidence.
- *Cost.* No new mark and no new rule.
- *Models kept.* Soundness has exactly the scope of (S-conj): models where an `inv` cylinder is a path in the space of cells. That means C read through the marked gluing, and the coinductively complete model (spec §3.9, Status).
- *What fails in C already.* In C taken absolutely, tower-sourced `inv` is not an equivalence (`kernel-soundness.md` §38.7, Lemma T ⇒). The kernel already lives with this: §39.6 (checked, with A1–A4 applied) shows that in the marked gluing the displayed cell over a tower-sourced `inv` cell **is** an equivalence. (S-conj)'s soundness (table row 15) rests on that.

**What canonicity and conservativity need.**
- Under either option, canonicity is the comp cells and the computed instances. No reduction is needed.
- Conservativity (Q1) is proved in the marked gluing. Option 2 needs the displayed ind, which is path induction along a displayed equivalence. By §39.6, every displayed `inv` cell is an equivalence, whether or not it is tower-sourced. So this is the (S-conj) gluing case (`mark-schemes.md` §9.6) generalized from transport to induction.
- Option 1 needs the same gluing case, restricted to tower-free cells, plus a check that the mark is preserved throughout.

**Decision: Option 2.** The kernel rules already unrestricted on tower evidence, (S-conj) above all, make Option 1 inconsistent unless an adopted rule is cut back. Their soundness is already argued in the gluing, which is where conservativity and canonicity are proved. So (CYL-ind) takes the scope of (S-conj), and no mark is added.

**What would overturn it:**
- (i) The gluing case for ind fails where (S-conj)'s holds. For example, displayed induction might need a contractible space of displayed cylinders, not only that each displayed cell is an equivalence. This is the next thing to check.
- (ii) §39.6 is withdrawn, which would also break (S-conj).
- (iii) The project needs a model where `inv` cylinders are not paths, such as C taken absolutely. In that case Option 1 would be needed for (S-conj) and ind together.

### 5.1 Cylinders

**Cylinders.** A k-cylinder c : δ ⇝ δ′ of parameters of Π is a cylinder of substitutions whose cells are all `inv`. It may be a variable.

At every entry a of Π marked by a proof-relevant scheme Q, c also carries a **Q-comparison** of the evidence at its two ends. Every cell of the comparison is `inv`. It is defined by recursion on all of Q's clauses:
- at an ∃-clause, an `inv` cell between the projections;
- at a ∀-clause whose carried mark is proof-relevant, the comparison of the two instances at a generic cylinder (a variable) of that clause's parameters, one clause deeper; a bare clause "Z carries R′" counts as a ∀-clause over the empty telescope;
- at a property clause, nothing.

Whether Q is a property is syntactic: it carries a property certificate, and proof-relevant is the default. If Q is cyclic through a proof-relevant clause, its entries instead admit only target evidence of the form conj(c|_a; e_a). Each premise is a finite syntactic check, bounded by k and the clause depth of Q.

### 5.2 The rule

**(CYL-ind)**
- *Premises:*
  - Γ ⊢ c : δ ⇝ δ′, a cylinder with its comparisons;
  - Γ, δ′ : Π, c : δ ⇝ δ′ ⊢ A, where c is a variable cylinder, so A may mention ind at c;
  - Γ ⊢ d : A[δ, 1_δ].
- *Conclusion:* Γ ⊢ ind(A; d; δ′, c) : A[δ′, c].
- *Computation:* an `inv` head comp(A; d) : ind(A; d; δ, 1_δ) → d. Nothing reduces.
- *Invertibility:* ind(A; d; δ′, c) is `inv` when d is.
- *Range of A:* cell types, mark judgments and cylinders of these, over Γ, δ′, c.
- *Side condition on A:* the forms that depend on δ′ or c must not be C2 forms (gap marks, the bare object atom) or formers without an established action ((E-act)). Opaque names are tracked through their interfaces. Forms that do not depend on δ′ or c are unrestricted, so substitution cannot break the condition. The check is decidable.

No lower comparison is supplied as data. Lax cylinders are excluded.

### 5.3 (S-∀-nat) derived

Let P have a ∀-clause "∀ δ : Π, s carries R", and let e be P-evidence. Assume that s passes the scan of §5.2, so that s(c) is defined, and that R moves along `inv` cells (it is not a C2 mark).
- **Level 1.** Take A₁(δ′, c) to be the type of R-comparisons from conj(s(c); inst(e, δ)) to inst(e, δ′). At c = 1, the base point d₁ is the reflexivity cell conj(s(1); x) ≅ x. Then nat₁(e; c) := ind(A₁; d₁; δ′, c).
- **Level k.** A_k is the type of R-comparison k-cylinders whose faces are the derived nat_{k−1} on the faces of c. The base point d_k is the identity at c = 1. Its faces match the faces of nat_{k−1} at 1 only up to comp at level k−1, so d_k is the identity conjugated along comp(A_{k−1}; d_{k−1}). This conjugation is an (S-conj) transport, so it exists.
- **(C1)–(C5)** are instances of the one head ind at the cylinders they name (composite, identity and inverse cylinders). They are not further heads, and their types are the A_k above at those cylinders.
- **Canonicity.** At computed evidence (S-coh′, certificates, conj, DES, Trunc, witness intros, can, rel, cut and gap forms), the computed comparison and ind are joined by a further instance of ind, at the type of comparisons between the two. Its base point is comp.

**Dependency.** The derivation needs the base point d₁, which is reflexivity of the (S-conj) transport, conj(1; x) ≅ x. That is open item (b) of §9 (not stated in spec §3.9). Until (b) is stated, (S-∀-nat) is derived only modulo (b). (b) is next on this thread's list.

### 5.4 ≈'s cylinders, including clients that use exports by name

The conversion cylinders of A, U, D₀ and clause (ii) are coherence cells. They are `inv` by (S-coh′), and so are their composites and (S-conj) transports. So they are cylinders in the sense of §5.1.

A cell that a client uses by name, such as an export o ⊗ P or ind at o's name (§5.7), is `inv` by its interface. Its evidence may use its parameters, for example the parameter e of o ⊗ D¹. That is what made the earlier "unconditional" flag fail, and with no restriction (§5.0) it no longer matters.

### 5.5 Interface entries, checked at admission

A definition o with body b records:
- that o acts, meaning b ⊗ P exists for every shape P;

The flag is decidable, by scanning b.

### 5.6 Owed

- (b): reflexivity of (S-conj)'s transport.
- Uniqueness of (DES) inverses for user property schemes, which "property clauses need nothing" rests on. Owed, unless a proof is found in the spec or the notes; to cite or prove.
- The soundness check of this section ("Prove the whole kernel sound", draft PR 2167 already reads this form).
- A recheck by the second-check reviewer.

### 5.7 If `cylinder-induction.md` (PR 2179) holds: exports become unnecessary for conversion

That note claims, unchecked, that (CYL-ind), with the added clause "ind(A; d; δ′, c) is `inv` when d is", gives (C1)–(C5), (S-conj) and every action along unconditional cylinders. If so:
- **The action of an opaque o comes from its name.** For a term t over Δ that mentions o, and an cylinder c : δ ⇝ δ′, take A(δ′, c) := (cells t[δ] → t[δ′]) and d := 1. Then t(c) := ind(A; 1; δ′, c). This uses only o's interface, never its body. It agrees with the body's transform b ⊗ P up to a cell, which is itself an instance of ind, since both agree at c = 1.
- **Conversions need no exports.** Every cylinder that ≈ produces qualifies (§5.4). So every conversion inside an opaque argument is served by ind at the name. The kcheck prototype should build **no** exports for conversion.
- **What stays in the interface.** The scan of §5.2 needs to know that o's body has no C2 form (gap mark or bare object atom), and no former without an established action ((E-act)), at positions that depend on o's arguments. That is one admission flag, checked once by scanning b, and the flag "o acts" becomes this flag.
- **Checked on the Paths client** (recheck, PR 2189): with `inv`, transport, unit, src, tgt, D² and functoriality all come from ind. The client needs 0 exports, with 4 inductions written in its own term. Only the base points were checked, by name over both bodies, because kcheck has no ind.
- **Where exports remain useful.** Exports are still useful for actions along non-invertible (lax) cells only. ≈ needs none of these. They are a library feature (functoriality of o along arbitrary cells), not part of conversion. If they are wanted, they keep the design of design-decisions §19.
- **(b) closes.** With (S-conj) derived from ind, conj(1; x) ≅ x is comp, so §5.6's first item and §9's item (b) close.

All of this is conditional on PR 2179's check, and on the soundness check of (CYL-ind) with the extra clause.

### 5.8 Result of the soundness check (`reviews/cyl-ind-check-2026-12-22.md`)

The principle is sound, and each instance of the rule in §5.2 is sound once comparisons are complete. The section needs these changes:
- **Drop the ban on hypothesis leaves (R1).** A lives over a variable c, so ind may not occur in A at c. That makes level k ≥ 2 and the canonicity step of §5.3, the agreement cell of §5.7, and the derivation of (C2′)–(C5) ill-formed. Without R1 the rule is sound in the coinductive model, and in C for the kernel without tower sources. The gluing then has to use `kernel-soundness.md` §39.6. The exception for opaque leaves goes too. As stated it is not met by exports, whose cells are `inv` because their arguments are.
- **Compare evidence by a primitive judgment** e ≈_c e′ with reflexivity as its introduction rule. The recursion of §5.1 gives no reflexive comparison at a ∀-clause, so 1_δ can't be formed there.
- **Add the mark clause to §5.2:** ind(d) carries the marks of d.
- **Remove (E-act) from the side condition.** The rule implies it. Soundness rests instead on each former being natural on the core of its parameters, at the status of the former's own row. That is a sketch for BREP with an open body.
- **State the scan for C2 forms** only for the subterms of A that mention δ′ or c.
