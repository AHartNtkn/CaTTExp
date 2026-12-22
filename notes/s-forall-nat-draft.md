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

### 5.1 Unconditional cylinders

An **unconditional** k-cylinder c : δ ⇝ δ′ of parameters of Π is a cylinder of substitutions, every cell of which is `inv` by unconditional evidence. Unconditional evidence has no hypothesis leaf, no tower and no opaque leaf, with one exception: an opaque leaf is allowed when its definition's interface records that its `inv` evidence is unconditional. That is checked once, at admission (§5.5). Substitution and unfolding both preserve unconditional evidence. Substitution leaves the heads unchanged, and unfolding an allowed opaque leaf gives unconditional evidence.

At every entry a of Π marked by a proof-relevant scheme Q, c also carries a **Q-comparison** of the evidence at its two ends. It is defined by recursion on all of Q's clauses:
- at an ∃-clause, a checked `inv` cell between the projections;
- at a ∀-clause whose carried mark is proof-relevant, the comparison of the two instances at a generic unconditional cylinder of that clause's parameters, one clause deeper;
- at a property clause, nothing.

Whether Q is a property is syntactic. It is a property when it carries a property certificate, and proof-relevant by default. For a Q that is cyclic through a proof-relevant clause, the recursion is not used. At those entries, the target evidence must have the form conj(c|_a; e_a), which needs no comparison. Each premise is therefore a finite syntactic check, bounded by k and the clause depth of Q.

### 5.2 The rule

**(CYL-ind)**
- *Premises:* Γ ⊢ c : δ ⇝ δ′ is an unconditional cylinder with its comparisons, Γ, δ′ : Π, c : δ ⇝ δ′ ⊢ A, and Γ ⊢ d : A[δ, 1_δ].
- *Conclusion:* Γ ⊢ ind(A; d; δ′, c) : A[δ′, c].
- *Computation:* an `inv` head comp(A; d) : ind(A; d; δ, 1_δ) → d. Nothing reduces.
- *Side condition on A:* A is scanned, with opaque names tracked through their interfaces. It may contain no gap mark and no bare object atom (C2), and every former in it must have an established action ((E-act)). The scan is decidable, and unfolding cannot bring a forbidden form in.

No lower comparison is supplied as data, so gap C of the second check cannot arise. Lax cylinders are excluded.

### 5.3 (S-∀-nat) derived

Let P have a ∀-clause "∀ δ : Π, s carries R", and let e be P-evidence. Assume that s passes the scan of §5.2, so that s(c) is defined, and that R moves along `inv` cells (it is not a C2 mark).
- **Level 1.** Take A₁(δ′, c) to be the type of R-comparisons from conj(s(c); inst(e, δ)) to inst(e, δ′). At c = 1, the base point d₁ is the reflexivity cell conj(s(1); x) ≅ x. Then nat₁(e; c) := ind(A₁; d₁; δ′, c).
- **Level k.** A_k is the type of R-comparison k-cylinders whose faces are the derived nat_{k−1} on the faces of c. The base point d_k is the identity at c = 1. Its faces match the faces of nat_{k−1} at 1 only up to comp at level k−1, so d_k is the identity conjugated along comp(A_{k−1}; d_{k−1}). This conjugation is an (S-conj) transport, so it exists.
- **(C1)–(C5)** are instances of the one head ind at the cylinders they name (composite, identity and inverse cylinders). They are not further heads, and their types are the A_k above at those cylinders.
- **Canonicity.** At computed evidence (S-coh′, certificates, conj, DES, Trunc, witness intros, can, rel, cut and gap forms), the computed comparison and ind are joined by a further instance of ind, at the type of comparisons between the two. Its base point is comp.

**Dependency.** The derivation needs the base point d₁, which is reflexivity of the (S-conj) transport, conj(1; x) ≅ x. That is open item (b) of §9 (not stated in spec §3.9). Until (b) is stated, (S-∀-nat) is derived only modulo (b). (b) is next on this thread's list.

### 5.4 ≈'s cylinders, including clients that use exports by name

The conversion cylinders of A, U, D₀ and clause (ii) are coherence cells. They are `inv` by (S-coh′), which has no leaves whatever is substituted, and the same holds for their composites and (S-conj) transports. So they are unconditional.

A client that converts inside an opaque argument by name uses an export o ⊗ P (design-decisions §19). The cell of the cylinder is then an opaque leaf. Excluding all opaque leaves would exclude exactly these clients. That is why §5.1 admits an opaque leaf whose interface records unconditional `inv` evidence.
- The export's body is the transform b ⊗ P, whose `inv` evidence is built from (S-coh′) and the body's own action, so it is unconditional whenever the evidence inside b is.
- Admission checks this and records it in the interface, next to "o acts".
- The tower exclusion survives unfolding, because the recorded flag is a fact about the checked body.

So ≈'s cylinders still qualify, with or without exports.

### 5.5 Interface entries, checked at admission

A definition o with body b records:
- that o acts, meaning b ⊗ P exists for every shape P;
- whether its `inv` evidence is unconditional.

Both flags are decidable, by scanning b.

### 5.6 Owed

- (b): reflexivity of (S-conj)'s transport.
- Uniqueness of (DES) inverses for user property schemes, which "property clauses need nothing" rests on. Owed, unless a proof is found in the spec or the notes; to cite or prove.
- The soundness check of this section ("Prove the whole kernel sound", draft PR 2167 already reads this form).
- A recheck by the second-check reviewer.

### 5.7 If `cylinder-induction.md` (PR 2179) holds: exports become unnecessary for conversion

That note claims, unchecked, that (CYL-ind), with the added clause "ind(A; d; δ′, c) is `inv` when d is", gives (C1)–(C5), (S-conj) and every action along unconditional cylinders. If so:
- **The action of an opaque o comes from its name.** For a term t over Δ that mentions o, and an unconditional c : δ ⇝ δ′, take A(δ′, c) := (cells t[δ] → t[δ′]) and d := 1. Then t(c) := ind(A; 1; δ′, c). This uses only o's interface, never its body. It agrees with the body's transform b ⊗ P up to a cell, which is itself an instance of ind, since both agree at c = 1.
- **Conversions need no exports.** Every cylinder that ≈ produces is unconditional (§5.4). So every conversion inside an opaque argument is served by ind at the name. The kcheck prototype should build **no** exports for conversion.
- **What stays in the interface.** The scan of §5.2 still needs to know that o's body has no C2 form (no gap mark and no bare object atom), since those do not move. That stays as an admission flag, checked once by scanning b. The flag "o acts" becomes this flag. The flag for unconditional evidence (§5.5) is no longer needed, because the cell is now ind, whose evidence is unconditional when c's evidence is.
- **Where exports remain useful.** Exports are still useful for actions along cylinders that are not unconditional: along hypothesis `inv` variables, along tower-sourced cells, and along non-invertible (lax) cells. ≈ needs none of these. They are a library feature (functoriality of o along arbitrary cells), not part of conversion. If they are wanted, they keep the design of design-decisions §19.
- **(b) closes.** With (S-conj) derived from ind, conj(1; x) ≅ x is comp, so §5.6's first item and §9's item (b) close.

- **Proved form.** `cylinder-induction.md` §4, Theorem 7, with proof-relevant parameters (argued, unchecked). Three corrections to the points above. For an o of dimension > 0, the base is a lid over the actions of its faces, not 1. The types that mention ind at the generic c, here and in §5.3 at levels k ≥ 2, need the cells of the bound c to be marked `uinv` (`cylinder-induction.md` §1), since an ordinary `inv` variable is a hypothesis leaf that §5.1 excludes. Parameters marked by a scheme that is cyclic through a proof-relevant clause are not covered (S89(e)).

All of this is conditional on PR 2179's check, and on the soundness check of (CYL-ind) with the extra clause.

### 5.8 Result of the soundness check (`reviews/cyl-ind-check-2026-12-22.md`)

The principle is sound, and each instance of the rule in §5.2 is sound once comparisons are complete. The section needs these changes:
- **Drop the ban on hypothesis leaves (R1).** A lives over a variable c, so ind may not occur in A at c. That makes level k ≥ 2 and the canonicity step of §5.3, the agreement cell of §5.7, and the derivation of (C2′)–(C5) ill-formed. Without R1 the rule is sound in the coinductive model, and in C for the kernel without tower sources. The gluing then has to use `kernel-soundness.md` §39.6. The exception for opaque leaves goes too. As stated it is not met by exports, whose cells are `inv` because their arguments are.
- **Compare evidence by a primitive judgment** e ≈_c e′ with reflexivity as its introduction rule. The recursion of §5.1 gives no reflexive comparison at a ∀-clause, so 1_δ can't be formed there.
- **Add the mark clause to §5.2:** ind(d) carries the marks of d.
- **Remove (E-act) from the side condition.** The rule implies it. Soundness rests instead on each former being natural on the core of its parameters, at the status of the former's own row. That is a sketch for BREP with an open body.
- **State the scan for C2 forms** only for the subterms of A that mention δ′ or c.

### 5.9 The mark `uinv` (`reviews/cyl-ind-uinv-check-2026-12-22.md`)

The mark makes the derivations well formed, and the rule with it is sound in the coinductive model, where `uinv` and `inv` mean the same. **In C it is not sound as stated:**
- the marks of (BREP-mark), (FULL-mark), `ps`, object marks and user schemes can rest on a tower, so they must not give `uinv`;
- an entry of Π marked by plain `inv` gives a false `uinv` cell, since two towers on one cell need not be joined by an equivalence in C.

The mark also fails transport along D in the gluing. The check recommends plain `inv` instead.
