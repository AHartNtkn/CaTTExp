# User-declared marks: an extension of the kernel

*2026-12-23, ledger S97. By "Find what was smuggled into the kernel". The kernel has a fixed list of marks (spec §3.9; `fixed-marks-kernel.md`). This note keeps the rules by which a user could declare more. They were in spec §3.9 until this date. They are not part of the kernel, and no chapter uses them.*

## 1. What the extension adds

- **Declarations.** A user writes a scheme P inline in a mark, as a finite list of ∃-clauses and ∀-clauses. A scheme on a cell is suspension-stable. A block of schemes may refer to each other under condition (SCH) (`scheme-declarations.md` §1).
- **The generic rules** (S-mark), (S-sub), (S-intro), (S-proj) and (S-∀) at declared schemes. The kernel has the same rules at its seven schemes.
- **(S-coh₁),** with the generic check and the condition (COH₁). It is derived, from (CYL-ind) and certificates (`coh1-and-clock.md` §1, checked in `reviews/proof-versus-spec-conditions-2026-12-23.md` §8), so it adds nothing to the other rules of this list.
- **Certificates with other conclusions.** The format is (FIB-coind) of spec §3.9, with any declared scheme as conclusion: closure ("these composites of P-cells carry P") and entailment ("Q implies P"). The stages are the blocks of declaration. A member must have as its conclusion the scheme that the clause asks for. The older list of members in §3 has "a coherence-case cell", which is evidence only for `inv`, `ps` and the schemes that pass the generic check (`mark-schemes.md` §9.2: "of a passing scheme"). Read without that condition it is unsound: with Q(t : u ⇒ v) := "u carries Inv" and P(u) := ∃ c : u ⇒ u marked Q, the recipe c := 1_u would certify P for every u, and make every arrow `inv`.
- **Property certificates and (PROP).**
- **Comparison of evidence in (CYL-ind).** The telescope E_a gets a further entry q : e ≈_c e′ at an entry whose scheme is not certified as a property. For one that is, q is supplied by the certificate.
- **FULL at a declared scheme** that is a property by (PROP).

*Examples:* coinductive one-sided inverses (RInv), adjoints at every level (LAdj), full dualizability (`mark-schemes.md` §3).

## 2. Soundness

> Let M be a model of the kernel in which an `inv` cylinder is a path in the space of cells: the coinductively complete model, or the marked gluing over C. If every declared block satisfies (SCH), then M is a model of the kernel with the rules of §1 [argued; it assembles the results below].

- *The towers exist:* `scheme-declarations.md` §3, under (SCH). Without (SCH) they need not.
- *The generic rules and certificates:* `mark-schemes.md` Theorem 9.5, and Theorem 9.5′ for ∀-clauses, read as natural sections. For ∀-clauses in the conclusion of a certificate: `reviews/fixed-marks-kernel-check-2026-12-23.md` §4, whose argument uses only that Π mentions earlier blocks.
- *(S-coh₁):* `mark-schemes.md` §9.1, under (COH₁).
- *(PROP) and the comparison:* `property-certificates.md` §3 (a sketch) and `reviews/prop-exemption-check-2026-12-22.md`.

**In C** the statement fails if a certificate concludes `inv`, or entails it, by a cycle. That brings back evidence by an infinite tower (`kernel-soundness.md` §46.1). With the condition (No Inv templates) of `inv-certificates-uses.md` §2 there is no such source. Soundness in C under that condition is not written out for declared schemes.

**Conservativity** over the kernel is not shown. The known gaps are the cases of `scheme-declarations.md` §5.2.

## 3. The rules, as they stood in the spec

*Moved from spec §3.9 on 2026-12-23. Section numbers in the text are those of the spec. The part on what a certificate may conclude is superseded by the grammar of (FIB-coind).*

**No scheme marks its own ∀-parameters** (S1 of `reviews/mark-schemes-9-5-prime-items-3-6-check-2026-12-22.md`, PR 2409). The names of one declaration, mutual ones included, may occur as the marks of ∃-clauses and as the scheme R that a ∀-clause "∀ δ : Π, s carries R" concludes. They occur nowhere else: not in the parameter context Π (as a mark or inside a type), not in the type of an ∃-clause, not in the term s, and not inside a former in these places, such as the marks of a FULL or a marked variable of a bound context (`scheme-declarations.md`, where the condition is shown to be enough). *Why:* P(t) := ∀ (y : u → v)^P, (c : y → t)^inv. t Inv has no towers at a non-invertible t (no family of sets or spaces satisfies its defining equation, by Curry's argument), so the tower semantics fails, although the kernel derives nothing from it since ∀-clauses have no intro. Ps, Grpd_k, Trunc_n and dist satisfy the condition. For `cocart`, (CF-wh) is dist-pres, whose parameter is marked dist, a name of the same declaration; it is read as a two-stage declaration: the towers are formed without (CF-wh), dist is defined from ε^♮ alone, and then (CF-wh) is imposed (chapter 9, §9.2; `kernel-soundness.md` §45).

---

- (S-coh₁) (ledger S66). When P passes the **generic check**, the generic identity carries P: 1_u P by coh₁(u). The check asks that P have no ∀-clause at all, neither one with parameters nor a parameter-free mark clause, that its base be a disk, and that at the generic identity t₀ = 1_u over Dⁿ⁻¹ each clause cell can be chosen as a coherence-case coh over Dⁿ⁻¹, recursively for the schemes the clauses name anywhere, inside formers included. (The first condition is needed. P(t : u → v) := ∀ (w : ⋆), (z : v → w). z Inv has no clause cell to check, and coh₁ for it would make every z `inv` (`scheme-declarations.md` §5.3). A parameter-free mark clause has no clause cell either: P(t : u → v) := (u ; 1_y) Inv, at n ≥ 2, would make every (n−1)-cell `inv` (`reviews/scheme-declarations-check-2026-12-23.md` §1).) For any other coherence-case κ : p ⇒ q, its P-evidence is conj along the cylinder from 1_p to κ (sides 1_p and κ, the unitor as filler) of coh₁(p). That conj is ind, by (CYL-ind) below.
  - Theorem 9 (`cylinder-induction.md` §5, argued) compares the evidence of any two coherences by refl and ind.
  - At coh₁(u) itself, the projections are the recipe's coherences.
  - Inv's evidence at coherences stays primitive, by (COH-inv) and (OP-inv), so the definition is not circular.
  - The generic check: proved on paper; Agda-checked on examples (`Gray/MarkSchemes.agda`, evidence `cohS`, to be re-encoded at 1_u). The simpler condition "every scheme whose clause types are built from t and earlier clause cells" is false: an arrow from the target of t back to its source fails at 1_f (`mark-schemes.md` §8.2, §9.1).

---

**What stays specific to Inv.**
- *Closure.* Inv's closure rules are (COH-inv), (OP-inv), (INV-fac), (INV-obj), (DES-inv) and (PS-fac). Closure is a theorem about particular schemes, not about all of them: idempotent structure is not closed under composition.
- *Closure for user schemes.* No decidable closure criterion exists (verified researcher answer, `mark-schemes.md` §8). A user scheme gets a closure rule only through a closure certificate (a finite postfixed family of paste templates with recipes, §9.2 there).
- *Certificates: one format* (ledger E29, S91; `reviews/former-certificates-check-2026-12-22.md` §6, PR 2331; `property-certificates.md`).
  - A *certificate* is a finite set of templates. Each template has three parts:
    - a generic context Θ of generic data with their marks;
    - a conclusion "s carries Q", for a term s over Θ;
    - a recipe: terms over Θ for Q's ∃-clauses, and a member for each clause mark. A member is a template instance (possibly suspended), a coherence-case cell, a generic cell's own clause cell, or one of these moved along named limit comparisons. A former is not applied to an instance: if a recipe needs the base change of an instance, the template carries a generic base map (`reviews/fixed-marks-kernel-check-2026-12-23.md` §§2, 3).
  - *What Q may be* (`mark-schemes.md` §9.2; Theorem 9.5′ item 6′, S3). No ∀-clause of Q has parameters. A parameter-free mark clause of Q needs a member, as an ∃-clause's mark does. At `cocart` and `cart` the recipe also gives `dist-pres` ((CF-wh)), as a member over Θ and that clause's parameters. Without this condition P(t) := ∀ z. z Inv would be certified by an empty recipe, and (S-∀) would make every z `inv` (`reviews/proof-versus-spec-conditions-2026-12-23.md` §2, F3).
  - *Guardedness.* An instance of a template that the certificate is defining occurs only as a member itself, never inside other evidence (the grammar of (CYL-ind) below, "Certificates"). In particular no projection and no (S-∀) is applied to it. Otherwise the template "u is `dist-pres`" would fill its own clause.
  - The certified family is the greatest fixed point of the templates. Checking a certificate is type checking plus the mark judgment over finite contexts.
  - *Closure certificates* conclude that s carries Q at every instance.
  - *Property certificates* are instances of the same format. For a user scheme P, let ≈_P be the comparison scheme on pairs of P-evidence: its ∃-clauses are the cells ζ_i of a cylinder from e to e′, and its clause marks are `inv` on each ζ_i. A property certificate for P is a certificate with one template:
    - Θ := Δ_P², the doubled context, with generic evidence e and e′ for one generic P-cell;
    - conclusion: (e, e′) carries ≈_P;
    - recipe: the ζ_i, with `inv` members;
    - condition on the clause marks (`property-certificates.md` (PC-mark), (PC-∀)): every scheme that marks an ∃-clause of P, or is the R of a ∀-clause of P, is itself a property, built in or certified. Mutually declared schemes may cite each other, as a greatest fixed point. Without it, a P whose only clause is "t carries R" would be certified with an empty recipe, for a proof-relevant R too (`reviews/proof-versus-spec-conditions-2026-12-23.md` §2, F2).
  - **(PROP)** One rule reads the side condition "P is a property" from a certified template for ≈_P at the generic pair. That condition is used by FULL and by (CYL-ind)'s exemption above. (PROP) adds no term.
  - *Why supplying q from the certificate is sound* [argued; checked in D and the gluing, PR 2356]. The certificate gives, uniformly in the pair, an `inv` cylinder between any two pieces of P-evidence for one cell. A uniform section of the path space over all pairs makes the space of P-evidence contractible whenever it is inhabited. So at a certified entry, the comparison q is determined up to contractible choice, and supplying it as the certificate's instance at (conj(c; e), e′) loses nothing. E_δ stays a based path space. This holds in D and in the marked gluing, for nested and mutual certificates and under substitution. **In C's own interpretation it holds only for tower-free certificates** (X1), so (CYL-ind) at certified entries has the same scope as (CYL-ind) in general (Soundness, below). It rests on the gluing reading of certificates (S91 §3).

---

  - *Comparison of evidence.* At every entry of Π marked by a scheme Q, c carries q : e ≈_c e′ between the Q-evidence at its ends. ≈_c is a judgment that may be declared in a telescope. Its **only** introduction rule is refl_e : e ≈_1 e. It exists at every level: for Θ : c ⇒ c′, q ≈_Θ q′, with refl. An entry that is itself a comparison is compared one level up. **Certified entries** (X4 of `reviews/prop-exemption-check-2026-12-22.md`, PR 2356). If Q has a property certificate (below), q is not free data. It is **supplied** as the certificate's instance q := cert_Q(conj(c; e), e′), so the checker has a term to type, and substitution stability is syntactic.
    - *Certified:* every built-in mark, and every user scheme with a checked property certificate. Inv and Ps pass the format by their built-in rules (S91 check). Grpd_k, `linv_p`, Trunc_n and the gap mark `mix` have certificates in `object-mark-certificates.md` (checked, `reviews/object-mark-certificates-check-2026-12-22.md`). Those of Trunc_n for n ≥ 0 rest on the upward step for `grpd_k` (K2′), relative to Lemma F.
    - *The gap mark.* `mix` is certified as the scheme "□_t carries Inv", for one term □_t := sq(t; ev, ev), the square at the universal arrows of the two blocks. By Lemma M there, t mix(P|Q) and □_t `inv` are interderivable, stably under substitution. The evidence of chapter 8, §8.1 is read as evidence for □_t `inv`: intro(e) by instantiating e at the universal arrows; conj(θ; e_θ; m) by (S-conj) along the square of θ; cut(m; s) as a cut of □_t if s goes into L or R, and by Lemma M if s enlarges P or Q; ! by Lemma M. Lemma M has the status of (MIX-intro) and C1′.
    - *Compared,* with q as free data: every other scheme, `cocart` and `cart` included unless certified. No other built-in mark is compared.
    - A semantic argument that Q is a property certifies nothing. Otherwise the gluing has no argument for the `inv` that ind would give (attack, PR 2221).
    - *Not circular* (X3): conj(c; e) is ind at "the target carries Q", whose computation at refl needs only e. The comparison that the certificate supplies is at the transported entry, which is the one being built.

---

  - *Naturality of ∀-instances, derived.* For P with a ∀-clause "∀ δ : Π, s carries R" and P-evidence e, ind at the type of R-comparisons from conj(s(c); inst(e, δ)) to inst(e, δ′), with base from comp, gives the naturality cylinder at every level. The laws (C1)–(C5) are instances of ind (`s-forall-nat-draft.md` §5.3).

---

  - *What it is for.* With (S-conj), a user scheme without a closure certificate is still invariant along `inv` cells inside the kernel. So FULL at any property scheme is invariant under equivalence of points, which C5⁺'s span translation needs. Without it, such schemes would have to be excluded from FULL.

---

- *Users add certificates, not mark rules.* A user may declare schemes, and closure or entailment certificates, which are checked finite derivations (`mark-schemes.md` §9.2). A user cannot add a mark rule.
- *Proof-irrelevance.* Inv is a **property scheme** (its towers are unique up to contractible choice in the intended semantics), so projections may depend on t only. Other schemes are proof-relevant, and their projections take evidence, as in §3.7. LAdj (adjoints at every level, two triangles) is **not** a property; the half-adjoint scheme HAdj (one triangle, η and ε invertible) is, with the support of Inv (`mark-schemes.md` §9.3).

---

Schemes are the kernel form of cell marks: Inv and Ps are the built-in instances, whose closure rules (§3.3) are their closure certificates, and a user scheme gets closure, and entailment to another scheme, only by a checked certificate.

---

**Gain.** Towers the `inv` marks cannot express become declarable, for example right inverses at every level and adjoints at every level. Every judgment of §3.3–§3.7 is unchanged.
