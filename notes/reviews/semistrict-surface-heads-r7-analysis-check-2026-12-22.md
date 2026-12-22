# Independent check of the response to semistrict-surface-heads-r7

*Thread "Update the kernel sheet", 2026-12-22, ledger S66(c). Subject: `conjectures/answered/semistrict-surface-heads-r7-analysis-2026-12-22.md` (commit 100d94fc), with `semistrict-surface-heads-r7.ktt` and `semistrict-surface-heads-r7-check.py`. Checked against the prompt, `spec/03-invertibility-markings.md` §§3.7 and 3.9, and `notes/mark-schemes.md` §§2, 9.1, 9.5 and 9.6. Argument level, except the two files, which were run.*

**Verdict: CORRECT.** Q1 of r7 is false as posed, at dimension 1, and so is its AU variant. The separation argument has one small gap in how it treats evidence, and it is repaired in §3. **The kernel is not affected.** The failure is a property of the surface relation ≈, which is a congruence for evidence. It comes from user schemes only: none of the built-in marks or formers of §2 is shown to fail.

## 1. The example

- Q(a : p ⇒ q) := ∃ b, c : p ⇒ q, unmarked. R(f) := ∃ Z : ⋆. P(f) := ∀ δ : Π, f carries R, with Π = (i, j, p, q, a : (p ⇒ q)^Q). (The response's extra field Z_* plays no role in the failure.)
- Over Γ = (x, y : ⋆, f : (x → y)^P), put d := f ; 1_y. The cells a₀ := coh_{D, w→w}[f], with w = h ; 1, and a₁ := 1_d both have type d ⇒ d, and both carry Q by (S-coh′).
- Instantiating P's universal clause at (a₀, cohS) and at (a₁, cohS) gives two pieces of evidence for R(f), with projections Z₀ and Z₁. The type is Z₀ → Z₁.
- In T_≈, a₀ ≈ 1_d by (ii), so Z₀ ≈ Z₁ by congruence, and 1_{Z₀} has the type. In T nothing relates Z₀ and Z₁.

## 2. Every step is allowed

| Step | r7 | Spec |
|---|---|---|
| user schemes | §1.2 | §3.9 |
| a universal clause whose parameter is marked, and whose tested term is t itself | "a finite marked extension … its universal clauses can be instantiated". Nothing restricts the parameters or the resulting scheme | `mark-schemes.md` §2: a clause is any (Π, s, Q′), with Π a parameter context and s a term over t and Π. Marked parameters are not excluded |
| a clause cell of type ⋆ | not excluded | not excluded. §5 of the response avoids it, with a field s : x → y |
| (S-coh′) at a₀ and a₁ | yes: a₀ and a₁ are coherences in the coherence case | yes. Q's base is a 2-disk. At the generic identity 1_u both clause cells are the coherence u ⇒ u, so the generic check passes. Dimension 2 is the lowest at which the check applies |
| (S-coh′) as evidence that is stored in the term | "If e is built by (S-intro), (S-coh′) or a certificate"; evidence is part of the term in a substitution into a marked variable | §3.9 (S-proj) says the same; `cohS` is an evidence constructor in `Gray/MarkSchemes` |
| the instance is neutral, so its projection is a primitive term | "only at neutral evidence, such as a marked variable" | the same words. Universal clauses have no introduction rule, so there is nothing for the instance at a variable to reduce to |
| congruence through (S-∀) and (S-proj) | §3: "a congruence for every term former of §1–§2, **evidence included**" | the spec has no ≈ |
| Z₀ → Z₁ is a type of T | yes, both tuples are typed in T without conversion | yes |

The clause (ii) is used only at the reflexive pair w → w, so distributivity is not involved.

## 3. The separation

**The bit is stable under substitution: correct.** The bit of `cohS` at coh_{J, u→v}[γ] asks whether u is a variable of J. J, u and v are bound in the coherence, and substitution acts on γ only. A variable takes the bit of the evidence put in its place. Conjugation keeps the bit of the evidence it transports. The bit depends on the *evidence*, not on the cell: a₁ with intro evidence has bit 0. A bit read from the cell alone would not be stable, since a variable can become a coherence. This is why the parameter has to be marked.

**No binder abstracts over a Q-marked variable: correct.** I went through the binders of §2.
- *Positive contexts.* The table of §2.2 allows `inv`, `ps`, mix, grpd_k, ⋆^{≤n} and linv_p, and no user scheme.
- *BREP.* Λ binds Δ, which is positive. The index Θ is not bound in the body.
- *FULL.* It binds the unmarked point x or w. Q-evidence that (FULL-mark) might supply is neutral and has bit 0 on both sides of a substitution.
- *SUB, Fib, DESC, LOC-fib, truncation, planar substitution.* They bind only generic cells and pairs without user marks.
- *Opaque definitions.* Their arity may contain a Q-marked variable, but none is declared here, and any could be unfolded.

So the bits of a body are fixed by its ambient context, and the interpretation of a body commutes with β. This is the step where a careless version would fail: with an *unmarked* parameter a, a bit read from a would change under β.

**One gap, repaired.** Formula (3) sends an instance to the intro evidence with the selected field. When P's evidence is a conjugation, the instance expands to a *conjugation* of R-evidence (`mark-schemes.md` §9.6), and its translation is then a conjugation, not an intro. The two have the same projection, but they are different evidence, and evidence is part of terms, so (4) holds only up to that difference. The response checks the projection and not the evidence.
- *Repair.* R has one unmarked field and no other content. Translate **every** piece of R-evidence E, variables included, to intro_R(⟨π_Z(f; E)⟩), with the projection computed. Then instances, conjugations, generic evidence and variables all agree on the nose, and (3) and (4) hold as stated. The same repair covers a suspended P that has generic evidence.

**The property conditions (§4.2): correct, and shorter than written.** Q and R are unchanged by the translation, so permissions for them carry over. A first proof that P is a property scheme uses no permission for P. Its translation would join the first fields of the triples (⊤, …) and (0, …), against item 10. So P never gets a permission.

**The conclusion.** At x = y = ⊤, f = 1_⊤ and the triple (⊤, ⊤, 0), a term Z₀ → Z₁ gives ⊤ → μ(X), against item 10. Correct.

**Dimension.** Z₀ → Z₁ is already a type of dimension 1, and ⋆ is inhabited by ⊤, so 1 is least.

**The version of §5: correct.** With C : ⋆ and f : (⊤ → C)^P, the fields are points s₀, s₁ of C, and the type is ⊤ → Hom_C(s₀, s₁). An inhabitant in T would join any two points of any object. At C := A\B that joins any two parallel maps, against item 10. Currying through I ≅ ⊤ is as §2.7 allows. There is no generic evidence for P here, since no 1-cell is a coherence in the coherence case.

## 4. Is it the kernel or the surface?

**The surface.** The kernel never identifies a₀ with a₁. That Z₀ and Z₁ are unrelated is right in the kernel: in the semantics of Theorem 9.5 (`mark-schemes.md`), a tower for a universal clause is a function on the *set* of parameter instances, and it may take unrelated values at two cells that are joined but distinct. No inconsistency follows and no kernel rule has to change.

Two remarks for the kernel:
- A user scheme with a universal clause has no introduction rule. So P can be assumed, and the assumption can be discharged only by a neutral one. The example needs a kind of hypothesis that no construction supplies.
- The built-in schemes with universal clauses, `ps` and `grpd_k`, ask for `inv`, which is a property. They do not fail in this way.

## 5. What follows for ≈

The failure has a general form. **An evidence constructor that has arguments, and stays neutral, is a former with no action, unless its conclusion is a property scheme.** Under the present rules the neutral constructors with arguments are:

| Constructor | Conclusion | Problem? |
|---|---|---|
| (S-∀) at a variable | any scheme | **yes, this response** |
| (FULL-mark) | property schemes only | no |
| (BREP-mark), (SUB-mark), (SUB-tail) | built-in marks | no |
| (opq-mark) | any mark of the body | no, since the arguments are rigid |
| the mark of a cone leg p_t at a marked t of Θ | r7 §2.3 says "Marked variables of Θ give marked p_t", without saying which mark | **yes, if it may be a proof-relevant user scheme.** The spec gives `inv` (ch. 6 §6.1), and then no |

**Recommended repair for the prompt.** Two sentences:
1. In "Schemes": *the scheme that a universal clause concludes is a property scheme.*
2. In §2.3: *variables of Θ may be marked `inv` only, and then p_t is `inv`.*

*Why the first removes the example (argued).* Let δ₀ ⇝ δ₁ be the comparison that T has for a ≈-step between the parameters. Marked entries move by (S-conj). It gives an `inv` cylinder s[t, δ₀] ⇝ s[t, δ₁], and conjugating the first instance along it gives a second piece of evidence for s[t, δ₁]. The conclusion is a property, derivably in T, so the projections are joined, compatibly in every dimension. The parameters may stay proof-relevant. I do not claim that this makes Q1 true.

The alternatives, compared:

| Repair | Keeps | Loses |
|---|---|---|
| conclusions of universal clauses are property schemes | `ps`, `grpd_k`, and every universal scheme with an `inv` conclusion; full congruence | universal schemes that choose data, such as "every y has a chosen lift" |
| neutral instances rigid for ≈, like opaque definitions | every scheme | conversion inside their parameters; another exception in the definition of ≈ |
| no user schemes in the prompt | the question about the built-in kernel | nothing for r7, but the surface must still decide what ≈ does with user schemes |

For the kernel, declarations can stay as general as they are. For the surface, the first repair can be combined with the second: congruence where the conclusion is a property, and rigid otherwise.

## 6. The two files

- `kcheck semistrict-surface-heads-r7.ktt` (built from `checker/`): 13 items, 0 failed. The two expected rejections are rejected for the stated reason. It confirms that a₀ and a₁ have literally the same type and are different terms, and that T has a cell between them.
- `python3 semistrict-surface-heads-r7-check.py`: 768,000 evidence substitutions and 27 instances of (ii), all assertions pass.
- As the response says, neither file tests the universal clause or the non-inhabitation. Those rest on the paper argument.

## 7. What it settles

- **Q1: no**, in dimension 1, for r7 as written. **Q2(i): no**, for the same reason. Q2(ii) fails as well if §1.2's user schemes are kept.
- **Q3: no.** The failure does not come from the written form that a mark rule matches.
- **Open:** Q1 with the two sentences of §5 added, the fibre uniqueness list of Q2(iii), and (G). The response says nothing against them.

*This is the second artificial failure through user schemes, after the attack test's. The earlier tests of the prompt, mine included, looked at projections at conjugated evidence and at FULL, and not at universal clauses.*

## 8. Owner

"Settle what the surface may identify": the prompt's two sentences, and the rule for ≈ at user schemes.
