# Check of the r7 answer "Specialization of a marked family" (2026-12-22)

*Independent check of `conjectures/answered/semistrict-surface-heads-r7-display-analysis-2026-12-22.md` against r7 at `c52aa8b6`. Argument level, except where a checker run is named. Ledger S66(c).*

**Verdict.**
1. The answer is correct: Q1 as asked, with further rules, is false at dimension 1, and so is Q2(i).
2. The case with no further rules is **also false** (§5, argued; the derivation is machine-checked for a stand-in). The answer leaves that case open. (BREP) already has the shape that the added rule has, because a leg specializes a bound term and the cone cell relates two specializations of it.
3. Restricting the further rules therefore does not repair Q1. The defect is that conversion leaves no trace in the raw syntax. Recording it (§6) blocks every counterexample known so far. Conservativity with that change is open.

## 1. Rule (3) is allowed and sound

- It concludes `inv`, a property mark, and adds no term. Its premises are ordinary judgments and two substitutions, F[t, ε(t)/b] and F[t, d/b]. None of them compares writings, and no result type is computed from a body. r7 §3 does not forbid a bound premise, or a second premise that uses its specialization.
- *Sound:* H has no clauses, so its structure at any cell is unique. The two substitutions then have the same interpretation, F₀ ≃ F₁, so V ≃ ⊤ and every V → ⊤ is invertible. Opaque symbols are read through their bodies, as in item 10.

## 2. The specialization is literal

In §2.1 the bound evidence ρ(f) has its recorded subject rewritten from f;i ⇒ f to i;f ⇒ f, which is r7's conversion rule for evidence. At f := i both are i;i ⇒ i. The recorded substitution of (opq-mark) becomes [⊤, ⊤, i], as in the raw evidence. (D) asks for the premises of rules *of T*, and conversion is not one, so nothing records that a conversion was used. Hence F₁ = B literally, with every boundary, subject, scheme and rule name displayed.

## 3. The raw separation holds

- *Lemma on selected evidence.* Correct. In T, (opq-mark) of R at type (i;f) ⇒ f forces f;i = i;f as expressions, so f = i, which fails for a variable. Specialization does not change the constructor of a piece of evidence.
- *Statement (5).* Correct, with its restriction to unselected evidence. The only place where substitution could change the reading is a hypothesis of an H-marked variable. No binder of §2 binds one. Rule (3) does, and only with ε(t) or d, which are unselected by the lemma.
- *Rule (3) in the target.* p ; l is invertible, two maps into ⊤ are joined, and the constant-body FULL step turns the evidence into a bare mark. Correct.
- *Runs.* The `.ktt` gives 26 items, 0 failed. The `.py` gives 163,220 arguments and 12,768 substitution checks, and passes. They test only the syntactic steps, as the answer says.

## 4. Rules in the kernel with the same shape

The dangerous shape has three parts: a premise over a bound variable; its specialization in the conclusion or in another premise; and a conclusion that does not display the general premise.

| Rule | Bound premise | Is it specialized elsewhere, without being displayed? |
|---|---|---|
| (BREP) β, cone cells, Λ on cells | the body c over Δ | **yes**: c[σ] and c[τ] can be related by a type that does not mention c |
| (INV-pt) | w ; α `inv` at a generic point | no: α does not mention w |
| (FULL-uni), (FULL-lift), (SUB-uni) | c(w ; h) with its evidence | ⟨h⟩ displays the evidence; no rule computes it at a point |
| (S-∀) | none: δ is supplied, not generic | no |
| (T-hom-pt), (T-init), (DESC), (FIB-tr) | component tests and fillers | I found no instance; not searched exhaustively |

## 5. A counterexample with built-in rules only

**Declarations.** H is the scheme on 2-cells with no clauses, and 1 is an identity.
- R[X, Y, h] : (h ; 1_Y) ⇒ h, opaque, body the right unitor, exported mark H. Its evidence is ρ(h).
- K[X, x, s, k, a] : (x ; s) ⇒ x, opaque, with arity X : ⋆, x : ⊤ → X, s : X → X, k : (x ; s) ⇒ x, a : ((1_X ; s) ⇒ s)^H. Its body is k, and it exports no marks.

**The type.** Over Γ = (B : ⋆, b : ⊤ → B, ℓ : (b ⇒ b)^inv), let ru_b : b ; 1_B ⇒ b be the right unitor and λ := ru_b · ℓ. The type is

> K[B, b, 1_B, λ, R[B, B, 1_B]; ρ(1_B)] ⇛ λ.

It is a T-type: R[B, B, 1_B] has type (1_B ; 1_B) ⇒ 1_B, which is what K wants at s = 1_B.

**In T_≈ it is inhabited.** Take the positive context Δ = (X, x : ⊤ → X, s : X → X, k : (x ; s) ⇒ x) and M := μΔ.
1. Over Δ, c := K[X, x, s, k, R[X, X, s]; ρ(s)] is typed by s ; 1 ≈ s ≈ 1 ; s, for the term and for the subject of its evidence. This is the only use of conversion, and it uses only (U).
2. Λ on cells gives two parallel 2-cells Λc and Λk of M.
3. The recursor rec_τ at τ = (B, b, 1_B, λ) factors through ⊤, up to an `inv` cell. The cone rule gives this at b : ⊤ → B, as a model morphism from (⊤, 1, 1, unitor) to τ. Its structure cell at s is the *twisted* cell lu_b · ℓ⁻¹ · ru_b⁻¹. That choice makes the structure cell at k exist.
4. Two parallel cells into ⊤ are joined. So Λc and Λk agree after rec_τ, and β gives c[τ] ⇛ k[τ] = λ. Here c[τ] is literally the K-application in the type.

**In T it is not inhabited.** Interpret K[X, x, s, k, a; e] as follows, and keep everything else.
- If e is (opq-mark) of R, use the right unitor of x. In T this evidence has type (1_X ; s) ⇒ s only if s ; 1 = 1_X ; s literally, so s is 1_X, and the unitor has the required type (x ; s) ⇒ x.
- For every other e, use k.

This commutes with substitution, for the reason in §3: the constructor of e is stable, and no binder of §2 binds an H-marked variable. K exports no marks and does not occur in coherence types, so every rule is preserved. An inhabitant would give ru_b ⇛ ru_b · ℓ, hence 1_b ⇛ ℓ, for every invertible loop ℓ. In the interpretation of item 10 this fails at B = the circle, with ℓ its generator.

**Dimension.** The type is a type of 3-cells. Cells between maps ⊤ → B correspond to maps from ⊤ into iterated homs, so there is a version of the form ⊤ → Hom(…), of dimension 1 (argued). Dimension 0 is ⋆, which is inhabited. The example also answers Q2(i), since it uses only (U). It uses DES, BREP, one scheme with no clauses and two opaque definitions.

**What is machine-checked.** `tools/researcher-checks/r7-builtin-2026-12-22/builtin-brep.ktt` (90 items, 0 failed). The checker has neither conversion nor user schemes, so the run has:
- K rejected in the bound term and accepted at s = 1_B, with the T-type accepted;
- steps 2–4 in full, for a stand-in K′ whose last argument is wanted at s ; 1 ⇒ s, so that c is typed without conversion. These steps use c only as a cell (x ; s) ⇒ x;
- the last step of the separation, from ru_b ⇛ λ to 1_b ⇛ ℓ.

The interpretation of K, its commutation with substitution, and the evidence for H are by hand.

## 6. Repairs

- **Restrict the further rules** (the answer's §4). Not enough, by §5.
- **Restrict BREP bodies** so that no rigid application in them has an argument typed by conversion. This blocks §5 but not rule (3), and makes conversion fail under binders.
- **Record conversion in the raw syntax** (recommended). If t : A is used at B by A ≈ B, write (t ▷ B), and likewise for evidence. The node stays under substitution, also when A and B become identical. Outside rigid arguments t ≈ (t ▷ B); inside them the node counts. A T-type contains no such node.
  - It blocks §5 and the answer: the specialized argument is R[B, B, 1_B] ▷ (1 ; 1 ⇒ 1), and not R[B, B, 1_B].
  - It blocks the undisplayed-boundary, subject and scheme examples of r7 item 5 for the same reason.
  - It agrees with insertion. A coherence inserted at a generic s does not disappear at s = 1, so an elaborator also gives a K-application different from the raw one.
  - Cost: the surface has two applications that print alike and are not identified, one with a recorded conversion and one without.
  - Not proved: conservativity with this change. The remaining places where a node can vanish are those of r7's display lemma: a parameter that is not mentioned, and a computed projection or instance.

By the count of the earlier r7 readings, the answer is the fifth and §5 the sixth counterexample in which a step typed by conversion becomes invisible. The next version of the question should therefore state recorded conversion as its one condition, and not add another restriction on rules.
