# How the formers enter the Rocq kernel

*Thread "Move the formalization to Rocq", 2026-12-22. Ledger S86. Status: read twice independently (adopt, with changes, all listed below); the generic part is built in `rocq/Kernel/`. The rules are those of `spec/`; this note says only how Rocq represents them.*

**Summary.** Every former is a closed head applied to a substitution, exactly as `coh` is. A former is described by one record (closed premises, arity, result type, marks), and there is one term syntax, one typing judgment and one checker, all generic in that record. Universal properties refer to a *declaration*, a closed piece of data with parameters, in the way an inductive type with parameters is declared once and then used at many arguments.

The prototype is `rocq/Design/HeadKernel.v` with `rocq/Design/HeadExamples.v`. It is a program with examples, with no judgment and no soundness proof.

## 1. Syntax

```
A ::= ⋆ | t →_A u
t ::= x | coh_{Δ,A}[σ] | k⟨I⟩[σ]           k a kind, I its index, σ its arguments
I ::= a finite list of contexts with marks, types, terms and substitutions
```

- **k** is a finite tag with numbers in it: `all`, `leg`, `lam`, `beta`, the (DES) destructors, `full`, `sub`, an opaque definition's name, and so on. Every count a rule needs (a number of parameters, a position, a level) is stored in k and never recovered by matching. Recovering one by matching gave a real defect in Agda (`CaTTExp.Binder.SubSideUnstable`).
- **I is closed data**: a first context P of parameters, and pieces over P. Substitution does not enter I: k⟨I⟩[σ][τ] = k⟨I⟩[σ[τ]].
- Evidence, where a head consumes it, is one more argument of that head (§4). It is not in R1.

The port's `operation` constructor stores the arity and the result type in each occurrence. Here they are computed from (k, I), and the occurrence stores the index instead.

## 2. One rule

A partial function `rule_of k I` gives a record:

| Field | Content |
|---|---|
| parameters | the length of P |
| premises | a list of judgments over P, or over P followed by bound variables: Δ ⊢, Δ ⊢ t : A, Δ ⊢ σ : E, Δ ⊢ t m |
| arity, with marks | a closed context that starts with P |
| result | a type over the arity |
| declared | the marks that every occurrence has. They are computed from the index, so the generic operation of an `inv` entry, which is a `lam` whose body is π ; d, is declared `inv` (BREP-mark), and so are opaque definitions and the DESC symbols |
| lifted | whether the occurrence is also `inv` when all its lifted premises are |
| shape | what a coherence reads when the former occurs in its type: only the (DES) destructors have one, and every other former is rejected there |

The typing judgment has the structural rules, (coh), and

```
rule_of k I = r      Γ ⊢ σ : r.arity, with its marks      r.premises hold
──────────────────────────────────────────────────────────────────────────  (head)
                    Γ ⊢ k⟨I⟩[σ] : r.result[σ]
```

(op), (DES), opaque definitions, BREP, FULL, SUB and the DESC symbols are values of `rule_of`. So these theorems are proved once, for any `rule_of` whose arity and result are well scoped: weakening, substitution, uniqueness of types, stability of marks, checker soundness and completeness. Adding a former means adding its record, with two obligations of its own: the rule commutes with unfolding opaque definitions, and the result is a well-formed type when the premises hold. Scoping is a Boolean test on the record, so it needs no proof.

**The checker** runs on fuel, because a premise can mention a context that is not a subterm of the occurrence. Running out of fuel is a separate answer from rejection. Soundness does not mention fuel. Completeness says that enough fuel exists for every derivable judgment, and a further theorem is owed: every raw term has enough fuel. That theorem is what makes the judgment decidable.

## 3. Declarations, and the S79 counterexample

Write E for a closed context whose first q entries Q are parameters and whose other entries are a positive context Δ. BREP at Φ = X_i is then:

| Head | Index | Arity | Result |
|---|---|---|---|
| `all` | E | Q | ⋆ |
| `leg` | E | E | ∀_E[id] → X_i |
| `lam` | P; E; υ : P → Q; W; c over P, Δ[υ] | P | W → ∀_E[υ] |
| `beta` | the same | P, Δ[υ] | Λ[id] ; π_E[υ, id] ⇒ c |
| `lam_cell` | P; E; υ; W; u, u′; α over P, Δ[υ] | P | u ⇒ u′, `inv` when α is |
| `beta_cell` | the same | P, Δ[υ] | Λα ▹ π ⇛ α, `inv` |

A model of Δ is just a substitution into E, so the leg needs no separate notion of model. All result types are obtained by ordinary substitution into closed data. Since `lam` names its target as ∀_E[υ], a map into ∀_E can be made over any parameter context P.

This answers the objection that decided S79 against closed heads as first encoded. There (`CaTTExp.Binder.Lift`), every occurrence was closed again over its own context, so two uses of one ∀ could get different closed forms, and the composite β ∗ β⁻″ of `notes/catt-aesthetic-audit.md` §3.4.1 had no closed counterpart. Here both uses name the same declaration, with parameters, and the composite is accepted with no comparison cell: `HeadExamples.composite_accepted`, with `bodies_meet` for the forced middle cell. The same file has the wrong-end control. No reopening, re-closing or placeholder targets are needed.

**What remains of the cost.** Two *different* declarations with equal instances are different objects. An example is one over (A, B) used at (A, A) and another over (A) (`other_declaration`). They are joined by the usual comparison map. A development that states a declaration once and uses it at arguments never meets this. For open surface terms, the elaborator has to choose declarations. *Conjecture:* if it abstracts the maximal subterms free of bound variables, and identifies two of them exactly where typing requires it, then closing commutes with substitution, so no comparison is ever inserted. This is an elaborator matter, and the kernel's correctness does not depend on it. Owner: "Build comparison cells for closed binders".

## 4. Marks and evidence

**Marks are read at the occurrence.** The premises of (head) are checked with P's variables carrying the marks that σ's terms have in Γ, not only those that P declares. This is how (COH) already reads F(Δ, μ_γ). So an index declares a mark on P only when every use must have it, two uses of one head can meet the same premise for different reasons, and (LIFT-inv) is one line: k⟨I⟩[σ] is `inv` when its lifts are `inv` under the induced marks. In the prototype one term is `inv` exactly when its argument is (`lifted_inv`, `lifted_not_inv`), and the derived η is `inv` because β is (`eta_inv`). Object marks (`grpd_k`, relative marks) are induced in the same way; the prototype handles only `inv`.

Substitution stability needs one fact beyond the port's: the judgment is monotone in the marks of the context.

**Evidence** is designed in [rocq-evidence-substitution.md](rocq-evidence-substitution.md) (R6). Equality of terms stays syntactic. Evidence sits inside a term only where a head consumes it, as (DES) does. Elsewhere it is part of the derivation, and the checker takes it as a separate certificate. A substitution then comes with the evidence that its terms have the marks of its variables.

**Marks of composites and objects (R1b).** (FULL-mark), (SUB-mark), (SUB-tail) and the relative `grpd` of (BREP-mark) are clauses on terms other than the former itself. Three things are needed, and the readings show that none can be left out:

- a field for a mark that a composite gets from its last cell ι;
- in a premise, a composite that ends in a parameter counts as ending in ι when the argument for that parameter does. Otherwise an open derivation has no counterpart. So "ends in ι⟨I⟩" is induced on parameters like the other marks;
- types in the mark judgment, because (SUB-tail), the domain test of (SUB-mark) and (OBJ-k) read the 0-target or the level. (FULL-mark) at an object mark also needs heads that produce its datum.

**Declared marks in (PAR).** Its condition "not marked inv or grpd_k" reads the marks that the context declares, never derived ones, because derived marks can grow under substitution.

**Results with several parts** (the cells of a cone, κ, the DESC data) are sibling heads with the same index and a number in the name.

## 5. Trusted algorithms

`rule_of` calls these, so they are part of the kernel, and each needs a theorem that its output is well typed:

- **Instantiation** of a declaration along υ (in the prototype).
- **Positivity** (spec §9.3's `acc` and `lim`, the entry forms with base parts, and the table of marks).
- **Cones** over a diagram with composite boundaries, and precomposition of a cone with a map.
- **Actions of sources and cylinders** for the cone rule at X_i, with the filler K₁ up to dimension 1. Above that, the filler is part of the index and is checked, so no search enters the kernel.
- **Whiskering by π** in every dimension.
- **Φ's action on cells** of model morphisms, with its fillers in the index.
- **The generators of W ⊗ Dᵏ⁺¹**.
- **Descent pasting** along composite faces.

The last four were missing from the first version and come from the second reading. DESC's records use BREP's declarations, so R6's DESC symbols come after R2 and R3.

Because indices are closed, none of these has to commute with substitution, which was the bulk of the Agda binder proofs. They still have to be proved well typed. Typing of the cone rule's cylinders was only ever checked on examples in Agda.

## 6. Order

1. The generic kernel of §1–2 with (DES) and opaque definitions as its first heads. **Done**, `rocq/Kernel/`. Each premise context that starts with P needs a `has_ctx P` premise in the records of `lam`, `beta`, `lam_cell` and `beta_cell`, which the prototype omits.
2. BREP at Φ = X_i without the cone rule, FULL and SUB; positivity; evidence.
3. The cone rule at X_i; BREP at a general Φ with its cells u and w.
4. DESC's operation symbols; chapter 8.
5. The shared-term checker on the new syntax, and the cross-check with the native checker.

**Chapter 8.** Multimaps are ordinary terms, maps ⟪L⟫ → Z, where ⟪S₁ … S_k⟫ is a head on objects and a singleton list is never formed. So neither a second judgment nor a new type former is needed. Planar substitution and (SLOT-coh) are heads. The gap marks mix(P|Q) are a new kind of mark that carries positions. How the right residual is encoded waits for "Settle chapter 8's multimap judgment", which is choosing between two forms.

## 7. What the reader is asked to attack

1. Is a rule of kernel-summary §5–7 not expressible as a `rule_of` record?
2. Does reading marks at the occurrence accept something the open rules reject, for instance a premise that holds only under marks that the index's own typing then relies on?
3. Is there an open derivation with no counterpart using declarations, other than up to the choice of declarations?
4. Is some side condition unstable under substitution, now that only the marks of the arguments can change?
