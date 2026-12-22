# How the formers enter the Rocq kernel

*Thread "Move the formalization to Rocq", 2026-12-22. Ledger S86. Status: proposed; the main mechanism is tested by a prototype; an independent reading has been requested and nothing should be built on this before it. The rules are those of `spec/`; this note says only how Rocq represents them.*

**Summary.** Every former is a closed head applied to a substitution, exactly as `coh` is. A former is described by one record (closed premises, arity, result type, marks), and there is one term syntax, one typing judgment and one checker, all generic in that record. Universal properties refer to a *declaration*, a closed piece of data with parameters, in the way an inductive type with parameters is declared once and then used at many arguments.

The prototype is `rocq/Design/HeadKernel.v` with `rocq/Design/HeadExamples.v`. It is a program with examples, with no judgment and no soundness proof.

## 1. Syntax

```
A ::= ⋆ | t →_A u | (L ▸ Z)                L a list of objects; unary maps are ⋆-arrows
t ::= x | coh_{Δ,A}[σ] | k⟨I⟩{e}[σ]        k a kind, I its index, e evidence, σ its arguments
I ::= a finite list of contexts with marks, types, terms, substitutions, and evidence for I's own premises
```

- **k** is a finite tag with numbers in it: `all`, `leg`, `lam`, `beta`, the (DES) destructors, `full`, `sub`, an opaque definition's name, and so on. Every count a rule needs (a number of parameters, a position, a level) is stored in k and never recovered by matching. Recovering one by matching gave a real defect in Agda (`CaTTExp.Binder.SubSideUnstable`).
- **I is closed data**: a first context P of parameters, and pieces over P. Substitution does not enter I: k⟨I⟩{e}[σ][τ] = k⟨I⟩{e[τ]}[σ[τ]].
- **e** gives evidence for marks that the arguments must have and that the mark judgment does not find by itself (§4).
- (L ▸ Z) and evidence are not in the prototype. The form (L ▸ Z) waits for the reading of chapter 8 described in §6.

The port's `operation` constructor stores the arity and the result type in each occurrence. Here they are computed from (k, I), and the occurrence stores the index instead.

## 2. One rule

A partial function `rule_of k I` gives a record:

| Field | Content |
|---|---|
| parameters | the length of P |
| premises | a list of judgments over P, or over P followed by bound variables: Δ ⊢, Δ ⊢ t : A, Δ ⊢ σ : E, Δ ⊢ t m |
| arity, with marks | a closed context that starts with P |
| result | a type over the arity |
| lifts | the cells whose invertibility makes the occurrence `inv` (none for an object, the empty list for a comparison cell, θ for a lift of θ) |

The typing judgment has the structural rules, (coh), and

```
rule_of k I = r      Γ ⊢ σ : r.arity, with its marks      r.premises hold
──────────────────────────────────────────────────────────────────────────  (head)
                    Γ ⊢ k⟨I⟩[σ] : r.result[σ]
```

(op), (DES), opaque definitions, BREP, FULL, SUB and the DESC symbols are values of `rule_of`. So these theorems are proved once, for any `rule_of` whose arity and result are well scoped: weakening, substitution, uniqueness of types, stability of marks, checker soundness and completeness. Adding a former means adding its record, with two obligations of its own: scoping, and that the result is a well-formed type when the premises hold.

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

**Evidence is stored, never searched for.** Two places need it: marks required of arguments (stored in e) and mark premises on cells over the index (stored in I beside the cell). Checking evidence is a Boolean function with a soundness theorem against spec §3.7's judgment. (DES) at evidence is the ordinary (DES) head whose application carries that evidence, so there are no separate inverse formers. Terms with different evidence are different terms.

**Hooks.** (FULL-mark), (SUB-mark) and (SUB-tail) are clauses of the mark judgment on composites that end in ι. ι's index is closed, so the test is syntactic equality and survives substitution.

## 5. Trusted algorithms

`rule_of` calls these, so they are part of the kernel, and each needs a theorem that its output is well typed:

- **Instantiation** of a declaration along υ (in the prototype).
- **Positivity** (spec §9.3's `acc` and `lim`, the entry forms with base parts, and the table of marks).
- **Cones** over a diagram with composite boundaries, and precomposition of a cone with a map.
- **Actions of sources and cylinders** for the cone rule at X_i, with the filler K₁ up to dimension 1. Above that, the filler is part of the index and is checked, so no search enters the kernel.

Because indices are closed, none of these has to commute with substitution, which was the bulk of the Agda binder proofs. They still have to be proved well typed. Typing of the cone rule's cylinders was only ever checked on examples in Agda.

## 6. Order

1. The generic kernel of §1–2 with (DES) and opaque definitions as its first heads, replacing `CoreOperations.v` and `KernelOperations.v`, with everything those files prove.
2. BREP at Φ = X_i without the cone rule, FULL and SUB; positivity; evidence.
3. The cone rule at X_i; BREP at a general Φ with its cells u and w.
4. DESC's operation symbols; chapter 8.
5. The shared-term checker on the new syntax, and the cross-check with the native checker.

**Chapter 8.** The intended reading is that multimaps are ordinary terms whose type is (L ▸ Z), so no second judgment is needed, with planar substitution and (SLOT-coh) as heads. This is a direction and not yet a design. It is settled together with "Settle chapter 8's multimap judgment", and the type former goes into the syntax in step 1 so that later steps do not change the mutual inductions.

## 7. What the reader is asked to attack

1. Is a rule of kernel-summary §5–7 not expressible as a `rule_of` record?
2. Does reading marks at the occurrence accept something the open rules reject, for instance a premise that holds only under marks that the index's own typing then relies on?
3. Is there an open derivation with no counterpart using declarations, other than up to the choice of declarations?
4. Is some side condition unstable under substitution, now that only the marks of the arguments can change?
