# r7: one general condition on raw syntax (2026-12-22)

*Second reading of `archive/conjectures/retired/semistrict-surface-heads-r7.md` as of PR 2110, by the thread that owns the kernel's raw syntax (spec §1.1). By hand, not machine-checked. Ledger S66(c).*

**Verdict.** The changed parts of PR 2110 are right. The list of displayed parts still had one gap that gives a counterexample (§2). The list is replaced by one condition, (D) (§3). I found no counterexample to the text with (D) (§4).

## 1. What a reader had to infer

| Expression | Left to infer in PR 2110 | Matters for Q1? |
|---|---|---|
| hyp_a, inst(e, δ), π(t; e) | which scheme of the variable, and which clause | **yes** (§2) |
| δ in inst(e, δ) | the telescope it maps into, which depends on the scheme | **yes**, same example |
| evidence from closure and entailment rules | the rule and its parameters, including those that the subject does not mention | the supplied cell was ambiguous already in T |
| (FULL-mark) | the point p, if c does not mention x | ambiguous in T; no counterexample found |
| scheme parameters | "a context with a generic cell" could be read as allowing parameters besides t | yes under that reading; the text now says closed, over a disk (`mark-schemes.md` §2) |
| conversion of evidence | the rule was stated for terms only, but item 5 uses it for evidence | a missing rule, now stated |
| ⟨h⟩, ι, lifts | the whole sub-object, not only L | already in the spec's table |
| coherences, o[σ], operation symbols, positive contexts, Λ, cones | nothing: the shape or the name fixes the telescope | no |
| the judgment `t inv` | its derivation | no: `inv` and `ps` are properties, and the rules read only the text and the context |

The spec's table (§1.1) had the first two gaps too: it said that δ is a substitution into "the context that the clause binds", without naming the scheme or the clause. The last two rows of the table are corrected.

## 2. A fourth counterexample: an unnamed scheme

It is in item 5 of the request. One variable g carries two schemes P and P′ whose clauses differ only in a parameter a : u ⇒ u against a : u ; 1 ⇒ u. The expression inst(hyp_g, (x, y, f, α)) is then an instance of P′ in T and of P in T_≈. The subject g : ⊤ → ⊤ is the same in both. The previous text blocks this only if α inside δ is annotated with its own boundary, and its remark that arities pass the faces suggests that no annotation is needed.

## 3. The condition

(D): an expression names the rule that builds it, and records each premise as a complete judgment. A part may be left out only if a typing-free operation that commutes with substitution computes it.

*Consequence.* Every judgment recorded in a T-expression is derivable in T, by induction on the expression: T has no conversion step, and the rule and its premises are read off. So an illegal step can hide in a T-type only at a parameter that is not mentioned, or at a projection or instance that is computed. All four counterexamples are violations of (D).

## 4. Attacks on the text with (D)

- *Unmentioned parameters.* T needs some inhabitant of the rest of the telescope. The parameter can be corrected by the unit or associativity cell, and its evidence by conjugation. This is Q1 for telescopes.
- *Vanishing evidence.* Take Q(a) := ∃ Z, m with m : ⊤ → O′[Z; p, q, a] for a rigid O′, so that m ties Z to a. In T_≈ such an m at α : f ⇒ f comes only from a universal clause over a : u ⇒ u. The clause can be used in T at the corrected cell, with the same Z. If Z depends on a, the text of Z records a's type.
- *Linking two parameters* by a cell ℓ between a : u ; 1 ⇒ u and a corrected a′ : u ⇒ u: the canonical coherence is a T-value for ℓ.
- *Unrecorded derivations of marks.* They give only property marks. If the text is a T-expression, the mark has a T-derivation as well.

None of this is a proof of Q1.

## 5. Agreement

The owner of the request ("Settle what the surface may identify") tried to break §2 and could not, and agreed to (D) and its consequence. Its one change is taken in: conversion of evidence rewrites the recorded subject to the new type.
