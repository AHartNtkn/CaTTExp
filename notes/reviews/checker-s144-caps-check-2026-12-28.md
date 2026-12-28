# Review of PR 4186: S144, removing the fixed caps

I reviewed the PR head against origin/main (three-dot diff), built it, and ran the default corpus, which passes.

**Verdict: passes.** All four loops terminate without their caps. No change makes the kernel accept anything outside the rule it implements, and two of the changes are not in the kernel at all. One comment states the wrong reason for termination (F-1).

## The four loops

| Loop | Where | Why it terminates | Effect on acceptance |
|---|---|---|---|
| `full_mark`'s walk to ι_F | check.rs, kernel | Each step goes from a `comp0` term to its argument `g[4]`. Terms are hash-consed and acyclic, so each step lands on a proper subterm, and every other case breaks. | The old cap made (FULL-mark) miss ι_F at depth > 64, which turned accepts into refusals. Without the cap, the mark is found exactly when the rule says, and nothing beyond (FULL-mark) is accepted. |
| `id_of_x` | check.rs, kernel | idᵏ(x) has dimension dim(x) + k, so a t of dimension d can only be idᵏ(x) with k ≤ d. The loop now tries k ≤ d + 1 times, which is enough, and an `infer` failure returns false. | It now accepts iterated identities of X above depth 3 as arrow vertices in S74 positivity. Those are the vertices of P_m(X), a limit of the constant diagram at X, which is positive at every m. `src_action` still refuses diagram cells above dimension 1 that mention X ("not in this slice"), so an initial model with such a source is still refused at the cone rule. Positivity alone admits nothing that has no built rule. |
| `fill`'s β normalisation | fill.rs, elaborator | See F-1. The loop does terminate, but not for the reason the comment gives. | Its output is re-checked by the kernel ("re-checked by the kernel"), so this cannot make the kernel accept anything. |
| T₁'s boundary closure | insert.rs, elaborator | A term goes into `todo` only when it first goes into `out`, and the new terms are coherence terms in the boundary of the type of a term already in `todo`. Their dimension is strictly lower, so the closure is finite by descent on dimension. | It is an insertion heuristic, and its result is re-checked by the kernel, so it cannot widen acceptance. |

## F-1: the termination argument for fill's β loop

The new comment says "the sequence is deterministic, so it either reaches a normal form or revisits a path". That is false as a general statement. A deterministic rewrite can diverge through ever longer paths without ever revisiting one. The `seen` set catches cycles, not divergence.

The loop does terminate, but for a structural reason. `beta_redex`'s redexes are of three kinds:

- **The cone β, [Λ(c⃗), π_v] ⇒ c_v.** c_v is a subterm of Λ(c⃗), so the path's total term size strictly decreases.
- **G, [υ]_X ; [σ] ⇒ [σ].** It removes an atom.
- **β at an entry, [υ_j, [σ]] ⇒ [σ], S([σ]) ; σ_j.** This is also the old Λ ; rec ⇒ c[σ]. The lift moves one place left past a constructor atom. Everything it leaves on its right comes from σ, which is a subterm of the lift.

Order the lifts from left to right. The first lift only consumes atoms that were to its left in the original path, because nothing is ever produced to its left, so it takes finitely many steps and produces finitely many atoms. Each later lift then consumes finitely many atoms in turn. Any new lift comes from some lift's σ and is a proper subterm of it, so induction on (position, term size) bounds the whole process.

Fix: replace the comment with this argument, or point to it. If a new kind of redex is ever added that breaks the argument, a hang would be worse than the old cap's clean refusal. Whoever adds such a redex should revisit this.
