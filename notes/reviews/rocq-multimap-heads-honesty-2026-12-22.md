# Honesty review: chapter 8's multimaps in the Rocq kernel (PR 1942)

2026-12-22. Reviewed at `dc2a492f`: `rocq/Kernel/Multimap.v`, `MultimapExamples.v`, and the `multimap` case in `Names.v`. Compared with spec §8.1, `spec/kernel-summary.md` §8 and `notes/archive/rocq-kernel-design.md` ("Chapter 8").

**Verdict: passes.** There are no hidden axioms, the theorems are not weakened, and the examples pass and fail for the reasons they give. One comment is out of date (point 1). The other points are for later parts of R8 and do not block the merge.

## What was checked

- **Build.** A clean full build succeeds, both on the branch and on a trial merge with main at the time of review.
- **Axioms.** `rocqchk` on `MultimapExamples` and `Names`, with their dependencies, reports no axioms, no type-in-type, no unsafe fixpoints and no assumed positivity. `Print Assumptions` is empty for `kernel_conservative`, `kernel_type`, `kernel_typed_decided`, `kernel_substitution`, `refuted_term_sound`, `primitive_natural`, `primitive_results_typed` and `mm_result_typed`.
- **Statements.** The diff changes no theorem statement in `Names.v`. The two section hypotheses of `Multimap.v` (no definition has a multimap's name; the kernel has the multimap rules) are discharged in `Names.v`, at every index.
- **Rule against spec.** From f : ⟪L₁, X, L₂⟫ → Z and g : ⟪Φ⟫ → X the rule gives ⟪L₁, Φ, L₂⟫ → Z, which is §8.1's f ∘ (1_L, g, 1_R). It is a head, so its laws are not equations, as the spec requires. The inferred type is the stated one at (a, b, c) = (0,0,0), (3,2,1), (0,4,5) and (6,0,0).
- **The rejections.** The context of `wrong_slot_rejected` is well formed, and the composite is still rejected with more fuel. `mm_list 0` is accepted on two objects and rejected on one, so `singleton_rejected` fails because of the number of arguments.
- **More rejections**, each with one thing wrong in a well-formed context: g with the wrong target, Φ in the wrong order, the wrong Z, the wrong slot index, and f and g exchanged. All are rejected. The corrected versions of the Φ and slot cases are accepted.
- **More acceptances.** Substitution at the first and last slots; a repeated input, where the index chooses the slot; both ways to associate three multimaps, which get the same type; a multimap as an argument of a coherence of L; and an opaque definition whose body is a multimap composite, which unfolds to that composite.
- **Coherences.** A coherence whose type contains a list is rejected, including one that would give a map ⟪A, B⟫ → B.

These tests were throwaway and are not in the repository.

## Points

1. **Out of date: "marks wait for R1b".** R1b is done and is in this branch (`Kernel/Worlds.v`). The comment in `Multimap.v`, the README row and the PR description should say that marks of multimaps are not encoded yet. At present a composite of two `inv` maps is not `inv`. That is sound, but it is a restriction.
2. **Lists can be bracketed.** Spec §8.1 says that the list is never bracketed. Here ⟪P, Q⟫ is an object, so ⟪A, ⟪P, Q⟫⟫ is a different object from ⟪A, P, Q⟫. Substituting the identity of ⟪P, Q⟫ turns a map out of ⟪A, ⟪P, Q⟫⟫ into a map out of ⟪A, P, Q⟫ (checked). No rule in this PR is meant to give the converse, and the direct attempt is rejected. The rules are sound with ⟪P, Q⟫ read as P ⊗ Q. But the identity of ⟪P, Q⟫ is then a pairing without the row that the spec's derived ⊗ has. R8 has to say how ⟪P, Q⟫ relates to that ⊗: either it gets the row, or a list is allowed only as the source of a map.
3. **Two composites of ordinary maps.** `mm_psub 0 0 0` and the composite of L both compose X → Y → Z, and nothing relates them yet. (SLOT-coh) should have the comparison as an instance, and its file should have it as an example.
4. **Not covered, as the PR says or implies:** the empty list and empty Φ (they need ⊤, R2), shape inputs, gap marks, and (SLOT-coh) with the slot action on cells.
5. **Suggestion.** Next to each rejected example, add one line that shows its context is well formed. The checker returns `None` for a bad context too, so the example alone does not show which was rejected.
