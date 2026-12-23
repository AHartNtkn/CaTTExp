# Should the kernel assume less where less suffices?

*2026-12-23, "Make the kernel uniform in CaTT style", at the coordinator's request. A judgment of [kernel-assumptions-2026-12-23.md](conjectures/answered/kernel-assumptions-2026-12-23.md), which gives smaller premises for the same conclusions. This note supposes that each step is right and asks whether the rules on the sheet should change. The correctness is checked by "Check the strict inner interchange proof" (§§1, 2) and "Prove the whole kernel sound" (§§3, 4). Nothing on the sheet changes before they report.*

## 0. Answer

| Step | On the sheet? | What it is good for |
|---|---|---|
| §1: (unit) and (unit-β) from one path from the lift to each morphism | **no** | every proof about all rules: a model has to give only the path, and no computation cell |
| §2, lists: only the residuals A\C and C/A in place of every cone of operations | **yes, if the reading holds** | the clause becomes shorter, and it is the usual rule for a residual |
| §2, disks: (shape) only for k ≥ 1 | **no** | one case less in proofs about all rules |
| §3: (nat) only at identities of T(σ) and at types ≡ | **no** | proofs about all rules: two cases in place of all types C |
| §4: the case ≡ only over one bare carrier | **no** | perhaps the same, at the cost of (prod) and last structures inside (nat) |

*The rule used to judge.* Fewer instances of a rule are not fewer rules. If a rule has a simple uniform statement, and a part of its instances follows from the rest, then the restricted rule is a theorem about the uniform one. It belongs on the sheet only if its statement is simpler too. "Smaller premises" is then a tool for proofs, where each instance costs work.

## 1. (unit) as one path

**The proposal.** For a generic h, a list k(h) of cells of type ≡, one for each entry, each over the ones before: r : move_D(q, z₀) ≡ z. With n(h) := k(a)⁻¹ · k(h), any p : C(a) is moved along n(h). At h = a the loop k(a) cancels against itself, so (unit-β) comes for free.

**Against S117.** The gap was that the rule promised a cell at each entry whose type nobody had written (`reviews/kernel-summary-newcomer-reading-2026-12-23.md` §2). The proposal writes the type, by recursion on the list of entries, and k covers the whole list, with the cells at operations and at cells of Δ. So the gap does not come back. *The test case:* Δ = (X, x, E : 1_X ≡ 1_X). If k_X is followed by the loop E, then the entry at x has to compare the lift's cell moved along k_X · E with h_x, and that fails. So the loop is decided. The proposal agrees with items 2 and 3 of `morphisms-by-contraction.md` §9, where the same list is derived from the present rule.

**What is new.** The paragraph "Back" there needs k to be the identity at h = [τ]. The proposal shows that this is not needed: any k can be normalised. That is a real gain for proofs.

**Why not on the sheet.** The type of k is part of the rule, so the checker has to write it. It contains move_D for each entry. move_D is not a former. It is a derived term, made by recursion on the dimension of D out of (coh′) and (coh-β) (`one-contraction-rule.md` §4, Step 1). So a program that writes terms would stand in the statement of a rule. Two such programs were removed this week, for the type of h_e and for (unit) itself. The recursion that remains, for the type of a morphism, only lists types. Also, the sheet would have (coh′) and (nat) as contractions and (unit) as a path, with one rule less and one definition more.

| | now | path form |
|---|---|---|
| rules | (unit), (unit-β) | (path) |
| definitions the checker needs | none | paths of lists, with move_D |
| form | as (coh′) and (nat) | different from both |
| to verify in a model | transport for every C, with its value at [τ] | the path only |

**Use.** The rows for (unit) and (unit-β) in Theorem R, canonicity and soundness: it is enough to give k, natural in the parameters. The choice of k is free, also at h = [τ].

## 2. Extra inputs

**Lists.** The sheet has the clause for "a cone of operations", which is a cone without cells. This limit on Δ is an exception that needs an excuse. For a cone with cells the statement is also true, but it is derived. The proposal shows that all cones of operations are derived as well, except the two residuals. Then the clause says only:
```
σ : (A, W₁, …, Wₙ ▸ C)    ⟹    [σ] : (W₁, …, Wₙ ▸ A\C),    [σ] ; ev ≡ σ        and the same for C/A
```
This is the usual rule for a residual, with a list on the left, as in the Lambek calculus. It is what the word "residual" means. The definitions of "cone of operations" and of the value σ_d on a list are not needed any more. For limits the sheet then says one thing: what holds for one input holds for a list, derived (§11, *Structures in multimaps*). **So this step makes the statement simpler, and I would take it** if the reading confirms the derivation for the empty list, the empty cone and the comparison cells.

**Disks.** For k = 0 the clause is derived too, from the residuals and the object with one operation ( ▸ X). But "k ≥ 0" is simpler than "k ≥ 1 and see below for 0". A cell of dimension 0 between multimaps is a multimap, and ⟦D⁰⟧ is an input that can be added. Leaving it out would make a hole in a uniform family. So k ≥ 0 stays, and the derivation of k = 0 is a remark.

## 3. (nat) at fewer types

**The proposal** keeps (nat) at the identity T(σ) → T(τ), and at types whose outermost symbol is ≡. For a cell p of type → it composes p with F_b : T(σ) → T(τ) and corrects the boundary face by face.

**Why not on the sheet.**
- The statement becomes longer: two cases with their own conditions in place of "C is a type of multimaps or cells".
- The correction of the boundary is then needed in the type of h_e, since this type uses ⟨h⟩ at an arbitrary cell. So the program that `morphisms-by-contraction.md` removed from the definition of a morphism would come back in another form. It follows the disk of the type and not the term u, so it is better than the old one. But the present form needs none.
- The form would no longer be that of (coh′).

**Use.** For a proof that treats all instances of (nat), two kinds of type suffice, for each covariant T.

## 4. (nat) at ≡ over one bare carrier

**The proposal** replaces a cell over σ by a point of a last structure ∀(X, r), applies the identity case to that object, and evaluates.

**Why not on the sheet.** It has the objections of §3 and one more. (nat) would depend on (prod) with no factors, on (shape) and on (lift) and (unit) for a last structure. Today the type of a morphism is defined from (nat) alone. An order that avoids a circle has to be fixed by a convention on displayed indices, as the note says. The note itself advises to stop at its §3 if the definition of a morphism should stay elementary, and I agree.

**Use.** It shows that the only essential case of (nat) at ≡ is one map f : A → X. That explains the rule better than it shortens it. Whether it saves work in a proof about all rules is for the owners of those proofs to say.

## 5. What the note confirms

All twelve headings stay, and it found no derivation of a whole heading. Its §5 agrees with the independence results in the project for (tensor), (prod), (img), (cells) and (effective). That there is no least set of instances of (tensor) fits the reason for stating it uniformly.

## 6. What to do when the two checks are in

1. *If §2 of the note holds:* change the line for lists on the sheet to the two residuals, with chapter 9 §9.3 and the entries of `rule-conditions.toml`, and let §11 derive the cones. Owner: this thread.
2. *If §1 holds:* add the normalised path to `morphisms-by-contraction.md` §9, "Strength", and tell the owner of the rows for Theorem R and canonicity, "Review the conservativity reduction proof", that the path is enough. Owner: this thread.
3. *If §§3 and 4 hold:* they are theorems about the kernel, recorded here. The owners of the proofs decide whether to use them.
