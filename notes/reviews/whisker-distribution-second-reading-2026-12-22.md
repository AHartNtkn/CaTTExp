# Whisker distribution: second reading of the check (2026-12-22)

*Thread "Review the conservativity reduction proof" (NATF), 2026-12-22, ledger S65. Subject: `archive/reviews/whisker-distribution-check-2026-12-22.md` §§3–4 ("the check"), and the construction it reviews, `reviews/whisker-distribution-wide-2026-12-22.md` ("WD"). The check was written by thread "Verify the repaired inner interchange proof". This is an independent second reading, requested because the check is the least-checked input of the weak equivalence HD → UV_∞D in the heads r6 follow-up (PR 1876 §2). Brute force: `tools/researcher-checks/whisker-distribution-second-reading-2026-12-22/`. Everything else is on paper.*

> **Repair written 2026-12-22:** `../whisker-distribution-resolution.md` (nerve of a category of trees, with a contractibility proof). It is not the polytope route of §3. It passed the recheck (`whisker-distribution-resolution-recheck-2026-12-22.md`).

## 1. Verdict

The statement checked in the check's §3 is right: the reductions R1–R6 terminate, the overlaps close, and each operation of P ⋊ Act has one normal form. I re-ran the check's own test (`whisker-distribution-2026-12-22/confluence.py`) and got its result: 6419 well-typed terms up to size 7, one normal form each, and two normal forms for h p 1_a without R6. The word-level brute force (§4 below) also finds no exchange: A, U and D₀ never permute occurrences, and the controls show that the search would see it if they did.

**The step from confluence to contractibility does not go through as written.** The check's §3 "Equivalence" paragraph has three gaps, W2–W4 below. Each one can probably be repaired, but none is repaired yet, so the weak equivalence P ⋊ Act's resolution → P ⋊ Act is still at sketch level. Finding W1 concerns the statement and is minor.

## 2. Findings

**W1 (statement: padding and R6).** WD's target theory uses "identity padding and f ∗₀ 1_a = 1_{f ∗₀ a} for unequal dimensions", and the check's R6 is h ∘ 1_a → 1_{h·a}. Neither is one of the steps A, U, D₀ as the surface states them. With padding read as an equation, R6 follows from U's 1_{a ∗ b} = 1_a ∗ 1_b, since f ∗₀ 1_a pads to 1^{n−1}_f ∗₀ 1_a. But then the padding step must be on the list, because in raw words a ∗₀ h and a ∗₀ 1_h are different words and no step of A, U, D₀ relates them. The brute force sees this: in the square context below, (a ∗₀ 1_h) ∗₁ (1_g ∗₀ b) has no step at all within size 11. **Fix:** say in the surface statement that mixed whiskering *is* padding, so the words are equal by definition, or add the padding step to the list. Either works. The check's R6 is then a consequence.

**W2 (the cubical cell model is not a model when R3 is not quadratic).** The check's §3 says that a cell is a tree t with a set S of reducible edges, of dimension |S|. It also says that the complex is acyclic "because this is the resolution by chains of a quadratic convergent presentation (Anick)". R3, h ∘ p → p ∘ (h, …, h), is not quadratic, because its right side has n + 1 generators when p has arity n. Take the overlap h h′ p with S = {(h, h′), (h′, p)}. Its two faces of reduction are:
- (hh′) ∘ p, which reduces in **one** step to p ∘ (hh′, …, hh′);
- h ∘ p ∘ (h′, …, h′), which needs one R3 step and then **n** R1 steps to reach the same normal form.

So the 2-cell indexed by (t, S) has a boundary of length 2 + n, not the boundary of a square. A cell "of dimension |S|" with faces "drop an edge of S or reduce along it" is not defined. After one reduction the remaining edge of S has become n edges. The Anick chain resolution exists for every convergent presentation, but its higher cells are the chains of overlaps of leading terms, with boundaries computed by the reduction. They are not cubes on S. The check's §4 indeed uses a different model: metric trees with level lines, whose cells are multiplihedron-like polytopes. That model is the right shape for h ∘ p (the line of h crosses every branch below it at one distance). But §3's contractibility argument is about the cubical model, and nothing connects the two.

**W3 (the Euler characteristic check is formal).** The check computes Σ_t Σ_S (−1)^{|S|} = #{trees with no reducible edge} = 1 over a fixed normal form. This sum is over every tree reducing to that normal form. Whether that set is finite is not addressed. It is infinite if a unit action (1, 1), an empty list or an operadic unit can be inserted as a separate generator. AU §3 explicitly allows unit arrows in O₀ and empty lists at every cut, and the check's §4 has the rules "if h_j becomes a unit, delete its line" and "if a list becomes a unit, delete its vertex", so units do occur as degenerate cells. The check's own `confluence.py` uses nonempty actions and nonempty lists only. So the sum is either over a finite set that needs to be described (units as degeneracies, not generators), or it is not defined. With W2 it is also a sum over cells of a complex that is not yet constructed. As evidence it adds nothing beyond "there is one normal form".

**W4 (simply connected by Squier).** "All overlaps filled and the reductions terminate" gives, by Squier's theorem, that the 2-dimensional complex of reductions and overlap fillers is simply connected over each normal form. Contractibility needs the higher overlaps filled coherently: the triple overlaps h h′ h″ p, h h′ p p′ and so on, as 3-cells whose boundary is the 2-sphere of the overlap fillers. In the operad P ⋊ Act these fillers come from L, where the equations hold strictly. So the fillers exist, but saying so is the content of the contractibility claim. The check asserts it without this step.

## 3. A possible repair

The reductions in question are the ones of a distributive law. Act acts on P through functors on the subdivision categories (the check's §3 "Subdivisions", which I find correct), so P ⋊ Act is P with Act distributed over it. Two routes avoid W2–W4.

- **Levelwise.** P ⋊ Act(n) = ∐ P(n) × Act^n over the colours, and the action is functorial in P. Resolve P by AU's Boardman–Vogt resolution W(P), which is already shown equivalent to P. Act acts on W(P) by functoriality, so W(P) ⋊ Act → P ⋊ Act is levelwise W(P)(n) × Act^n → P(n) × Act^n, a weak equivalence. No confluence argument is needed. **What this does not settle:** the chart of an operation p ∘ (h₁, …, h_n) with different leaf actions is the compound context that WD §4 wanted to avoid. So this route moves the problem to the common-chart condition of AU §5, and that is where it must be checked.
- **Polytopes.** Keep the check's §4 model, metric trees with level lines. Prove contractibility of the space over a fixed normal form directly: the length coordinates and the line positions retract to the normal form by sliding every line to the leaves (R3) and every length to zero (R2). This is a straight-line homotopy if the positions form a convex set in each cell, which they appear to do. Units then enter as faces where a length or a line disappears, which answers W3.

I recommend the second route, because it stays inside the cells that the check's §4 actually builds, and it gives the charts. It is a short argument, but it has to be written out before the weak equivalence can count as checked.

## 4. Brute force

`exchange.py` runs every A, U, D₀ step in both directions at every position, with U including 1_{a ∗ b} = 1_a ∗ 1_b, on globular CaTT words. Each atom occurrence carries a token. A word reached twice with different tokens on its top-dimensional occurrences means that some loop of steps permutes occurrences, which is what an exchange (Eckmann–Hilton) would produce.

| test | result |
|---|---|
| contexts `loop`, `scalar2`, `whisk`, `scalar3`, every word of size ≤ 5, classes to size 8 | 0 path-dependent occurrence maps |
| a ∗₀ b ~ b ∗₀ a, a ∗₁ b ~ b ∗₁ a, a ∗₀ b ~ a ∗₁ b (scalars, size 10) | all unrelated |
| control: square a : f ⇒ g, b : h ⇒ k; X = (a ∗₀ 1_h) ∗₁ (1_g ∗₀ b), Y = (1_f ∗₀ b) ∗₁ (a ∗₀ 1_k) | unrelated by A, U, D₀ (size 13: two disjoint classes of 11 words); related once interchange is added (231 words) |
| control: false swap step a ∗₁ b ↔ b ∗₁ a, on a ∗₁ a | 11 path-dependent maps found |

**Limit.** The words are typed syntactically, so 1_x ∗₀ 1_x is not the word 1_x. The scalar form of Eckmann–Hilton cannot be stated in these words at all: its unitor steps leave the typed words. That is why the interchange control uses the square context and not scalars. This is a check of A, U, D₀ on raw words, not of the operad P ⋊ Act. The operad's confluence is the check's `confluence.py`, which I re-ran (§1).

## 5. Scope

These findings concern the step from confluence to contractibility, and the statement W1. They do not touch the check's §4 on charts, on grafts needing no chart, or on Berger–Moerdijk. I read those and found nothing wrong, apart from their dependence on W2: the charts there are for the polytope model.
