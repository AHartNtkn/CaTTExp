# Contraction along a displayed set C: every order gives the same result

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. The sheet (§4, *Contraction*) says: "If C can be contracted, every order gives the same result". Rocq (PR 3520) proves this for (coh), where every cell of type ≡ is contracted, and its reviewer notes that it is open for a general C. This note proves it for any C, in a form meant to be formalised. It extends A3 of `reviews/contraction-and-descent-terms-check-2026-12-23.md`, which proved it up to renaming the survivors. Here the tie-break fixes them. Argument level.*

## 0. Result

> **Theorem.** Let C be a set of entries of type ≡ of Δ. If one order of contraction steps, with the sheet's tie-break, contracts every cell of C, then every order does, and all give the same κ and Γ₀, exactly and not only up to renaming.

No counterexample exists among the cases asked about:
- cells of C that are ends of other cells of C;
- two cells sharing an end;
- a step that makes another cell ineligible.
In each case either every order succeeds or none does (§4).

## 1. Setting and hypotheses

- **Terms.** Terms are first-order trees over variables. Substitution is the usual one.
- **(H) Terms are explicit.** If a term depends on a variable y through the type of a variable in it, then y occurs in it. This holds for CaTT's heads, since coh_{Θ,A}[σ] gives a term for every variable of Θ, endpoints included. It holds for operation symbols and [σ] for the same reason. Rocq's hypothesis `solid_terms` is of this kind. Without (H), "u does not mention y" would not exclude a cycle through types.
- **A step at c ∈ C,** at a state with current substitution κ, where c is still a variable. Let a, b be the current ends a_c[κ], b_c[κ].
  - If one of them is a variable y that does not occur in the other, u, then put y := u and c := refl_u.
  - If both are variables, the later-declared one is y, unless it is a cell of C not yet taken, in which case it is the other one.
  - Otherwise the step is stuck.
- **Equations.** E_C := {a_c = b_c, c = refl : c ∈ C}.
- **The graph G_C:**
  - a vertex for each variable that is a side of an equation of E_C;
  - a vertex for each occurrence of a side that is not a variable, each refl included;
  - an edge for each equation.
  Every c ∈ C is joined to a refl vertex. So a tree of G_C with only variable vertices contains no cell of C. It consists of variables that are ends of cells of C, and only those. Call such a tree a *variable tree*.
- **(Inv) for a state S, with remaining set C_S:**
  - (I1) G_{C_S}, with each vertex read through the current κ, is a forest;
  - (I2) each tree has at most one vertex that is not a variable;
  - (I3) E_{C_S}[κ] has a unifier.

## 2. Lemmas

- **L1 (one success gives (Inv) at the start).** Each step merges the classes of its two ends, which are the classes of two vertices.
  - It never merges a class with itself: then both ends would have the same value, and the variable y would occur in u.
  - It never merges two classes whose values are both non-variables: the step needs a variable end.
  - So a run that takes every cell of C never closes a cycle in G_C, and never joins two non-variable vertices. Its result is a unifier of E_C. So (I1)–(I3) hold for C at the start.
- **L2 ((Inv) is preserved).** A step at c removes one edge-pair of G_{C_S} and merges two trees. That is a forest again, with at most one non-variable vertex. The new system E_{C_S}[κ ; (y := u)] has the same unifiers as the old one restricted. This is the standard fact about elimination in unification (Martelli–Montanari).
- **L3 (under (Inv) every remaining c can be stepped).**
  - *c is still a variable.* c was removed earlier only as the end of a step at some d ∈ C with two variable ends. The tie-break then removes c only if the other end c′ is also an untaken cell of C. But c and c′ are each joined to a refl vertex, and d joins them, so one tree would hold two refl vertices, against (I2).
  - *The ends of c lie in two different trees,* by (I1). At most one of the two values is a non-variable, by (I2). So one end is a variable y.
  - *y does not occur in the other end u.* If it did, in a proper subterm, then E[κ] would have no unifier, against (I3). If u = y, the two ends would be in one tree.
  - *If both ends are variables,* the tie-break can choose, by the first item.
- **L4 (the final state).** When C_S is empty, κ is a most general unifier of E_C. This is L2, plus the fact that every step is a unifier step.
- **L5 (the result is exact).**
  - *A tree with one non-variable vertex t:* every variable of it is sent to t[κ], by any run.
  - *A variable tree:* the variables in it are not cells of C, by §1, so the exception in the tie-break never fires there. Each step removes the later-declared of the two current representatives. So the invariant "the representative of a class is its earliest-declared member" is kept, and the survivor of the tree is its earliest-declared variable, in every run.
  - *So κ is the same in every run.* Γ₀ is the set of variables not removed, listed as on the sheet. It is the same too.
  - *Typing.* The two ends of a step have the same current type, since a cell's ends are parallel. When the earlier variable is removed (the exception), its type mentions only variables before it. So relisting Γ₀ in dependency order has no cycle.

*Proof of the theorem.* By L1, (Inv) holds at the start. By L2 and L3, every run can take every remaining cell, in any order, until C is used up. By L4 and L5, every completed run has the same κ and Γ₀. ∎

## 3. What to formalise

| Lemma | Statement for Rocq | Depends on |
|---|---|---|
| L1 | `success_inv`: a run that takes all of C gives Inv C | step, classes |
| L2 | `step_inv`: Inv S, step c S = S′ ⟹ Inv S′ | Martelli–Montanari elimination |
| L3 | `inv_enabled`: Inv S, c ∈ C_S ⟹ step c S is defined | (I1)–(I3), (H) |
| L4 | `final_mgu` | L2 |
| L5 | `final_exact`: the representative of each variable tree is its least-declared member | the tie-break |

The termination measure is |C_S|. The theorem follows from these without a confluence (diamond) argument. A diamond argument would also need L3 in its proof: two enabled steps need not stay enabled in general (§4, case c), only under (Inv).

## 4. The cases asked about

- **(a) A cell of C that is an end of another cell of C,** for example c, c′ : a ≡ b and d : c ≡ c′, with C = {c, d}.
  - d first: its ends are c and c′. The later one, c′, is not in C, so c′ := c and d := refl. Then c gives b := a and c := refl_a.
  - c first: b := a and c := refl_a. Then d : refl_a ≡ c′ gives c′ := refl_a.
  - Both orders give c′ ↦ refl_a and b ↦ a. ✓
  - With the order of declaration exchanged, so that the later end of d is c ∈ C: the tie-break removes c′ instead, and the result is the same. ✓
- **(b) Two cells with a shared end,** c₁ : x ≡ y and c₂ : y ≡ z. In both orders the survivor is the earliest of x, y, z (L5). ✓
- **(c) A step that makes another cell ineligible,** c₁ : t ≡ y and c₂ : t′ ≡ y, with t, t′ distinct non-variables.
  - Either step makes the other one have two non-variable ends.
  - G_C has the tree {t, y, t′}, which has two non-variable vertices. So by L1 no order succeeds.
  - "If C can be contracted" fails, and the rule does not apply, whatever the order. ✓
- **(d) An occurs failure that appears only later,** c₁ : x ≡ y and c₂ : y ≡ f(x).
  - c₁ first gives y := x, and then c₂ : x ≡ f(x) is stuck.
  - c₂ first gives y := f(x), and then c₁ : x ≡ f(x) is stuck.
  - E_C has no unifier, so no order succeeds. ✓
