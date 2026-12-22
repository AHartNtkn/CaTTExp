# Whisker distribution in the wide surface: check of the prompt, and an argument for {A, U, D₀}

*Thread "Check the strict inner interchange proof" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbMFuk4urVUc8BpvVVM7aRoV`), 2026-12-22, ledger S65. Subject: `archive/conjectures/retired/semistrict-surface-whisker-distribution.md` (PR 1277). "AU" is the part "Wide associativity and units by separate composition cuts" of `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`. Everything in §§2–4 is a sketch on paper: the changes to AU are named and checked for consistency, not written out. Nothing is formalized or run by machine.*

## 1. Verdict

1. **The prompt should not be sent now.** Its statements are correct as far as checked, but it asks for more than the project needs, and the part the project needs has the argument below.
2. **Which sets matter.** The project's surface promise T₁ covers wide {A, U} (`two-tier-redecisions.md` §1.1). No decision uses a set with an I_j, since units already exclude every I_j. So the only relevant set is **{A, U, D₀}**. Its subsets follow, because conservativity passes to smaller sets. The prompt is narrowed to this one question.
3. **Claim (sketch).** Wide ≈_{A,U,D₀} is conservative over CaTT_G in every finite context and dimension, for the variable form. The proof is AU's with one factor changed. It needs an independent check. If the check finds a gap that is not quickly closed, the narrowed prompt is ready to go out.

The sets {A, I_j, D₀} and the triple-avoiding sets with D₀ are not settled here.

## 2. Why the known counterexamples do not apply

- The I₀ failure needs both cells of a cut-0 composite to move. In D₀ one of them is a fixed 1-cell.
- The braid needs an exchange of two cells at a positive cut. D₀ gives none: it sends f ∗₀ – through a composite and keeps the order of the factors. At f = 1ₓ it says nothing beyond U.

## 3. The changed rank operad

Notation is AU's: output rank r, d = r − 1, L the lower data, C the common units and constants 1_a. For 1 ≤ i ≤ d, O_i is the operad of lists at cut i (i = d is the temporal cut). Write P for the coproduct of these O_i over C. Write Act for the unary operations h = (f, g), acting by f ∗₀ – ∗₀ g.

**Target theory.** Add D₀ to AU's V_r, at every rank up to r and every cut k ≥ 1. Then every word equation of {A, U, D₀} holds in V_r, using identity padding and f ∗₀ 1_a = 1_{f ∗₀ a} for unequal dimensions. The identity prescription for (ii) is unchanged, because D₀ holds in 𝔉.

**AU §2 (globular arities).** The one new check is that a D₀ step lifts through a relabelling. The two sides have the same ordinary positions. On the right, f occurs in both factors, and the two lifts of f agree because the factors share a k-face with k ≥ 1, which contains f. This is where k ≥ 1 is used.

**AU §3 (the operad).** Act acts on P: h sends a list at cut i with gaps a to the list with gaps h·a, and 1_a to 1_{h·a}. This respects splicing, because D₀ holds in L at lower rank. The word part of the operad is now the semidirect product P ⋊ Act in place of the coproduct of P with O₀. The remaining heads are still added freely over C. An operation of P ⋊ Act has a unique normal form: a reduced tree of lists with one action at each leaf.

## 4. The changed resolution

> **Superseded 2026-12-22** by `../whisker-distribution-resolution.md`, after the second reading (W2–W4). The reductions and the charts h·J below are kept there. The chain resolution is not.

The problem to avoid is a composite such as (f ∗₀ x) ∗ᵢ (f′ ∗₀ y) with f ≠ f′ and f ∗₀ tᵢx = f′ ∗₀ sᵢy in L. Its generic context has a compound face, so it is not one of AU's charts. A Boardman–Vogt resolution of P ⋊ Act as one operad would need a chart for it.

**Resolution by reducible chains.** Present the word part by generators h (actions) and p (lists at a cut), with the reductions
- h h′ → (hh′);
- p ∘ p′ → the spliced list, for p, p′ at the same cut;
- h ∘ p → p ∘ (h, …, h), with gaps h·a.

They terminate. The overlaps are h h′ h″, h h′ p, h p p′ and p p′ p″, and each is confluent by associativity in L, by functoriality of the action, by compatibility with splicing and by associativity of splicing. A list directly above an action, p ∘ (h, …), is **not** reducible. So the resolution built from chains of overlapping reductions (Anick's method, for operads) has cells only for a chain of actions above a tree of lists at one cut, h₁ … h_m over p₁, …, p_n. Lists above actions occur only as free grafts, where AU's rule applies: the child's output path is fed to the parent.

**Charts.** Such a cell has the chart h·J: the arrow lists of h₁ … h_m on both sides of AU's chart J of the spliced list. This is a pasting context, hence a globular arity. Every face of the cell is a graft of cells whose charts map into h·J:
- J → h·J sends a cell z to f ∗₀ z ∗₀ g. It is a substitution of V_r, by D₀ for the readouts;
- each leaf action has the chart h·D_r → h·J, by inclusion;
- merged actions and spliced lists map as in AU §4.
So the common-chart condition of AU §5 holds, and its lifting step (extend over Δᵐ × M_J, relative to the boundary and to E_J at time one) applies cell by cell. Gap subdivisions are kept as in AU §4. A subdivision of a under h goes to the subdivision of h·a by the images, again by D₀ in L.

**The rest.** The resolution is cofibrant over C, and its map to P ⋊ Act is an equivalence by the confluence above, with AU's initial charts for the subdivisions. Adding the free heads is AU's amalgamation. AU §§6–7 use only such a resolution, the charts, and the fact that all equations stop at rank r. The return to raw terms is unchanged.

## 5. What the independent check should test

1. That the chain resolution can be combined with AU's subdivision categories K_i and with nullary lists. In particular p with a constant 1_a inserted, under an action. I checked the faces, not the full simplicial construction.
2. That the resolution is a cofibrant nonsymmetric coloured operad relative to C, as Berger–Moerdijk's comparison needs in AU §6.
3. The lifting property of AU §2 for the enlarged W, through a nested use of D₀ inside a head's type.

## 6. Checks of the prompt's text

- The laws are well typed and hold in 𝔉. The exclusion of k = 0 in D₀ is needed and is stated.
- Items 1–6 of "What is known" match the filed answers and their reviews.
- Following Anthony's rule on relevance, the exchange sets are removed from the question, together with the background that served only them.

## 7. Open items

| Item | Owner |
|---|---|
| Independent check of §§3–4 | requested from the coordinator |
| Decide between sending the narrowed prompt and retiring it, after that check | "Settle what the surface may identify" (S65), proposed |
| Carry {A, U, D₀} into T₁, once checked | same thread, proposed |
| Agda (standard 9): the reductions of §4 and their overlaps | same thread, proposed |
| D₀ with an I_j | not needed: no decision of the project uses such a set |
