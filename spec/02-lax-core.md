# Chapter 2. The side condition of the coherence rule

This chapter gives the side condition SC of the coherence rule. It is the only place where the core differs from CaTT. CaTT treats interchange as an equation. Here interchange *across objects* is a directed cell. The core with this condition is called **L**, and plain CaTT is called **P**.

**The difference on one example.** Take objects x, y, z, arrows f, f′ : x → y and g, g′ : y → z, and 2-cells α : f → f′ and β : g → g′. Read in 𝒦, f and g are functors, and α and β are lax transformations. There are two composites from f ; g to f′ ; g′:
```
β first:   (f ◃ β) ; (α ▹ g′)              α first:   (α ▹ g) ; (f′ ◃ β)
```
Here f ◃ β whiskers β by f, and α ▹ g whiskers α by g.
- In P they are the same cell of the free strict ω-category, so there are coherences between them in both directions, and they are invertible.
- In L there is a coherence **β first → α first**, the *interchanger* of α and β, and none in the other direction. This chapter speaks of lax cells, those in the last gap. For oplax cells, in the first gap, the direction is the opposite one (chapter 8, §8.1).

The interchanger is the naturality cell of the lax transformation β at the arrow given by α. If it were invertible, every transformation would be pseudo.

**Why only across objects.** Two 2-cells *inside* one ω-category, that meet along an arrow of it, interchange up to an invertible cell. That is the ordinary law of ω-categories. So in 𝒦 only composition across objects has a directed interchanger, and L has the same two levels.

## 2.1 Notation

- A pasting context is a wedge of suspensions, Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, with objects a₀, …, aₙ. Θᵢ is the pasting context of the cells in the hom from aᵢ₋₁ to aᵢ. In the example, Γ = ΣD¹ ∨ ΣD¹.
- Composition is diagrammatic: f ; g is first f. Composition across objects is 𝒦(a, b) ⊗ 𝒦(b, c) → 𝒦(a, c), in the same order.
- λΘ is the directed chain complex of Θ (Steiner). Its basis elements are the cells of Θ. ν turns such a complex back into a strict ω-category.
- **𝔉(Γ)** is the free category on Γ that is enriched in strict ω-categories with the Gray tensor. Its homs are
  ```
  𝔉(Γ)(aᵢ, aⱼ)  =  ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ)
  ```
  A generator is a tuple θᵢ₊₁ ⊗ … ⊗ θⱼ with one cell from each hom. Its dimension is the sum of theirs, and its boundary is given by the Leibniz formula.
- **⟦t⟧** is the cell of 𝔉(Γ) that a term t over Γ names: a variable names its generator, and a coherence the cell that its side condition gives.
- **τ_Γ** is the total cell of 𝔉(Γ), the tensor of the total composites of the Θᵢ. In the example it is α ⊗ β, of dimension 3, from "β first" to "α first". ∂⁻τ and ∂⁺τ are its source and target.

## 2.2 The side condition

**Statement** (sheet §2). SC(Γ, t →_A u) holds iff 𝔉(Γ) has *exactly one* cell from ⟦t⟧ to ⟦u⟧. This cell is the value of the coherence. SC(Γ, t ≡_A u) holds iff ⟦t⟧ = ⟦u⟧.

This is the idea behind CaTT's rule: a type has a coherence when the space of cells of that type, in the free structure on the diagram, is contractible. The spaces of cells of 𝔉(Γ) are discrete, so contractible means exactly one.

**Two cases have names.**
- *Coherence:* ⟦t⟧ = ⟦u⟧. The one cell is an identity. Such a coherence joins two ways to write one cell.
- *Operation:* ⟦t⟧ = ∂⁻τ_Γ and ⟦u⟧ = ∂⁺τ_Γ. The one cell is τ_Γ. Such a coherence is a name for the total cell of the diagram.

There are others, whose cell is not an identity and does not use every generator. Each of them has the same type as a composite of coherences of the two named cases (`notes/three-simplifications.md`, Proposition 1). So the rule could be restricted to the two cases and would prove the same.

**Why exactly one, and not at least one.** If there are two cells, the type does not say which one is meant, and Γ and the type no longer determine the coherence. One then writes the composite that is meant (example (b)).

**With the free strict ω-category ν(λΓ) in place of 𝔉(Γ)** the two named cases are CaTT's variable check. For types whose terms use every variable, there ⟦t⟧ = ⟦u⟧ holds automatically for parallel terms that use every variable. In 𝔉(Γ) it is a real condition: "β first" and "α first" use the same variables and are different cells.

**Planar contexts.** Over a tree of maps with several inputs (chapter 8, §8.1), τ is the total cell of Θ₁ ⊗ … ⊗ Θₘ, where the Θᵢ are the shapes of the vertices in the order in which they stand in the input word. With one input this is the condition above.

**Decision.** A cell of 𝔉(Γ) is given by chains on the basis, with coefficients 0 and 1. ⟦t⟧ and ⟦u⟧ agree below their top dimension n, so a cell between them is a set w of generators of dimension n + 1 with ∂w = ⟦u⟧ₙ − ⟦t⟧ₙ.
1. If ⟦t⟧ = ⟦u⟧, the empty set is the only one.
2. If the hom has no generator of dimension n + 2, there is at most one, the solution of a linear system. The total cell is of this kind.
3. Otherwise there are finitely many sets to try. No better bound is known for this step (`notes/three-simplifications.md` §1.5). It is needed for none of the types of the two named cases.

**Why it is sound.** 𝔉(Γ) is strict, and 𝒦 is not. The test is trusted because every coherence that it accepts exists in weak models: it names a lift of one cell of 𝔉(Γ), and an invertible one if that cell is an identity. Such lifts exist in every oriented (∞,ω)-category, in particular in 𝒦 (`notes/pseudo-vs-gray.md`, Theorem 2). This works because a pasting context has no loops and no parallel generators, so the strict and the weak object on it agree. Other diagrams are not read in a strict object (chapter 4).

**It is complete on pasting contexts.** Every cell of 𝔉(Γ) between the values of two terms is the value of a term of that type (`notes/lax-sc-completeness.md`, Theorem 1). So no larger condition on pasting contexts would be sound in 𝔉.

## 2.3 Examples

**(a) The interchanger.** Over the context of the example, coh at "β first" → "α first" is accepted as an operation. The reverse type is refused, and no term has it.

**(b) No horizontal composite.** A single cell f ; g → f′ ; g′ that is a coherence over this context would be a cell of dimension 2 that uses α ⊗ β, of dimension 3. There is none. The type has two cells, the two composites, so it has no coherence. One writes one of the two.

**(c) Inside an object.** For two 2-cells a, b of an ω-category C, composable along an arrow of C, the context is Σ(ΣD¹ ∨ ΣD¹). Both composites have the same value, so the cell between them is a coherence, and it is invertible. For a, b : 1 → 1 this gives the Eckmann–Hilton cell b ∗ a ≅ a ∗ b.

**(d) Padding.** Let βα be "β first", and βα₂ the same composite with an identity inserted. They have the same value, so coherences in both directions are accepted.

**(e) The cube.** Over ΣD¹ ∨ ΣD¹ ∨ ΣD¹, the total cell is the interior of a 3-cube of 2-cells. It goes from one hexagon of whiskered interchangers to the other, and it is one operation. The reverse is refused.

## 2.4 Which coherences are invertible

| Coherence | Invertible? |
|---|---|
| coherence case | yes: the reversed type is accepted too, and so are the cells that say they are inverse |
| operation case inside one hom, such as f ; g | no, as in CaTT, unless its arguments are |
| interchanger across an object | no: no term has the reverse type |
| interchanger with an invertible argument | yes, by data (chapter 3, §3.3) |

## 2.5 Computing the condition

The support of a term, the set of generators that it uses, can have 3ⁿ elements for a term of size n. So a checker should represent supports symbolically, as unions of products of intervals. This is done and proved correct for the two named cases under a slightly stronger condition, which asks in the coherence case that both terms use every *generator* of 𝔉(Γ). That condition refuses example (d) as one coherence, but accepts composites with the same type, so it derives the same types. For the condition of §2.2 the fast form is open (`notes/spec-status.md`).

## 2.6 L and P

**Statement.** If SC(Γ, A) holds in 𝔉(Γ), then CaTT's condition holds for the image of A under the collapse 𝔉(Γ) → ν(λΓ). So every derivation of L gives one of P.

Hence L derives fewer cells than P and has more models. In the other direction, P is L with all mixed cells invertible (chapter 3, §3.5).

*A third possibility* is to make interchange directed inside objects too. Its models have objects that are not ω-categories, so it does not describe 𝒦 (`notes/archive/kernel-uniform-vs-two-tier.md`).

## 2.7 Dualities

For a set J of dimensions ≥ 1, let D_J reverse the cells whose dimension is in J. CaTT is symmetric under every D_J (Benjamin–Markakis). L is symmetric only under some, because the interchanger has a direction.

**Statement.** On homs, D_J acts by reversing the dimensions K = J − 1, and it reverses the order of the factors if 1 ∈ J. So

| J | effect on L |
|---|---|
| ∅, {2, 3, 4, …}, {1, 3, 5, …}, {1, 2, 4, 6, …} | a symmetry: lax goes to lax |
| {1}, all, {2, 4, 6, …}, {3, 5, 7, …} | lax goes to oplax |
| any other J | neither |

*Example.* The set {1, 3, 5, …} is the usual op. In dimension ≤ 3, reversing 1-cells alone exchanges lax and oplax, and reversing 1-cells and 3-cells together is a symmetry. The set {2, 3, …} keeps functors and reverses all cells above them. It is used in chapter 9 to pass between the two kinds of fibration.
