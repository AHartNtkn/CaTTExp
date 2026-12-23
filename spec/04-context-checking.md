# Chapter 4. Which contexts are checked

Two kinds of context occur in the kernel.
- The context of a **coherence** has to be a pasting context, after its invertible cells are contracted (chapter 1, §1.3; chapter 3, §3.2).
- Every other context may be any well-formed one. A context such as (x, y, f : x → y, g : x → y) is then a **base**: a shape for diagrams, limits and colimits (chapter 6).

This chapter explains why nothing more is asked of a base.

## 4.1 Coherence contexts

Only for pasting contexts do the strict and the weak free ω-category agree for a reason that can be checked, and the side condition of chapter 2 is computed in a strict one. That is why coherences are restricted to them. The pair f, g : x → y above is refused.

## 4.2 Bases are read weakly

**Statement.** A diagram of shape Γ in an ω-category is a substitution out of Γ. The kernel reads it as a functor out of **Free(Γ)**, the free *weak* ω-category on Γ. No rule asks whether Free(Γ) agrees with the free *strict* ω-category F(Γ).

*Why the question comes up.* Γ is called **homotopical** if F(Γ) ≃ Free(Γ). For such a Γ, diagrams can be presented by strict means. One could think that a limit rule needs this.

*Why it is not asked.* It is undecidable, already for contexts of dimension 3 whose cells have no identities in their boundaries. No decidable test is exact, and no list of certificates covers all cases. Any check would refuse some good bases. And nothing is lost without it: a strict diagram over a base that is not homotopical cannot be expressed in CaTT at all.

**Examples.** All of these are accepted.

| Base | Homotopical? |
|---|---|
| f, g : x → y, the shape of an equaliser | yes |
| a loop a with a cell μ : a ; a → a | yes |
| σ : 1_x → 1_x | no: in F(Γ) the powers of σ commute strictly, and in Free(Γ) they have a braiding |

## 4.3 Every base has a finite presentation

For computing with families over a base, one wants the total object of a family to have a finite presentation. This holds for every finite base.

**Proposition W.** Let Γ be a finite context of dimension n, and T a family over Free(Γ) whose values are free ω-categories of dimension ≤ m, with some cells inverted. Then the total object of T has a finite presentation of dimension ≤ n + m, with some cells inverted.

*Idea.*
1. There is a finite homotopical context Γ′ with a finite set W′ of cells such that Free(Γ) is Free(Γ′) with W′ inverted. (Γ′, W′) is called a *resolution* of Γ.
2. Over Γ′ the total object has a strict presentation of dimension ≤ n + m.
3. The total object over Γ is the one over Γ′ with the lifts of W′ inverted.

A resolution is found by a search that terminates. If Γ is homotopical, Γ itself is one.

## 4.4 A test above the kernel

A tool can use a test **Γ ⊢hpol** that recognises some homotopical contexts, and then take Γ as its own resolution. It is an inductive test, with one base rule for each known decidable class, for example:
- pasting contexts and their Gray tensors;
- graphs;
- contexts of dimension 2 in which no cell has an identity in its boundary;
- orientals of finite semisimplicial sets;

and closure under suspension and under attaching free cells. No rule of the kernel uses it, and the checker does not contain it. The full list is in `notes/spec-status.md`.

## 4.5 What limits need from a base

The limit of a diagram over Γ needs the *cone* over Γ, which is a context (chapter 5, §5.4). A cone exists over every finite context, also over σ : 1_x → 1_x. So this asks nothing of the base either.
