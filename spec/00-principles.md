# Chapter 0. Principles

This chapter says what the system is about and which constraints every rule satisfies. The rules themselves are on one page in [`kernel-summary.md`](kernel-summary.md), called the *sheet* below. Chapters 1 to 9 explain them: why each rule is there, how it is decided, what it means, and what follows from it.

## 0.1 What the system is about

The system is a type theory in the style of CaTT (Finster–Mimram). CaTT describes the cells of one weak ω-category. This system describes a world of ω-categories: its objects are ω-categories, the maps between them are functors, and the higher cells are lax transformations. On top of CaTT's coherence rule it has limits, free objects, function objects and families, so that ordinary mathematics can be done in it.

**The reference model.** The rules are explained by reading them in 𝒦, the ω-category of ω-categories with lax transformations.
- A term of type ⋆ is an ω-category.
- A term of type `a → b` between objects is a functor. A term between functors is a lax transformation, and so on up.
- Inside one hom 𝒦(a, b), cells compose as in an ω-category.
- Composition *across* objects, 𝒦(a, b) ⊗ 𝒦(b, c) → 𝒦(a, c), is taken over the lax Gray tensor ⊗. The naturality square of a lax transformation commutes only up to a directed cell, so two transformations that meet at an object can be composed in two ways, and there is a directed cell from one to the other.

So 𝒦 is not itself an ω-category. It is an *oriented category*, a category enriched in ω-categories for the lax Gray tensor (Gepner–Heine, arXiv 2510.10504). The coherence rule of chapter 2 has the same shape.

Models are a tool. A rule is explained by reading it in a model and checked by proving it sound there. The system has other models, and it is not built to describe a class of them. A model is never a term of the theory.

**One system.** Every development is checked by the same rules, and no switch changes them. An assumption is a variable of the context. That a cell is invertible, or that an object is a groupoid, is also assumed by variables (chapter 3, §3.2). A file is only a container: nothing that affects the meaning of a statement is attached to it.

## 0.2 No universe yet

The kernel has no universe, and there is no type of types. ⋆ is a sort: nothing has type "the collection of objects", and no term classifies objects, families or judgments.

*Why.* The right notion of a universe for this kernel is not known. It would be an object of 𝒦 whose points are small objects and whose arrows are functors, and it needs a notion of size. Finding it is a research goal (S139 in `notes/open-issues.md`). No universe rule enters the kernel until there is a definition in the style of the kernel, with proofs that it is sound and that closed terms still compute. One difficulty is already visible: a rule that gives a code for an arbitrary object variable contradicts (nat). Many constructions that universes are used for can be had without one.

**What is allowed.** A rule may bind an object variable, as in Lawvere's treatment of quantifiers, if its universal property is stated by cells. The kernel has one such rule, for the first and the last structure of a signature (chapter 9, §9.3). For a signature Δ on a variable object X, a map out of the initial model μΔ is given by a structure of Δ on the target. The rule binds X, as a context does, and forms one object.

**What the lack of one costs.** Induction, families, the Yoneda lemma and Kan extensions are obtained from initial models, limits and fibrations (chapter 9). Small collections are objects: the groupoid of finite sets is a coproduct of classifying objects BΣₙ. What is lost is the use of a large collection as an object: the category of all sets, presheaf categories P(C), the Yoneda embedding as a map C → P(C). Recursion whose steps grow without bound, such as T_{n+1} = T_n → T_n, is lost too (`notes/universe-cost.md`, `notes/full-subobjects.md` §§5, 6).

## 0.3 Universal properties are witnessed by cells

As in CaTT, two terms are equal only if they are the same expression after substitution. No former has a β or η rule, and no rule computes. A universal property is stated by cells: a structure map, a comparison cell, and data that the comparison is invertible. For example, the lift Λc into a limit satisfies π ∘ Λc ≡ c by a cell, and one proves an equation by giving a cell.

*Why.* A definitional equality between composites is a strictness assumption, and 𝒦 is not strict. A cell can be used in any weak model. Checking stays simple too, since comparing two terms is comparing two expressions.

The decision procedure of chapter 2 computes in a strict structure. That structure is only a device for a test on a pasting context, and its laws never become equalities of terms.

**The forms of the rules** are those of CaTT and its extensions:
- contexts, substitutions, and a coherence rule with a condition on its own pasting context (chapters 1 to 3);
- operation symbols, each with a context of arguments and a type (chapter 1, §1.6);
- judgments on syntax by induction, such as "Γ is a pasting context";
- one rule that binds a signature (chapter 9, §9.3);
- one judgment on terms that is not in CaTT, for maps out of a list of objects (chapter 8). It is needed because the Gray tensor is not a limit (chapter 8, §8.0).

## 0.4 The most general version first

Where a construction has a lax, a pseudo and a strict version, the kernel takes the most general one that holds in 𝒦, and the others are had by assuming invertible cells. So transformations are lax, limits are lax, and a pseudo transformation is a lax one with data that its naturality cells are invertible (chapter 3).

*Why.* A lax theorem specialises to a pseudo one by adding assumptions. The converse needs a new proof.

"More general" means that fewer cells can be derived. Let P be plain CaTT, read so that all transformations are pseudo. Every derivation of the kernel's coherence rule collapses to one of P (chapter 2, §2.6), and P is the kernel's rule with all mixed cells invertible (chapter 3, §3.5). The comparison is among theories about 𝒦: a theory with models that are not of this kind is not preferred for having them. It is also a comparison between versions of one construction, and never a reason to add a construction (§0.7).

## 0.5 The kernel and the surface

The **kernel** is the system of rules. It has no defaults, implicit arguments, notation or computation. Every boundary, bracketing and filler is written out.

The **surface** is what a person writes (chapter 10). An elaborator fills in what is left out.

**Trust.** A judgment is accepted when the kernel checker accepts its term. Everything that writes kernel terms is untrusted: the elaborator, tactics, and the generators of chapter 5. An error in one of them produces a term that is rejected, and never a false theorem. What the surface owes the user is that the statement is the one that was meant, so it shows the elaborated statement with all its hypotheses.

*Why.* The checker can stay small, and the programs that search can be changed freely (`notes/trust-policy.md`).

**Shared terms.** Written out as trees, some terms are far too large. So the checker reads a term as a table: each node is a variable, or a former applied to earlier nodes. A node stands for its tree, and it is typed once. Two terms are equal if their trees are the same expression, which is decided on the table. This adds no equality.

**Derived rules** are not implemented. Each stands for a term that a producer writes and the checker checks (sheet §11).

Which rules have an implementation is in the table of sheet §10.

## 0.6 Checking is decidable

Every judgment of the kernel is decidable. Where a property of interest is not, the kernel does not ask for it. For example, it is undecidable whether a context presents the same homotopy type weakly and strictly, so a diagram is read weakly and the question does not arise (chapter 4). Decidable does not mean fast, and speed never changes a rule.

## 0.7 When a rule belongs in the kernel

The kernel is a small set of ideas that explains everything else. It is not a place for whatever makes the next proof go through. A rule is judged by four principles.

1. **Getting stuck is not a fact about the mathematics.** When something cannot be said, suspect the definition first. "No finite list of rules can say it" is never a reason to make something primitive. If no better definition is known, the wanted result is recorded as an open question, and the kernel stays without it.
2. **The burden of proof is on the addition.** "It cannot be derived" means only that the rule is a new assumption. It has to give a result that we want, and the result is named. A model in which the rule fails says nothing in its favour.
3. **Soundness is not enough.** A pile of true special cases passes every soundness check and is still a bad design. So a review also asks whether the rule should exist, and whether it is a special case of a better one.
4. **Question the choice that made the rule necessary.** If an addition is needed because of an earlier choice, that choice is examined first.

The form that a rule should have is CaTT's: a context, a decidable condition, and a term over it, with no computation. A published rule is a source of ideas. That it is published does not justify it, and that a rule differs from the literature is no fault.

**Example.** A fibration could be made primitive, as a type of maps with lifts at every level. Then it needs rules for introducing lifts, for moving them, and for transport. Instead one asks what a fibration does: it lifts one cell, the universal one. That is a finite list of entries, so "fibration" is a definition, and transport follows from it (sheet §7). Two cases of how the kernel came to follow these principles are in `notes/kernel-design-history.md`.
