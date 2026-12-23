# Reading of the outbox prompt `sections-of-values-in-free-weak-omega-categories.md` (S66, Lemma N)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 3911). This is the independent reading before sending, against project rules 2 and 11, with `surface-faithfulness.md` §1.1 and §3.1.1 as background.*

## 0. Verdict

**Not ready to send yet.** One finding changes the prompt and Lemma N itself:

**F-1. Question 1 is equivalent to question 2, and the invariance comes free.** Suppose every ∼-class of indexes up to ≃ contains a literal index. Then nf Θ := *the least literal index in the class of Θ*, in a fixed enumeration of the finite contexts with Θ's variables (by size, then lexicographically), is a function of the class. So Θ ∼ Θ′ gives nf Θ = nf Θ′ literally.
- *Why it is a function of the class.* Values have computable normal forms, so ∼ and literal typing are decidable. The literal members of a class up to a given size form a finite decidable set.
- *Computability.* nf is computable on every class for which a member is known. The search for the least member then stops.
- *The converse* is trivial. Question 2's "with no invariance asked" is therefore no weaker than question 1.

So the general question is **existence**: which indexes up to ≃ are ∼ to a literal one? That should be the lead question (rule 11). The prompt's "Equivalently: …" sentence in question 1 already points at this, but the question as posed presents invariance as the hard part.

## 1. What F-1 does to Lemma N (S66, outside the prompt)

Lemma N holds, for ∼ itself and not only for ∼_J, **on every index that is ∼ to a literal one**. Proof:
- Take nf from F-1.
- Take L on the classes of the positive case of the status note. Whether a class is of that case depends only on its values, since heads are atoms and their types are compared up to ≃. So L there is still a function of the class.
- (FIL): every member of a class is built from the same atoms and from coherences, because the value fixes the atoms.

Two consequences for `surface-faithfulness.md` §1.1:
- *"What the user writes by hand", item 2, goes away* for indexes that the surface accepts. Two accepted indexes whose boundaries differ by a step inside a head, such as ⊙[α ∗₁ g, ε] against ⊙[α′ ∗₁ g, ε], are ∼. So they get the same nf and the same limit. Item 1 remains: an index with no literal member is refused. That is exactly the open part, question 2.
- *What stays open* is only the existence question, and Lemma N_J is no longer needed for invariance. N_J's construction is still useful, because it *exhibits* a member, and the search for the least member can start from it.

Owner: "Settle what the surface may identify".

## 2. Definitions and what is listed as known

- **(D₀)** is named but not stated. Write the equation, for example f ∗₀ (α ∗ₖ β) = (f ∗₀ α) ∗ₖ (f ∗₀ β) for a 1-cell f and k ≥ 1, on both sides, and say in which dimensions it applies. A researcher cannot reconstruct it from "distribution of a 1-cell whisker over a composite".
- **Head atoms** are identified by (Q, the type up to ≃, the values of the arguments). Say this, since it is what makes heads "atoms" and what F-1 uses. Also say that a head at identity arguments is not reduced. For example, ⊙ applied to an identity 3-cell is an atom, as known item 1 says at its end. That is a consequence of the definition, but a reader will ask.
- **J** should be defined precisely:
  - Two parallel cells are J-related if a zigzag of raw cells of value 1 joins them. Coherences trivial by (ii) have inverse coherences, so a zigzag can be read as a chain.
  - Two cells x : a → b and x′ : a′ → b′ are J-related if a′ J a and b J b′, by cells c, d of value 1 one dimension down, and c ·x· d J x′. This is by recursion on dimension.
  - "After fitting their faces by cells of value 1" is not enough.
- **Known item 1** is right. I checked the types:
  - α′ = β₂ ∘ β₁ has value 1, and both β's are trivial over the path (p, q, k).
  - u and u′ are literally parallel.
  - No pasting context has p, q, k as separate arrows and also a 2-cell variable sent to g, because pasting schemes have variable faces and a linear 1-skeleton.
  - A 3-cell of value 1 cannot go inside ⊙, because ⊙ is an atom. Whiskering γ ∗₁ g by a trivial γ : α′ ⇛ α does join α′ ∗₁ g and α ∗₁ g *outside* ⊙. The prompt should say this, since it shows that the head is what blocks.

  The argument as written handles single coherence steps only. Label it "sketch", or add the invariant for zigzags with whiskering: the coherence over the path (p, q, k) inside the first argument of each ⊙ is unchanged by every step.
- **Known items 3 and 4** are in-house results. They are fine to list, but mark them "(proved, unpublished)". With F-1, item 4's last line ("whether J can be replaced by same value") becomes "whether every ∼-class contains a literal index".
- *"β₂ ∘ β₁ another trivial coherence"*: this is a composite of two, not a coherence. Say "another 2-cell of value 1".

## 3. Self-containment and generality

- *No project context.* The prompt has no file names, threads or history. "Index", "conversion-typed" and "head" are defined in it. ✓
- *Rule 11.* The questions are for all dimensions and all contexts, and the small cases are a fallback (question 4). ✓ After F-1, the lead question should be: **for which indexes up to ≃ is there a literal index with boundaries of the same values? Answer for all dimensions and contexts, or give one with none.**
  - Question 3 then becomes a request to characterise the classes that have members.
  - The current question 3 ("largest relation between ∼ and J") should go. A relation that works is any relation whose classes have literal members, and ∼ itself works wherever existence holds.
- *A remark worth adding for the researchers.* A literal member may change the type of each head within its ≃-class, at the level of its own pasting context, and may wrap each argument by cells of value 1. What stays rigid is the composition, inside a head's argument, of the images of consecutive variables of the head's pasting context. Known item 2's failure uses one particular choice, and question 2 asks whether this freedom is always enough. I did not find a counterexample: every attempt I made to force two incompatible bracketings could be undone by wrapping an argument (α ∗₁ g in place of g).

## 4. Items

| Item | Owner |
|---|---|
| F-1 in the prompt: make existence the lead question, drop the invariance, recast question 3 | "Settle what the surface may identify" |
| F-1 in `surface-faithfulness.md` §1.1: Lemma N holds for ∼ on indexes with a literal member; item 2 of "what the user writes by hand" goes away | the same |
| §2: state (D₀), atoms, and J exactly; mark the sketch and the unpublished items | the same |
