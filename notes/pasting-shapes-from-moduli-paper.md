# What the pasting chapters of arXiv:2612.47110 give our system

*2026-12-30, thread "Learn from paper's pasting shapes". Source: Bustillo Vazquez, [The Moduli of Pasting Diagrams for (∞,n)-Categories](https://arxiv.org/abs/2612.47110), introduction and chapters 3, 5, 6, 7, with parts of chapter 2, and its [repository](https://github.com/pbustillo05/molecules). Other threads read the chapters on computads, the Gray product and geometry.*

**Status of the source.** Its author says that AI wrote almost all of it and that no person checked the proofs line by line. "The paper states" below means a claim with a printed proof that we have not checked. What we use is proved in our own notes.

## Results

1. **A citation under our coherence rule was broken, and is repaired.** The repository reports false lemmas in the two papers from which we took "strict = weak on pasting shapes". I confirmed both. [`strict-equals-weak-steiner.md`](strict-equals-weak-steiner.md) proves what we need. No rule changes.
2. **The coherence rule should keep its class of shapes** (§1).
3. **No new decision procedure or normal form** (§2).

## 1. Should the coherence rule allow more shapes?

*What the paper states.* A computad whose free (∞,n)-category has discrete spaces of cells is called pasting. These are the homotopical polygraphs of our B24. They are exactly the discrete computads X such that no pasting diagram labelled in X has a non-trivial automorphism (its Theorem 6.3.5 and Corollary 6.3.8). This is the exact class of contexts in which a composite is determined by its strict value.

*It cannot be the kernel's test.* Whether a finite context is in the class is undecidable, already for positive 3-polygraphs ([answer of round 4](archive/conjectures/answered/homotopy-polygraphs-r4-2026-11-20.md)).

*A decidable part of it could be.* The largest one at hand is the finite loop-free unital Steiner complexes. By Theorem A of `strict-equals-weak-steiner.md` the rule would be sound there.

*Example.* Two lax squares side by side: f₁ : a → b and f₂ : b → c on top, g₁ : a′ → b′ and g₂ : b′ → c′ below, h₀, h₁, h₂ down, and cells α₁ : f₁;h₁ ⇒ h₀;g₁ and α₂ : f₂;h₂ ⇒ h₁;g₂. With the larger class, their pasting f₁;f₂;h₂ ⇒ h₀;g₁;g₂ is one coherence over this diagram. Today it is a composite of coherences over globular diagrams and their substitutions: whisker α₂ by f₁, reassociate, whisker α₁ by g₂, and compose.

*Judged by standard 14, it should not be added.*
- **It gives no new result.** Every cell of the strict object on such a diagram is the value of a term, and two terms with the same value are joined by a cell. This is relative coherence (`relative-coherence.md` §0), which holds on this class because strict and weak agree there. So the pasting of the two squares exists already, unique up to ≡.
- **It makes the rule larger.** In a globular diagram the type of a variable contains only variables. In the example the type of α₁ contains the composite f₁;h₁, which is itself a coherence. The test on contexts would have to compute values of terms and test a complex for loops.
- **Any decidable class is a choice** below the undecidable exact one. The globular diagrams are not such a choice: they are what composition of cells needs, and the rest follows from them. The paper's chapter 5 states the matching fact in the models, that presheaves on all its pasting shapes with the Segal condition are the same as those on Θₙ.

*What stays useful.* The elaborator may offer the one-step pasting and produce the composite. The program for it is the generator of `rc-generator.md`.

**A smaller class?** Nothing found. Its chapter 5 also says that the value on any atom is that of a globe with an identified boundary, so globes with composition already carry everything.

## 2. Normal forms and decidability

- *Cells as sets.* The paper states that in a pasting diagram the top cells have an acyclic order with a unique producer and a unique consumer for each face (its Theorem 3.4.7), and that they are determined by the full boundary (3.5.5). For our shapes this is what spec §2.2 uses already: a cell is a set of generators.
- *Step 3 of the test* (`three-simplifications.md` §1.5: more than one candidate set). The uniqueness in 3.5.5 is about one diagram. It does not exclude two diagrams with the same boundary, as with the two ways around a cube. So it does not shorten the search.
- *Orders.* The space of all ways to cut a cell into layers is contractible, by covering a convex set (`strict-equals-weak-steiner.md`, Lemma 2). It is a one-paragraph proof, in every dimension, of the fact for which `hpol-obligations.md` proves Lemma D by dismantling. The dismantling stays the better one to formalize, since it is finite. There is still no preferred order, so this gives no canonical form for composites.

## 3. Agreement with our own results

- Its criterion by automorphisms fits our counterexample, the seam rings (`homotopy-polygraphs.md`): there the space of cells is a circle.
- It states that a pasting computad has no non-identity cells between iterated identities (6.1.23). This is our Theorem N, that bubble-freeness is necessary.

## 4. The repository

It contains the LaTeX sources, a tool that draws the dependency graph of a LaTeX document, and AI-made audits of the papers that the book cites. There is no proof assistant code and no program that computes with pasting diagrams. The audits were the useful part. They cover three papers that we cite: 2311.00200, 2311.00205 and 2603.22242.

## 5. Open items

| Item | Owner |
|---|---|
| Second reading of `strict-equals-weak-steiner.md` | ledger S191 |
| Campion 2311.00205, Theorem 3.14 and Corollary 3.15, reported false as printed | thread "Learn from paper's Gray product" |
