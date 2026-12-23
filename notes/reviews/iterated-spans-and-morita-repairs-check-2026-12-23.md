# Check of the repairs in `iterated-spans-and-morita.md`, and of §5.2 (PR 3994)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request. This is the second reading. The first is `iterated-spans-and-morita-check-2026-12-23.md`. By hand, argument level. In order: Lemma K, Lemma P, then §5.2. Steps 1 and 4 of Proposition H₁ are left for when they are written out, as asked.*

## 0. Verdict

- **Lemma P holds** as repaired. L-1 is closed.
- **Lemma K holds when every arrow is active** (B^a = B). Its **operadic form has a gap** (K-1): steps 2 and 3 build L only over the active arrows, and step 4 uses L on inert arrows before L is defined there. One gluing lemma closes it. M-1 is therefore closed for sections, and open for algebras until K-1 is closed.
- **The application to chains of bimodules holds, given K-1.** The cofinality step and the counit step are right.
- **M-2, S-1 and S-2 are written in correctly.**
- **§5.2:**
  - The duals of objects hold.
  - Proposition H (the reduction) holds.
  - In Proposition H₁, step 2 holds given step 1. Step 3 is sketched as well, though it is not marked ◇ (H-1).
  - The top-level example holds.
  - Two citations should be checked (C-1).

## 1. Lemma K

**The case B^a = B.**
1. *Step 1* is the criterion for relative colimits in a covariant family (HTT 4.3.1.10). Hypothesis (2) is what it needs.
2. *Step 2.* For g : b → b′, M is contravariant in b: a cocone over k : b′ → p(e) gives one over g ; k, and post-composition with g maps the slice at b to the slice at b′. M is covariant in e.
   - Theorem A of `pointwise-kan-extension.md` gives L.
   - L(g) lies over g, since it comes from the universal cocone at b′ restricted along g, which lies over g. So p ∘ L ≃ 1_B as a functor, and not only on objects.
3. *Step 3* holds.
4. *Step 5.* The active slice at i a has the last object (a, 1) when i is fully faithful and identities are active. This holds.

**K-1 (gap in the operadic form).** When B^a ≠ B, post-composition with an inert arrow h : b → b′ does not map the active slice at b to the active slice at b′. So M is contravariant only along active arrows, and steps 2 and 3 give L as a section over B^a. Step 4 then says "it remains that L sends inert arrows to cocartesian ones". But L has not been defined on inert arrows, nor on composites of inert and active ones. What is needed is a gluing lemma:

> **(Glue)** Let B have a factorisation of every arrow into an inert arrow followed by an active one, unique up to a contractible choice. Let E decompose along inert arrows: the fibre at b is the product of the fibres at its pieces, and inert transports are projections. Then restriction from algebras over B to the *multiplicative* sections over B^a is an equivalence. A section over B^a is multiplicative if its value at b is the tuple of its values at the pieces, and an active arrow acts as the tuple of the active arrows between pieces.

With (Glue), Lemma K at B^a, applied to E restricted to B^a, gives L. Step 4's coordinatewise computation shows that L is multiplicative, and (Glue) makes it an algebra. The adjunction for algebras follows from the one for sections over B^a.
- *Status of (Glue).* It is the generalised-operad form of "an algebra is determined by its values at single colours". It is true for Δᵒᵖ_{/[k]}, by Haugseng 2017 and Gepner–Haugseng.
- *What it needs in the kernel.* A proof from the factorisation. The point is that an arrow of the form active then inert can be rewritten as inert then active.
- *Its use here.* This is the only use in the note. Lurie's HA 3.1.3.3, cited in step 4, avoids gluing by Kan-extending over a larger category. Either way, the step has to be written.

**The application in §4** holds, given K-1:
- The value at an interval is the colimit over the active slice, and the bar construction is cofinal in it (HA §4.4.2).
- The counit is invertible at length ≤ 1, by step 5.
- At longer intervals the counit is invertible because both sides are the same iterated relative tensor products, and the counit is the comparison map between them.

The spine inclusion is fully faithful onto its image, so step 5 applies.

## 2. Lemma P

**This holds.** Only Φ is used. It is the identity on vertices and on homs, by Theorem C, and every object is merely a vertex. The note now says that "equivalent by Theorem E" means this argument, which also covers the n = 1 remarks and the comparison with the literature.

## 3. §5.2

- **Objects** hold:
  - A^op has the first multiplication reversed.
  - The evaluation and the coevaluation are A as a module over A ⊗ A^op in the first direction, and an E_{n−1}-algebra in the others.
  - The zigzag is A ⊗_A A ≃ A.
  - An equivalence of E_{n−1}-algebras gives an invertible 1-cell of Mor_{n−1}.

  This is Gwilliam–Scheimbauer 5.1(1).
- **Proposition H** holds:
  - Adjointness is decided in the hom, and the hom equivalence of Theorem M keeps composition.
  - The induction at (n − 1, k − 1) stays in 1 ≤ k − 1 < n − 1.
  - BMod_{A,B}(S) is in 𝒜_{n−1}.
  - The hypothesis (H₁), for 2 ≤ m ≤ n, covers every use.
  - At k = 1, n ≥ 2, as (H₁) needs.
- **Proposition H₁, step 2** holds given step 1. Reversing the first direction exchanges the sides of a bimodule, and reversing the second reverses its multiplication.
- **H-1. Step 3 is also a sketch.**
  - *What is missing.* The unit is a 2-cell 1_R ⇒ A ;_S A^∨. That is, A is a bimodule in the *second* direction over R and over A ⊗_S A^∨, where the tensor is taken in the first direction. The note gives this "element-wise" (a ⊗ a′ acts by x ↦ a x a′). In the kernel, the action of a first-direction tensor by second-direction multiplication is the exchange of the two directions of A. Turning R's first-direction action on A into a second-direction one is the same exchange.
  - *How to write it.* As an algebra over Δᵒᵖ_{/[1]} × Δᵒᵖ_{/[1]} × (Δᵒᵖ)^{m−2}, a square with edges 1_R, A ;_S A^∨, R and A, obtained from A by a map of shapes that folds the square onto the first direction. That map is the rotation of step 1 again.
  - *Next step.* Mark step 3 ◇, and write it out with step 1, since both rest on the same rotation.
- **The top level** holds: an n-cell has adjoints iff it is a dualizable bimodule, and an infinite-dimensional M over a field has no dual.
- **C-1.** The citations arXiv:2603.05688 and arXiv:2607.16953, for Lurie's conjecture on (n+1)-dualizability, could not be checked from here. A search did not find them. Give authors and titles, so that a reader can find them, or drop the sentence, since it is not used.


*Addendum (later the same day).* (Glue) as stated here is false: restriction is not full (counterexample in the note, checked in `lemma-k-step-4-check-2026-12-23.md`). Step 4 now has a proof over the full slices that needs no gluing, and K-1 is closed.

## 4. Items

| Item | Owner |
|---|---|
| K-1: the gluing lemma (Glue) for the operadic form of Lemma K | "Extend classifiers and fibration colimits" (author) |
| H-1: step 3 of Proposition H₁ is a sketch too; write it with step 1 | the author |
| C-1: authors and titles of the two 2026 citations | the author |
| Steps 1 and 4 of Proposition H₁ | the author (to be read when written out) |
