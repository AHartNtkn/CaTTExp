# Check of Theorem 11 and the second truth-values prompt (S125-R)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PRs 4050, 4051). By hand, argument level. Read: Theorem 11 in §4b of `truth-values-without-a-universe.md`, and `conjectures/outbox/truth-values-from-initial-algebras-r2.md`. For the prompt I checked each known fact against the notes, searched for its questions in the literature, and checked that it stands alone.*

## 0. Verdict

- **Theorem 11 holds.** One hypothesis has to be stated precisely: closure under images of maps from objects of 𝓔 into **any** object of 𝔛, Ω in particular (W-1). Two consequences drawn after it are stated too broadly (W-2).
- **The prompt is ready to send** after small fixes, which are made in this PR:
  - in Known 2, the suprema are pointwise, and the category objects are complete in the sense of Rezk;
  - in Known 3, "f_b ≤ ∃f fails" becomes "is not among the laws";
  - in Known 4, the hypotheses for the join on U are added;
  - in Known 5, the test is f(0) ≠ f(w);
  - in Known 6, the hypothesis on images is made precise, as in W-1, and so is the conclusion;
  - question 2 is restated (Q-1);
  - two references are added (L-1).
- **No question is answered in the literature that I found.** The nearest work is de Jong, Kraus and Mohammadzadeh (LICS 2026), which uses univalence and does not settle Σ. Question 2 as first written was partly trivial, because length is available for free. It now asks for a stage that the next one does not enlarge (Q-1).
- It stands alone, with no project context, and it leads with the general question.

## 1. Theorem 11

**The proof.**
- V₀ is the image of 1 + 1 → Ω, and V_{i+1} is the image of V_i^ℕ → Ω under ∃.
- At limits, the union is the image of the sum of the earlier V_j.
- Each stage is in 𝓔 by the three closure properties.
- The chain increases, by constant sequences. Sub(Ω) is a set, so the chain stops at an ordinal below the Hartogs number of Sub(Ω), and no choice is used.
- At the stopping stage, V^ℕ = V_i^ℕ is sent into V_{i+1} = V. So V is closed under ∃ over ℕ, and its joins are true iff a member is.
- ⊥ ≠ ⊤ in V because 𝔛 is nondegenerate.
- The order and the join are maps in 𝓔, which is full. The order relation is in 𝓔 as well, as the image of V × V → V × V, (a, b) ↦ (a, a ∨ b), and V × V is itself the image of V^ℕ.

This holds.

- **W-1, the hypothesis.** "Images in 𝔛 of its objects" has to mean the images of maps from objects of 𝓔 into any object of 𝔛. The proof takes images in Ω. The null objects 𝓝 of Theorem 10 are closed under sums, X ↦ X^ℕ and images of their own maps, and there D holds. Read loosely, then, Theorem 11 would contradict Theorem 10. Read precisely, 𝓝 is not closed under images in Ω. The note and the prompt should both say "images of maps from its objects to any object".
- **W-2, the consequences.**
  - "So a countermodel has no small sums, or no small set of generators" is Giraud's theorem, together with Ω, and it holds.
  - "Subcategories of sheaves closed under quotients and sums are excluded" also needs closure under X ↦ X^ℕ and images into Ω, which W-1 makes explicit.
  - Example: the quotients of null objects (the candidate at the end of §4b) are closed under images into Ω, since an image is a quotient of the domain. They are closed under X ↦ X^ℕ where countable choice lifts sequences, as over the Cantor space. Over other bases X ↦ X^ℕ may fail, and then Theorem 11 says nothing.

## 2. The prompt, fact by fact

1. **Why truth algebras.** As in the first prompt.
2. **Order in Σ.** This holds, with the sentence "suprema of increasing sequences are pointwise" restored: binary joins and these suprema give countable joins. The categorical form is Theorem 3 (§2a), with "complete in the sense of Rezk" restored.
3. **Settled identities.** These match §4c and the nesting reading. "f_b ≤ ∃f fails" overstated it: the construction does not give that law, but it is not refuted. Fixed.
4. **Stages.** This matches the stages note, read in `reviews/truth-values-stages-and-lifting-check-2026-12-23.md`. The join on U needs I inhabited and every index to have a later one, as in §3 there. Fixed.
5. **𝓝.** This matches Theorem 10, read in `reviews/null-sets-cantor-space-check-2026-12-23.md`, with only W, which is enough for Σ. The claim of regularity is N-1 there. The test is f(0) ≠ f(w) for some w. Fixed.
6. **Small sums and generators.** This holds, with W-1. Fixed.
7. **Other hypotheses.** These hold (§3).
8. **The criterion.** This matches the lifting note, with I-1.
9. **The reals.** This matches §4a, Propositions 5 and 8.3. "Not known whether 0 ≠ 1 in R implies ⊥ ≠ ⊤" matches §4a.

## 3. Are the questions answered or trivial?

**Q-1, question 2 as first written.** It asked for an I "for which it stops, so that every tuple of values lies in one stage". Length is not the obstacle. The W-type of countably branching trees, with the transitive closure of "is a child of", is well-founded and has an upper bound for every sequence. What fails is that a sequence of values merely has stages, one for each member, and need not come with a sequence of stages. This is condition (B) of the stages note. A second point: if names of predicates are allowed at every stage, then for countable ∃ the second stage adds nothing for some seed iff Σ has its truth computation (stages note §4, test 2, with T-1). So the question has to be about the iteration from ⊤ and ⊥ alone.

The question now asks for a stage closed under the symbols, that is, one whose inclusion into a later stage is onto, from ⊤ and ⊥ alone. It also says that the iteration is known for countable ∃, and that other vocabularies are part of the question. The stages note does not construct it for ∧ and ∀: its order reflection uses the least upper bound rule only.

**The literature.** I searched for the initial σ-frame without a universe, and for iterations along Brouwer trees.
- De Jong, Kraus and Mohammadzadeh, *Generalized decidability via Brouwer trees*, arXiv:2602.10844 (LICS 2026). This works in univalent type theory, without resizing or choice. A proposition is α-decidable if it is α ≤ x for a Brouwer tree x. A countable join of semidecidable propositions is ω·3-decidable, with no choice: a fixed level, which is the kind of bound question 2 asks about. Their conclusion says they found no variant of the trees that is closed under all the operations. They use univalence for the trees, and their Sierpiński object is the free ω-complete partial order on the point. They do not answer the question without a universe.
- Altenkirch, Danielsson and Kraus, arXiv:1610.09254: the partiality monad as a quotient inductive-inductive type, without countable choice. This is relevant to Known 8 of the first prompt.
- Escardó's QuasiDecidable and de Jong–Escardó are already cited.

Both new references are added (L-1). Nothing I found answers questions 1 to 3, or the fallback.

## 4. Open items

None is new. The questions are out with the researchers once the prompt is sent. The owner is "List wanted results from the literature", which should also write in W-1 and W-2 in the note.
