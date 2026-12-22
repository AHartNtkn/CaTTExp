# Cold read of the truncation request, fourth revision, and of §8.4

2026-12-22, thread "Check kernel derivations and research answers". By hand. The request is `conjectures/answered/truncation-from-homs-at-points-request.md` (commit cbe44771), and the note is `truncation-from-homs.md` §8.4.

## Verdict: ready to send, after the wording fixes applied in this PR

- **Self-contained.**
  - There is no project context, history or kernel vocabulary. "Formal language" appears only in "Why it matters", in neutral terms.
  - The follow-up still refers to the researchers' earlier answers ("your proof", "your lemma on total spaces"), as the earlier rounds did. I inlined the statement of the lemma (fix 3), so the reader does not need to recall it.
- **Known statements.** I re-derived each new one. All are correct.
  - *Item 4's consequence and "Objects without points".* F ⊆ ⊤ is subterminal, hence a groupoid. The mono lemma with ∅ → F gives F = ∅. If the arrow of D¹ is invertible, every object is a groupoid and the same lemma applies.
  - *The 𝒮 × 𝒮 remarks* are consistent with that.
  - *Item 8.* Both (P) and Core are sound in 𝒞.
  - *Step 2 with V = Core(W).* Correct. Fix 1 adds why the pushout is W.
  - *"Colimits".* The retraction (w, g, x) ↦ (w, g*x) is natural in j. The free fibrations have colimit S ↓ S by the left adjoint. Pullback along X preserves this one colimit by the lemma. Idempotent splitting commutes with the colimit.
  - *"Sieves".* The pointwise reason given ("an arrow s → u with u in K has s in K") does not cover a parameter W, because the fibre S ↓ u is not a groupoid. Fix 2 replaces it with the freeness of S ↓ u, which works with parameters.
  - *"Reduction to a terminal point".* Correct as stated.
  - *Background to question 2.* Unchanged from the third revision, which was read before.
- **Question 1.** It is the general question for this line (standard 11): a finite construction of the filler for every n and C, or the weakest principle. It is well posed. "Finite" is defined, and the two gaps it names are the right ones (see below). Fix 4 adds what we know about the second gap.
- **What changed.** The italic header says: item 8 is new, item 3's reading is stated, and the order of the questions is swapped. A reader of the third revision can see it.

## Are the two gaps real?

**Gap 1: mapping objects over a groupoid base. It is real at the finite level.**
- Map_G(Y, X) is Π along Y → G. Equivalently, it is exponentiation along the diagonal G → G × G followed by [Y, –].
- When G is a set, the diagonal is a mono and Π is a restriction. That is why J1 has the set case.
- For a groupoid that is not a set, the diagonal is the path fibration. Π along it exists by the adjoint functor theorem (item 3 makes it exponentiable), but no finite formula is known.
- The alternatives fail too:
  - Item 4 cannot cut out "r_g is an equivalence", because equivalence is not one of its properties.
  - The sub-object of equalising data for σ and 1 is not a mono.
  - Detection does not reduce a groupoid base any further.
- No duality helps, because every duality preserves groupoids.

**Gap 2: gluing for cartesian fibrations over the one pushout. It is real in items 1–8, but it follows from the cocartesian case through the coop involution, when there is one.**
- In 𝒞, C ↦ C^coop reverses every positive dimension and keeps the order of ⊗: (A⊗B)^op ≅ B^op⊗A^op and (A⊗B)^co ≅ B^co⊗A^co, so (A⊗B)^coop ≅ A^coop ⊗ B^coop.
- It sends cocartesian fibrations to cartesian ones in the request's convention. It fixes groupoids, invertibility, Full, Sub, item 6, item 8 and the pushout.
- So if 𝒦 has an involution extending it, items 3 and 7 hold for cartesian fibrations. Step 3 is then step 2 under the involution: M(a), the mirror of cof, and its gluing over (S × D¹) ⊔_{Core(S)×D¹} Core(S) ≃ S. That is finite.
- Items 1–8 do not assume such an involution, so the gap is real for the request as posed. Fix 4 states the conditional, so the researchers can answer with it, or say whether it is the weakest principle.
- **In the kernel this is S64(b′).** D_{2,3,…} on the kernel is exactly this involution: on homs 𝒦(W, X) it is the total dual, which is coop on the objects. Item (ii) of S64(b′), "DESC's gluing", is open (`two-tier-redecisions.md` §1.5; `universe-classifiers-higher.md` §10 uses DESC^∘-univ "derivable by duality once S64(b′) closes").
- Once DESC's dual is available, §8.4's "coop descent for the pushout" is DESC^∘ at one pushout, and step 3 of the finite derivation closes. §8.4 should say so. Its "two principles" then reduce to one new principle, mapping objects over groupoid bases, plus S64(b′)(ii).

## Fixes applied to the request

1. Step 2: added why (W × D¹) ⊔_{V×D¹} V is W. Every map from a groupoid factors through Core(W).
2. "Sieves": replaced the pointwise reason with the freeness of S ↓ u.
3. "Colimits": inlined the statement of the lemma on total spaces.
4. Added a "Duality" bullet and one sentence in question 1: the coop involution, if present, makes step 3 finite, and it does not help with step 1.

## For §8.4 (owner: "Verify coherence for homwise Steiner diagrams")

- Point to S64(b′)(ii) as the kernel form of gap 2.
- Say that gap 1 is Π along a non-mono diagonal.
