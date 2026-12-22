# Second independent test of `archive/conjectures/answered/truncation-from-homs-at-points-prompt-2026-12-22.md` (as of PR 1808), and of §5.3's "Descent along the cells of the index"

*Thread "Check the DJ over L derivation", 2026-12-22, at the coordinator's request. The first test is `reviews/truncation-from-homs-prompt-test-2026-12-22.md`. At the coordinator's request I checked only the parts that will not change with Proposition E (PR 1809): the main question, the corrected rules, the groupoid argument, the collapse and cheap-answer tests, and the §5.3 paragraph. The text was then settled in PR 1819, and §4 reads that version.*

## 0. Summary

| Item | Verdict |
|---|---|
| Question 1 (main) | **Well posed, general, no cheap answer found** |
| Items 3, 4, 5, 6 after F1–F4 | **Agree with the spec.** I checked item 6 against chapter 3 (`linv_p` is read on C's own cells) and the target clause, item 4 against FULL-mark (points only), and item 3 against DESC_{k+1}'s restriction (chapter 9, §9.2) |
| The definition of n-truncated | Right. "Joined for every W", applied to W ⊗ K for spaces K, gives monos, so it is the (n, n) condition |
| Groupoid argument ("What is known") | **Not complete from 1–6.** Its last step computes a hom of a glued object, and no listed rule does that (Q2). One smaller step needs a sentence (Q1) |
| Collapse tests | Pass |
| §5.3, "Descent along the cells of the index" | Item 1 holds with one lemma added (§3). Item 2 is right |

## 1. The groupoid argument

The prompt states this case as known, so it has to follow from items 1–6 plus (D2).

**Q1 (one sentence missing).** "Every 1-cell of P is invertible, because it lies over a point of T." This needs the fibre of P over a point t of T, so it needs base change along t : ⊤ → T to preserve the pushout that defines P. Item 3 gives that only along a cocartesian fibration. That t is one follows from item 3's definition, because every cell of T is invertible:
- an invertible cell factors through the collapse, so its lifts are identities;
- the same holds on homs, at every level.

Once this is said, S_t ≃ ⊤, since S_t is subterminal with a point, and P_t ≃ ⊤. Please add it.

**Q2 (a step that 1–6 do not give).** "Hence L ≃ T × D¹ over T. Comparing the homs from the target 1-cell to the source 1-cell gives S ≃ T."
- The comparison needs Hom_L(0, 1) ≃ P over T, followed by Hom_P(1, 0) ≃ S. The first test (§2, step 5) says so.
- L = T × D² with its 2-cell inverted over S is the suspension of P relative to T. So the first equivalence is a computation of the homs of a suspension. The second is the same computation for P, one dimension down.
- None of items 1–6 computes the homs of a glued object:
  - item 3 classifies fibrations over a colimit;
  - turning that into homs needs a Yoneda clause, which is not listed. It says that the slice over a point is the free cocartesian fibration on that point, and that its fibres are the homs.
- I looked for a route that avoids homs. Maps out of L only say that a map T × D² → Y which inverts the 2-cell over S inverts it everywhere. To get S back from that, one needs a test object Y whose 2-cell is inverted exactly over S. The only candidate in sight is L itself, and that is circular.

*Fix (either one):*
- add the Yoneda clause to item 3 ("the free cocartesian fibration on a point x : W → S exists, and its fibre over y is Hom_S(x, y)"), and say that the groupoid case uses it. This is a clause of the same kind as item 3, and the spec has it in the form the note uses for Proposition D; or
- state the groupoid case as "given (D2) and the computation of the homs of a suspension".

Either way, the "What is known" bullet should name everything it uses. A researcher checking it from 1–6 will otherwise stop at this step.

**The other steps check.**
- Monos reflect invertibility (lift through the collapse and use that the map is mono). So S, and hence S × D¹, is 3-groupoidal once D¹ is, and D¹ is 3-groupoidal as a retract of D².
- T × (D¹ ⊗ D¹) receives (T × D¹) ⊗ D¹ through the collapse T ⊗ D¹ → T, so the extension to P ⊗ D¹ is well formed.
- Item 6 at (p, q) = (2, 1) applies: the 1-cells of P are invertible, and Z is 3-groupoidal.
- T × D² → L is an epi, as a pushout of the collapse, so the two maps between L and T × D¹ are inverse.
- "Families over groupoids". Every map into a groupoid is a cocartesian fibration, by the argument of Q1. So – ×_B X preserves colimits and mapping objects over B exist. The object of bi-inverse data is a mono, and base change along a point commutes with it (Frobenius for b_! ⊣ b*). This is the first test's reading, and it is right.

## 2. Collapse and cheap answers on the final text

- *Item 4.* Full(C; φ) := C is excluded by (FULL-mark). Applying item 4 to φ(x, y) := "Hom_C(x, y) is (n − 1)-truncated" over C × C gives Full = C × C, but no information over a non-point W, because the item says nothing there. So it does not answer Q1.
- *Item 5.* Sub(C; ∅, k) is k-groupoidal by the last clause, and nothing forces it to be C. No collapse.
- *Item 6.* (p, q) = (1, 1) asks Z to be 2-groupoidal, and then the claim is trivial. (2, 1) and the groupoid clause hold in 𝒞: a family of 1-cells with invertible components has an invertible mixed cell once the target is 3-groupoidal, because its naturality cells are of dimension 3. No collapse.
- *Trivial models.* 𝒦 = ⊤ satisfies everything, and Q1 holds there. That is harmless.
- *Cheap yes.* §5.3's built-parameter route gives Q1 only for W built from groupoids and globes, and P_{n+2}(C) is not built in general (§3). The first test's three attempts stand.
- *Cheap no.* The class-of-arrows and hidden-bimodule structures fail item 3 or 6, as the first test says. I tried one more: 𝒦 = presheaves on Θ with the Gray tensor transferred. It is not presentable-monoidal in a way that makes item 6's first clause hold, so it is not a model. Nothing found.

## 3. §5.3, "Descent along the cells of the index"

**Item 1 holds, with one lemma.** "A cell over a colimit is a compatible family of cells over the pieces" handles the colimit. Invertibility is a property, since a factorisation through the collapse is unique (the collapse is an epi), so it glues. But the pieces are U ⊗ Dᵏ with k ≥ 1, and the premise, through the groupoid core, speaks only about cells of 𝒦(U, C). What is needed is:

> In 𝒞, Dᵏ ⊗ Dᵐ → Dᵏ ⊗ D^{m−1} is the localisation at the globes of Dᵏ ⊗ Dᵐ of dimension ≥ m that the collapse sends to identities. Likewise Dᵏ ⊗ ∂Dᵐ → Dᵏ ⊗ Dᵐ is a relative cell complex of globe boundaries ∂Dʲ → Dʲ with j ≥ m.

Both are statements about colimits in 𝒞, so the colimit-preserving functor 𝒞 → 𝒦 of item 1 carries them to every model, and so does U ⊗ –. With them:
- an m-cell of 𝒦(U ⊗ Dᵏ, C) with m > n is invertible as soon as its j-cells over U are, for j ≥ m;
- a filler for a parallel pair of (n + 1)-cells is built one globe at a time, from fillers of parallel (j − 1)-cells over U.

Pieces of lax colimits are of the form U ⊗ Dᵏ ⊗ D¹. The same lemma covers them, since Gray products of globes are finite colimits of globes (Steiner). The paragraph should also say that it uses (D2), through the groupoid core.

**Item 2 is right.** The datum of `trunc n` is a filler over P_{n+2}(C) and a mark at a generic X, and neither object is built in general. So this route settles a C only when its objects [∂Dᵐ, C] are shown to be built.

## 4. The settled text (PR 1819)

PR 1819 replaces the "(D2) is Question 2" framing with a sketch for pasting objects of dimension 1 and 2 (Proposition E). It also moves Question 2's open case to dimension 3. I read the new bullet against items 1–6.

- **Q2 recurs three times there.** Each of these uses the free-fibration (Yoneda) clause that items 1–6 do not state:
  - "the lax slice C ↓ x_j → C is contravariant over C, with fibres F_i that are … the generating homs";
  - the existence of D_Z(X), which needs – ×_C X to preserve colimits;
  - "descent already computes Hom_C(x, y)" in Question 2.

  The spec has the clause as DJ_L (chapter 9, the comma projection a ↓ C → C is the free cocartesian fibration on a). It is derived there from the limit rules and CF-L, so adding it to item 3 is faithful to the spec and not an extra axiom. Proposed wording for item 3: "For a point a of C, the lax slice a ↓ C → C is the free cocartesian fibration on a, and C ↓ a → C the free one of the dual variance. Their fibres over y are Hom_C(a, y) and Hom_C(y, a)." With this, Q2 is also fixed, and the groupoid case's last step reads "by the free-fibration clause, Hom_L(0, 1) ≃ P and Hom_P(1, 0) ≃ S over T".
- **Q3 (wording).** "Compatible maps between the fibres of X and Y give maps D_Z(Y) → D_Z(X)" should say *compatible with the actions up to invertible cells*. Item 3 glues only those, and the first test's D-1 shows that the qualifier is needed.
- The rest of the new bullet checks at sketch level. The meet on the slice, the comparison of parallel u and v through u ∧ v, and "1-truncated over a generic x, then descent in the second variable" all hold. The dimension-3 remark (2-dimensional generating homs have no meets) is accurate. Calling it a sketch is honest, since PR 1809 is still under check.
- Question 2's new lead, "the first open case is dimension 3, for example D³", is a fallback and states the general pasting case first. That is consistent with rule 11.

## 5. Fixes, owner and verdict

- **Q1:** one sentence: points of a groupoid are cocartesian fibrations.
- **Q2:** the free-fibration clause (DJ_L) in item 3, as worded in §4. It is used by the groupoid case, by the dimension-1 and 2 sketch, and by Question 2.
- **Q3:** "compatible up to invertible cells".
- **§5.3, item 1:** the cell-structure lemma, and the dependence on (D2).

Owner: "Verify coherence for homwise Steiner diagrams".

**Verdict on the prompt as of PR 1819: NOT READY. It is one clause away.** With Q1–Q3 applied it is ready to send. The main question is well posed and general, the corrected rules agree with the spec, and I found no collapse or cheap answer.

## 6. Confirmation after PR 1830: READY TO SEND

- *Item 3, "Free fibrations".* The wording is right. The version for a map q : W → C is faithful. The spec states DJ_L for points, but its proof is Riehl–Verity's FYL argument, which is stated for a generalised element (the comma q ↓ C is the free fibration on q). It runs unchanged on the marked cotensors. D_Z(X) needs exactly this form.
- *Groupoid case.* The base-change sentence is right. In the last step, "descent over T" was the wrong name: T is not presented as a colimit. The homs come from descent along the pushouts that define L and P, with free fibrations on the pieces. I corrected those words in the prompt.
- *Dimension 1 and 2 sketch,* "compatible with the actions … up to invertible cells": right.
- *Question 2,* "with the free fibration x ↓ C": right.
- *§5.3, built parameters (PR 1824).* The right adjoint R_U : 𝒦 → Cat_ω of U ⊗ – replaces my cell-structure lemma. It is cleaner: the truncation is read off in Cat_ω, where it is true, and transferred by the adjunction. It names (D2). Right.

**The prompt is ready to send.** The README entry and S82 already say so.
