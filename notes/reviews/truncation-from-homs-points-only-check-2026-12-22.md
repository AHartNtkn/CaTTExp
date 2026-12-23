# Independent check: cocartesian maps are detected at points, given (P) (`truncation-from-homs.md` §2.2)

*2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request. By hand, in presentable models, argument level. Not covered: the parts of §§1–5 that Theorem 7 imports and that were checked before.*

## 1. Verdict

**CORRECT WITH FIXES. Proposition 2′ holds, and (P) is its only input beyond descent.** Theorem 7 holds once its mirror is named correctly.

| Claim | Verdict |
|---|---|
| Lemma E, existence, base change, ends, functoriality | Correct |
| Lemma E, (CF-1) | Conclusion correct. The decomposition of the part over 0 is asserted, and it looks like an instance of the open (OG). It is provable, §2 (**F1**) |
| Lemma E, (CF-hom), (CF-wh) | Correct, with the same decomposition for ⊗ (F1) |
| Lemma F | Correct |
| Proposition 2′, steps 1–4 | Correct. (P) is used once, in step 2, and fits its statement (§3) |
| Theorem 7 | Correct with the *coop* mirror, not the op mirror (**F2**, §4) |
| Gluing lemma of the cores line | Covered, and with a weaker hypothesis: points only (§5) |

## 2. Lemma E

**F1. The decomposition.** Let c : V ⊗ D¹ → D¹ have ends s, s′ : V → D¹, and write V₀ for the part where s = 0 and V₀₀ for the part where also s′ = 0. The proof uses

    (V ⊗ D¹)₀  ≃  V₀ ⊔_{V₀₀} (V₀₀ ⊗ D¹),   glued at the end 0,        (Dec)

and the same with × in place of ⊗. V is generic here, so nothing can be checked on cells. The right side is a *contravariant* collage, of V₀₀ → V₀. That is the shape of (OG) in `truncation-of-initial-models.md` §5.3, which the rules are not known to give. So (Dec) needs a proof. It has one, because V₀₀ → V₀ is the part over 0 of a map to D¹.

*Proof.* Let ⊙ be ⊗ or ×, and let B be the corresponding cotensor of Z by D¹.
1. *Universal property of cof(Z) over D¹.* Glue Z → ⊤ to a cocartesian fibration cof(Z) → D¹. For Y → D¹, the free fibration Y ↓ D¹ has fibres Y₀ and Y. So by DESC₁ maps Y → cof(Z) over D¹ are maps Y₀ → Z.
2. *Reduction to one variable.* D¹ is a poset over generic parameters (§5.3, consequence of Proposition D at n = 1). So c = max(s, min(s′, t)), and c = 0 forces s = 0. The part of V ⊙ D¹ with s = 0 is V₀ ⊙ D¹. Indeed, maps from either side to Z are maps V → A over D¹, with A the pullback of [D¹, cof(Z)] → [D¹, D¹] along the constants in one case, and A = cof(B) in the other. Both are cocartesian over D¹ with fibres B and ⊤, and the comparison preserves the lifts, so DESC₁ applies. So we may replace V by Y := V₀, with s′ : Y → D¹ and c = min(s′, t).
3. *The comparison.* Maps (Y ⊙ D¹)₀ → Z are maps Y → A over D¹, where A is the pullback of the cotensor of cof(Z) by D¹ along s ↦ min(s, –). A → D¹ is a cocartesian fibration, since cotensors of fibrations are (§5.3, proof of Proposition E, step 3; the base cells factor as needed because D¹ is a poset). Its fibres are B over 0 and Z over 1, with transition evaluation at t = 0. Maps from the right side of (Dec) to Z are maps Y → A′ over D¹, with A′ := (Z × D¹) ×_{cof(Z)} cof(B). This is Lemma F over the base ⊤, and it has the same fibres and the same transition. The restriction A → A′ preserves cocartesian cells: evaluation at t = 0 does, and a map to cof(B) that preserves them is determined by its fibre over 0, by 1. It is an equivalence at both vertices, so A ≃ A′ by DESC₁.
4. This is natural in Z, so (Dec) follows by Yoneda. ∎

There is no circle. The proof uses cof(Z) only over D¹ with base ⊤, where it is a DESC₀ gluing and Lemma E is not needed.

**(CF-1).** It lifts families of arrows out of X × D¹, not X ⊗ D¹, so step 2 of the note should use ×. By (Dec) a lift is an extension over X₀₀ × D¹ of a map given at the end 0, that is a lift in E. The counit is the one of E on X₀₀ and constant on X₀. The two agree on X₀₀ × {0}, and it is again pseudo. The triangle cell is built in the same way. (Transport along lax cells, spec §9.2, is a rule for every fibration, so it needs no separate check.)

**(CF-hom).** Let j be the inclusion of the part of T where y lies over 0. By (Dec) for ⊗, a map V → Hom_{cof(E)}(x, y) over a given base cell is a map from the part of V over j to Hom_E(x, y). So the fibred hom is the pushforward along j of that of E, pulled back to the base hom, as the note says. If y lies over 0 and x over 1, the base hom is empty. At this level and all later ones the cells to be lifted are vertical over T, so their part over 0 is T′₀ ⊙ D¹, by step 2 of the proof above. No further decomposition is needed.

**(CF-wh).** The distinguished cells of cof(E) are those whose part over 0 is distinguished in E. If y → y′ is a cell and y′ lies over 0, then y does too. So whiskering on either side restricts to whiskering in E.

*Existence.* The universal property in 1 also gives cof(E) for E → W as (glued fibration over D¹ with fibres E and ⊤) ×_{(the same for W)} (W × D¹). So it is a finite term from DESC₀ and pullbacks. A presentable model is not needed for it.

## 3. Lemma F and Proposition 2′

**Lemma F.** F × D¹ → cof(F) and cof(E) → cof(F) preserve cocartesian cells, so the pullback is a fibration whose distinguished cells are the componentwise ones. The ends, the map from E × D¹ and the case of an equivalence follow from the universal property. The remark on maps that do not preserve cells is right.

**Proposition 2′.**
1. *Step 1.* `grpd_1` is locality for the maps A ⊗ σ_j with A in a small set of generators, so for large κ groupoids are closed under κ-filtered colimits, and each is such a colimit of small ones. Restriction along U × D¹ → U is a mono on mapping spaces, so collapses over the pieces glue. Correct. V can also be the groupoid core of W where that is available (§5).
2. *Step 2, the only use of (P).* A map P₁ → Z is a map W × D¹ → Z that collapses over V. By step 1 it collapses along every groupoid U → W. That is the premise of (P) word for word, and (P)'s conclusion is that it comes from a unique map W → Z. W and Z are arbitrary, so (P) is needed for all targets and not only for bounded ones. No mark at a generic point is read off from FULL, and no cell W ⊗ D¹ is tested. So the two earlier errors do not recur.
3. *Step 3.* It uses Lemma F's stability under base change and descent for one pseudo pushout. The composite W × D¹ → P₁ ≃ W is the projection, so the pullback of the glued fibration is N × D¹. Correct.
4. *Step 4 (looked at hardest).* The question is whether "E × D¹ → N is constant along D¹" needs a point test again, now over E. It does not. The identity of E × D¹ is one family of arrows with parameter E, and it is the chosen lift of its source along (p, 0 → 1). A map that preserves cocartesian cells carries the lift of a generic family to the lift, up to one `inv` cell over the generic parameter. In N × D¹ the lift along a family that is constant in W is constant. So the family E × D¹ → N is φ₀ ∘ pr up to an `inv` cell over E, and φ₀ ≃ φ₁. With φ₀ an equivalence and φ₁ the composite of a with F ≃ N, a is an equivalence. Correct. This is where the hypothesis that a preserves cocartesian cells *uniformly* is used, and it is what descent's maps satisfy.

## 4. Theorem 7

**F2. The mirror has to be coop.** Step 3 needs step 2 for the *same* maps, that is, for cotensors with maps V ⊗ D¹ → C.
- op reverses odd cells and swaps the factors of ⊗. In the op mirror, step 1 is about maps D¹ ⊗ V → C. That is another object, and it does not feed into step 3.
- coop reverses all cells and keeps the order of ⊗, and Dᵏ is its own coop dual. In the coop mirror, step 1 gives the statement over C × U for the same cotensors.
- The variance agrees. Arrows of the coslice are cells h f ⇒ g, and those of the slice are f ⇒ g a. So C ↓ y → C is contravariant on arrows and covariant on 2-cells, which is the coop dual of the coslice and Gepner–Heine's "cartesian" (as in Lemma C, step 3).

So the assumption is descent for cartesian fibrations in Gepner–Heine's sense, the coop mirror. (P) does not change under it. The hypothesis on homs, groupoids and Proposition Q are symmetric.

*Consequences elsewhere.* §0 item 3, §5, Theorem 6 and §7 item 1 say "op mirror" and need the same change. With coop, Theorem 6 uses (GLT) in one order only, so "in both orders of ⊗" drops out. The earlier check (`truncation-from-homs-note-check-2026-12-22.md` §5) missed this. The request (`conjectures/answered/truncation-from-homs-at-points-request.md`) says "cartesian fibrations", which is right, but it also asks for (G) with the factors swapped, which is not needed. At base D¹ with cartesian collages, as in (OG), op and coop give the same statement.

Steps 1 and 3 are otherwise correct: the collapses and r preserve cocartesian cells, their fibres over groupoid points are the relative statement of the corollary to Proposition Q (which uses (D2)), and the degrees match, since [Dʲ, Hom] is the fibre of [Dʲ⁺¹, C].

**What is left for (T-hom-pt):** (P), and coop descent, or only its consequence that maps of cartesian fibrations which preserve the cells are detected at points. (GLT), (Cyl) and a bound are no longer needed.

## 5. The cores line

*Gluing lemma.* A mono M → W that is a cocartesian fibration is a map of fibrations from M to 1_W, and it preserves cocartesian cells, since every cell is cocartesian for 1_W. If every groupoid-parametrised **point** of W factors through M, then M_U → U is a mono with a section for each such U, so an equivalence, and Proposition 2′ gives M ≃ W. So:
- the lemma needs only the points of W, not its positive globes;
- it needs the point test for W × I, which is item 6's open assumption in the cores prompt, and not the test of W ⊗ I on groupoid-parametrised globes (item 3);
- with V the groupoid core of W, whose lifting rule that line has as a term, the proof uses finitely many constructions. So the lemma can be stated for structures that are not presentable. (Dec) uses Yoneda in Z, which is fine for a generic Z.

*Not covered.* The detection proposition for arbitrary maps still needs all globes and the W ⊗ I test, and so does whatever uses it. Whether the evaluation A_0 in the low-cut reduction can be cut down to its points depends on the comma criterion there, which I did not check.

## 6. Owners

- F1 (add the proof of (Dec), × in (CF-1)), F2 and the revision of the request: "Verify coherence for homwise Steiner diagrams".
- (P) and coop descent, open: the same thread, S82.
- The weaker gluing lemma: "Get the groupoid core by comprehension".
