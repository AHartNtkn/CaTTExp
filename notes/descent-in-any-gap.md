# Descent along a cell in any gap: soundness, derivability, uses

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. §§1–2 read once (see Open items). The question comes from `kernel-soundness.md` S.3 ("Prove the whole kernel sound", PR 3148): should (DESC) at → be stated once for a cell in any gap, that is, for gluing over L ⊗ ⟦D¹⟧ ⊗ R? Then R = ⊤ is the present rule, L = ⊤ its mirror, and the rule would be closed under all four dualities. Argument level, unchecked.*

## 0. Answer

| Question | Answer |
|---|---|
| (1) Is it sound in C for L, R both nonempty? | **Yes, as a statement about families over L ⊗ ⟦D¹⟧ ⊗ R**, by straightening over any base. **But the proposed finite datum is wrong:** a map of total spaces over L ⊗ R gives lax comparisons in *both* factors, so it presents a cell in the last gap, not the middle one. In R's factor the cell is oplax, which no map of total spaces gives. I have no finite datum for R ≠ ⊤ (§1) |
| (2) Is it derivable from the present rule? | **Yes, for every cellular R and any L**, including groupoids, disks and finite cell complexes. The construction depends on R's cells (§2). **Not for a variable R** (or a limit). The mirror, L = ⊤ with R variable, is exactly that missing case. A variable L is no obstacle |
| (3) What does it give? | Families over the Gray join A ⋆ B, and through encode–decode the homs of a join and slices over a functor. With B cellular these are already derived by (2). Only joins with a variable right factor need the new rule (§3) |
| Recommendation | Do not adopt it in this form. As a rule it lacks a finite arity, and its only new content is the variable-R case, which no wanted result needs yet. The finite-datum question is well posed and general, so it is a candidate for the outbox if a wanted result appears (§4) |

## 1. Soundness, and what a family over L ⊗ ⟦D¹⟧ ⊗ R is

*Soundness.* Straightening holds over every base of C (Loubaton arXiv:2406.05425 Thm 4.1.4.2; Gepner–Heine arXiv:2608.02592), and Fun(–, Cat_ω) sends colimits to limits. The glued base is the pushout B ⊔_{L⊗R} (L ⊗ ⟦D¹⟧ ⊗ R) ⊔_{L⊗R} C. So "a family over it is a family on B, one on C, and a family over L ⊗ ⟦D¹⟧ ⊗ R restricting to them" is sound. That much is just descent for a pushout. The point of the rule is a *finite datum* for the middle piece in terms of its two ends F₀, F₁ over L ⊗ R.

*What the middle piece is.* By straightening it is a functor L ⊗ ⟦D¹⟧ ⊗ R → Cat_ω. That is a cell in the gap between L and R from F₀ to F₁, as functors L ⊗ R → Cat_ω. Read on a square, it is:
- for an arrow f of L, the cell of L ⊗ ⟦D¹⟧ gives F₁(f) ∘ e ⇒ e ∘ F₀(f). This is the orientation of the present rule (sheet §7, "Orientation"), the lax one;
- for an arrow g of R, the cell of ⟦D¹⟧ ⊗ R has the opposite orientation, so it gives **e ∘ F₀(g) ⇒ F₁(g) ∘ e**, the oplax one.

*Why a map of total spaces is not the datum.* Let e : E₀ → E₁ be any map over L ⊗ R. At a cocartesian lift x → g_! x in E₀ over an arrow g of R, e gives an arrow e(x) → e(g_! x) over g. It factors through the cocartesian lift in E₁ as e(x) → g_! e(x) → e(g_! x). That is a cell F₁(g) ∘ e ⇒ e ∘ F₀(g), lax in R as well. So maps over L ⊗ R are the cells in the **last** gap, over (L ⊗ R) ⊗ ⟦D¹⟧: the present rule at S := L ⊗ R. The datum "a map over L ⊗ R, lax in L and oplax in R" proposed in S.3 is not a map of total spaces.

*What would be the datum.* For R = ⊤ one has instead the dual picture: oplax transformations correspond to maps of the *cartesian* unstraightenings, which live over the opposite base in R's factor. This is the expected statement, by applying op to Loubaton's theorem. I did not find it stated in Haugseng arXiv:2002.01037, which treats lax and colax transformations through Nat(X, Y) (Thm 7.3), so it is not pinned. The kernel has no partial op of an object, only the meta-level duality D. So the oplax half has no internal form as a map of total spaces. Displaying the oplax cells one arrow of R at a time would need their coherence for composites in R, which is a tower. "Two-variable" fibrations (Haugseng–Hebestreit–Linskens–Nuiten, arXiv:2011.11042, curved orthofibrations) are the nearest published notion. Whether they classify functors out of a Gray product with the shape in the middle is the precise question (§4). **So for L and R both nonempty I have no finite datum, and none is known to me.**

## 2. Derivability for cellular R

> **Proposition.** Let R be in the class 𝒞 of `gen-from-cells.md` (groupoids, closed under – ⊗ ⟦D¹⟧, pseudo pushouts and retracts). Then for every L, fibrations over L ⊗ ⟦D¹⟧ ⊗ R are glued from fibrations over objects L ⊗ Y, Y ⊗ … smaller, by the present (DESC) at → and at ≡ alone.

*Proof.*
1. L ⊗ ⟦D¹⟧ ⊗ R = L ⊗ (⟦D¹⟧ ⊗ R), and ⟦D¹⟧ ⊗ R is in 𝒞 when R is:
   - ⟦D¹⟧ ⊗ ⊤ = ⊤ ⊗ ⟦D¹⟧;
   - ⟦D¹⟧ ⊗ (Y ⊗ ⟦D¹⟧) = (⟦D¹⟧ ⊗ Y) ⊗ ⟦D¹⟧, a right cylinder;
   - ⟦D¹⟧ ⊗ – preserves pseudo pushouts, since maps out of ⟦D¹⟧ ⊗ X are maps X → ⟦D¹⟧\Z (the residual);
   - for a groupoid G, ⟦D¹⟧ ⊗ G ≃ ⟦D¹⟧ × G ≃ G ⊗ ⟦D¹⟧, by `groupoid-on-the-right.md` Theorem C with (C1′) and by the source clause for the groupoid on the left. That is a right cylinder of G;
   - retracts are kept.
2. Families over L ⊗ Y for Y ∈ 𝒞, by induction on Y:
   - L ⊗ ⊤ = L: given;
   - L ⊗ (Y ⊗ ⟦D¹⟧) = (L ⊗ Y) ⊗ ⟦D¹⟧: the present (DESC) at → with S := L ⊗ Y;
   - L ⊗ (Y₁ ⊔_{Y₀} Y₂) = (L ⊗ Y₁) ⊔_{L ⊗ Y₀} (L ⊗ Y₂), since L ⊗ – preserves pushouts: (DESC) at ≡;
   - retracts: restrict.
   
   The levels (maps and cells of families, for any two families) go through each step, as in (DESC). ∎

*Examples.* R = ⟦D¹⟧: ⟦D¹⟧ ⊗ ⟦D¹⟧ = (⊤ ⊗ ⟦D¹⟧) ⊗ ⟦D¹⟧, so a family over L ⊗ ⟦D¹⟧ ⊗ ⟦D¹⟧ is two applications of the present rule. R = ⟦Dᵏ⟧: by F6, Dᵏ = (Dᵏ⁻¹ ⊗ I) ⊔_{Dᵏ⁻¹ ⊗ ∂I} ∂I, so one cylinder and one pushout per dimension. This is the "cell by cell" route that S.3 suggested, and it works.

*What is derived, and what is not.* For each cellular R, the gap rule at R is a derived construction, and its datum is the cell-by-cell one: maps of total spaces over the pieces L ⊗ Y, each in the last gap. That datum depends on R's presentation, so it is a schema over R, as with (gen) at cellular objects. For a **variable R**, a limit or a function object, there is nothing to induct on, and no other route is known. Currying R away would need a classifier of all families over R, which is a universe (S.3's remark (3) is right). A variable L costs nothing, since L is only carried along. In particular the mirror, L = ⊤ with R variable, is exactly the case that is not derived.

## 3. What it gives

- *Families over a join.* The Gray join is A ⋆ B = A ⊔_{A⊗B} (A ⊗ ⟦D¹⟧ ⊗ B) ⊔_{A⊗B} B, with the shape in the middle (Ara–Maltsiniotis). With B = ⊤ it is the lax cone, and the present rule covers it. For A and B both nonempty, families over A ⋆ B need the gap rule. By §2 they are derived when B is cellular, which covers the joins of shapes, so the orientals (⟦D¹⟧ ⋆ ⟦D¹⟧ is the 3-simplex O³, and so on).
- *Homs of a join,* by encode–decode with those families. Expected: Hom_{A⋆B}(a, b) ≃ (a\A) ⊗ (B/b) for a in A and b in B. This checks on D¹ ⋆ D¹ = O³, where Hom(0, 3) is the square ⟦D¹⟧ ⊗ ⟦D¹⟧ with its 2-cell, but it is not computed in general.
- *Slices over a functor,* A/u for u : B → A, with maps X → A/u the maps X ⋆ B → A under B. These are defined by the join's universal property, which the kernel has for any B as a colimit. Only computing their homs or families needs descent over X ⋆ B.
- *Wanted results.* `wanted-results.md` lists the join only as an object ("Derived", line 156). I found no wanted result that uses families or homs of a join with a *variable* right factor. By standard 14 that is the case the new rule would have to earn.

## 4. Recommendation and the open question

- **Do not adopt it as stated.** For R ≠ ⊤ the arity is not a finite datum. For cellular R it is derived. Its only new content is the variable-R case, which nothing wanted uses.
- **Symmetry.** The kernel stays closed under D, as S.3 shows. The mirror remains the one asymmetry. Under this analysis it is the same as the variable-R case of the gap rule, so the two are one question, not two.
- **The open question, stated generally** (standard 11). *Is there a finite description of functors L ⊗ ⟦D¹⟧ ⊗ R → Cat_ω, for arbitrary (∞,ω)-categories L and R, in terms of the cocartesian fibrations over L ⊗ R at the two ends?* For instance, can it be given as a correspondence between total spaces, or through two-variable fibrations, as Loubaton's Theorem 4.1.4.2 does for R = ⊤? A yes would make the gap rule one finite rule closed under all four dualities. That would be a better rule in the sense of standard 14, since the present rule and its mirror are both instances. If a wanted result for variable R appears, this goes to the outbox. Until then it is recorded here.

## Open items

| Item | Owner |
|---|---|
| A second reading of §§1–2 | **done**: `reviews/descent-in-any-gap-second-reading-2026-12-23.md` (holds; R = D¹ worked out; O³ matches Hom_{Oⁿ}(0, n) ≅ D¹^{⊗(n−1)}) |
| A citation for oplax transformations as maps of cartesian unstraightenings, and whether curved orthofibrations answer §4 | this thread |
| Decide the final form of descent with this analysis | "Make the kernel uniform in CaTT style" |
