# Check: descent in C and in D (`kernel-soundness.md` §61), and the two finite descent operations

*2026-12-23, thread "Find unbiased rules for the kernel", at the coordinator's request. The author of §61 is "Review the conservativity reduction proof". Sources read for the statements used: Loubaton arXiv:2406.05425 (L), Gepner–Heine arXiv:2608.02592 (GH-Col) and arXiv:2607.18418 (GH-Fib), Ozornova–Rovelli–Walde arXiv:2603.11005 (ORW). I did not check their proofs. Level: paper argument, nothing formalised.*

## Verdict

**§61 holds, after one correction to a citation (C1) and one repaired step (C2).** The cited theorems cover the kernel's fibrations at every level and for maps between any two fibrations, if the levels are obtained as in §2. The two finite operations are sound in C and in D by the same argument (§4).

| Item | Verdict |
|---|---|
| 61.1 Fib(X) is the cited notion | right; the notion of L is reached by a second route (§1) |
| 61.2, T = ≡ | right; one citation gives objects and maps together (§2) |
| 61.2, T = → | right, **C1: the base carries the minimal marking, not the maximal one** |
| 61.2, levels k ≥ 2 | right with the vertical lax cotensor, on the correct side (§2) |
| 61.3, items 1–3 and 5 | right |
| 61.3, Q0′ | true; **C2: the step on objects had a gap**, proof in §3 |
| the two finite operations | sound in C and in D, with the parameter on the left (§4) |

## 1. The notion of fibration (61.1)

- GH's notion is characterised hom by hom: GH-Fib Prop. 3.2.12, which is GH-Col Prop. 2.3.9. L's left cartesian fibrations have the same shape: L Thm 3.2.2.24 (5) asks for unique lifts of {0} → [1]♯, a cancellation property of marked 1-cells, and right cartesian fibrations on homs. The variance alternates in both.
- I did not find a published statement that the two notions coincide, and I have not written out a comparison of the marked data. §61 does not need it. For T = ≡, GH-Col suffices (§2). For T = →, the direct computation over globes in `desc0-unmarked-check-2026-12-23.md` §3 uses GH's two papers only. L's Prop. 4.1.3.28 is then a second source.

## 2. The citations (61.2)

**C1.** §61.2 cites L Prop. 4.1.3.28 "at n = 1 with maximal marking". The base must be A♭, with only the identities marked. L states (introduction, and §3.1.2) that the object under A♭ ⊗ [1]♯ is A ⊗ [1], while the object under A♯ ⊗ [1]♯ is A × [1]. With A♯ the proposition is about A × [1], and its maps preserve transport. That would be the wrong rule. The review that §61 refers to has I = B♭, so only the wording was wrong. It is corrected in place.

**T = ≡.** GH-Col Cor. 4.7.21 says that S ↦ coCart_S preserves small limits as a presheaf of ∞-categories. Its proof treats the spaces of objects (Thm 4.3.2) and the morphism ∞-categories between *any* two cocartesian fibrations over the colimit (Lemma 4.7.9, by exponentiability). This is (DESC-po) for objects and for maps, in one statement.

**T = →, maps.** One has to cite the proposition and not only its corollary. Cor. 4.1.3.30 is about objects. Prop. 4.1.3.28 is an equivalence of (∞,1)-categories. A morphism of its right side is, by Construction 4.1.3.12, a commuting square in LCart(I) whose two vertical maps come from LCart(I♯). For I = A♭ this is (h₀, h₁, σ), with h₀ and h₁ preserving transport, the two given edges arbitrary maps over A, and σ of type ≡ between arbitrary maps over A. This is the rule's clause. It agrees with taking σ in Map_A and not in Fib (`descent-maps-finite-form-check-2026-12-23.md` §5).

**General A → B, C.** L Cor. 4.1.2.17 takes the colimit to a limit on LCartᶜ, or GH-Col Cor. 4.7.21 does.

**Levels k ≥ 2.** They must come from level 1 at a cotensor, as §61 says. They cannot be read off L Thm 4.1.4.2, whose higher cells are F × Dⁿ⁻¹ and not Gray cells. Three facts are used, and all are available:
1. *The cotensor is a fibration.* GH-Col Cor. 2.3.26, for the pullback of Fun^lax(K, E′) → Fun^lax(K, X) along X → Fun^lax(K, X). Its fibre at x is Fun^lax(K, E′ₓ), so "pointwise cotensor" in §61 means the lax one.
2. *Maps into it are the k-cells of the kernel.* GH-Col Rem. 2.3.28, Lemma 2.3.29 and Lemma 2.3.30.
3. *It commutes with base change,* since it is a pullback. The transport maps of the cotensor are postcomposition with those of E′, so tr(V_K F′) = V_K(tr F′).

*Side of ⊗.* The free fibration of GH-Col Def. 2.3.32 uses Fun^oplax(D¹, –), while the cotensor uses Fun^lax(K, –). These are the two different residuals, and they commute with each other. So the parameter K and the arrow stand on opposite sides of the total space. This confirms D1-a of `descent-maps-finite-form-check-2026-12-23.md` from the source: the parameter goes on the left. My proposal had (E, W ▸ E′), which was wrong.

## 3. Q0′: the reflection respects the Gray tensor (61.3)

The reduction is right: Q0′ follows if [⟦D¹⟧, Z] is complete whenever Z is.

**C2, the gap.** The step on objects says: "Its cell is a coinductive equivalence in a hom of Z, so it is invertible as well". An equivalence (u, v, θ) in [⟦D¹⟧, Z] comes with inverse data in [⟦D¹⟧, Z]. It does not come with inverse data for θ in the hom of Z. The inverse data for θ involve the 3-cells of the comparison 2-cells, whose own inverses involve 4-cells, and so on. This is the same gap that the sketch of Lemma Q1 had, and the same proof repairs it. As stated, the induction on homs also has no base case, because completeness is not defined by a finite recursion.

**Proof.** The facts used are from ORW. The units X → QX are ∞-surjective (Prop. 5.29). An ∞-surjective map between complete objects is an equivalence (Lemma 5.28). ∞-surjective maps are stable under base change and pass to homs. Hence (P): an ∞-surjective map with complete target is the unit.

Let X := [⟦D¹⟧, Z], and claim (n): *for every complete Z, the unit X → QX is an equivalence on spaces of n-cells.*

- *(0).* Z × Z is complete, so (ev₀, ev₁) : X → Z × Z factors through QX. Over a point (a, b) the fibre of X is Z(a, b), up to a dual, by the pushout square of L Prop. 3.1.2.10 (collapsing the two ends of K ⊗ ⟦D¹⟧ gives the suspension of K). It is complete. The fibre of QX is a pullback of complete objects, so it is complete. The map between the fibres is a base change of the unit, so it is ∞-surjective, and it is an equivalence by Lemma 5.28. So X → QX is an equivalence on spaces of objects.
- *(n) ⟹ (n + 1).* Let f : a → b and f′ : a′ → b′ be objects of X. By L Prop. 3.1.2.6, which writes [C, 1] ⊗ [1] as a colimit, the hom X(f, f′) is the pullback of X′ := [⟦D¹⟧, Z(a, b′)] along Z(a, a′) × Z(b, b′) → Z(a, b′) × Z(a, b′), (u, v) ↦ (f′u, vf), in some order. Let P be the same pullback with QX′ in place of X′. P is complete. X(f, f′) → P is a base change of a unit, so by (P) it is the unit of X(f, f′). By (n) for the complete object Z(a, b′), it is an equivalence on n-cells. The map X(f, f′) → QX(uf, uf′) is ∞-surjective with complete target, so it is this same unit. With (0) this gives an equivalence on (n + 1)-cells of X. ∎

*Read 2026-12-23 (`cells-soundness-and-q0-prime-check-2026-12-23.md` §2): holds, with two write-ins.* **B-1:** an equivalence on the spaces of n-cells for every n is an equivalence, because globes detect equivalences in C. **B-2:** make the claim for both residuals of ⟦D¹⟧ together, so that no side or dual has to be tracked.

*Consequences.*
- *The other residual.* The dual that reverses 1-cells exchanges the two sides of ⊗ (L Prop. 3.1.2.9 is the corresponding statement for his cylinder and another dual), and D is closed under duals. The side of the cylinder does not change on passing to homs, so no alternation has to be tracked.
- *Every exponent K.* Cubes are dense in C (Campion, arXiv:2311.00205). So [K, Z] is a limit of iterated [⟦D¹⟧, –], and D is closed under limits. This replaces "K over Γ".
- *The tensor.* Q(A ⊗ K) ≃ Q(QA ⊗ QK), so Q(– ⊗ –) is a biclosed monoidal structure on D, with the residuals of C.

Items 1 and 2 of 61.3 are Lemma Q1 and the completeness of Cat_D, both read before. Item 4 uses Q0′ only so that the tensor in the rule is the one of the model D. The colimit itself is handled by item 2.

## 4. The two finite operations are sound by the same argument

The operations are (DESC-po, maps) and (DESC-lax, maps), in the form with the repairs D1-a and D1-b and with P = Map_A(j*E_B, k*E′_C).

- *The object.* A W-point of Fib(F, F′) is a map W ⊗ E → E′ over X that preserves transport. By facts 1 and 2 of §2 this is a map of fibrations F → V_W(F′), naturally in W.
- *In C.* By fact 3, V_W(F′) over S restricts to V_W(F′_B) and V_W(F′_C), and its transport along the glued arrow is V_W of that of F′. So the comparison map is, on W-points, level 1 of §2 for the pair (F, V_W(F′)). Level 1 holds for any two fibrations over S and is natural in the second. So the comparison is invertible on W-points for every W, hence invertible. ✓
- *In D.* W and all fibres are complete. The fibres of V_W(F′) are [W, E′ₓ], which are complete by §3 for every W, so V_W(F′) is a fibration of D by Lemma Q1. Level 1 in D is §61.3. Fib(F, F′) is a limit, and D is closed under limits in C. ✓
- *In a context.* The rule's context is the parameter W, together with groupoid parameters, over which everything is a limit. This gives stability under substitution.
- *The families.* The k-cells with prescribed boundary are the fibre over the points at W = ∂Dᵏ, so the old infinite list is a consequence. ✓
- *The co-variants* are the images under the total dual.

So the soundness row for §7 needs no further citation when the two operations replace the families.

## 5. Applied, and what is left

Applied with this review: the marking in §61.2, a pointer at §61.3 item 4, and the statuses of §§S.2 and 61. Left: nothing on §61 itself. As §61.4 says, the gluing (T5) and the general row over a finite labelled index are separate items with their own owners.
