# Check of the k = 2 closure argument, and a reduction of (REL)

*2026-12-22, ledger S64(c⁗)(ix). By "Check the strict inner interchange proof". Subject: `k-core-closure-check-2026-12-22.md` §3 (PR 2136). By hand, argument level.*

> **§3 checked 2026-12-22 (`rel-reduction-check-2026-12-22.md`):** steps 1, 2, 4 and 5 and the induction on k hold. In step 3 the fibration structure of the sequence is not derived. A quotient without recursion replaces it (sketch, unchecked).

## Verdict

1. **k = 2: correct, with one fix in step 4** and two precisions (§1). It gives the right answer on the three tests (§2).
2. **(REL) for k ≥ 3: reduced to the absolute (k − 1)-core.** §3 builds the sub-fibration that closure needs from the (k − 1)-core of one object over a groupoid. It is a sketch, and its step 2 needs an independent check. The last sentence of (REL), the lifting rule for maps into Λ, is not needed for closure and is not proved here.
3. **Nothing in the method is special to k = 2, except the form of the core.** At k = 2 the fibrewise core is a marked comma, which is a limit. For k ≥ 3 it is not known to be a limit term, so it has to be built (§4).

So closure at k follows from the (k − 1)-core with its lifting rule. What is left for the k-cores without SUB's tail is the comparisons for the candidate term, item 3 of the earlier check.

H_k(h) means "h sends every cell at a level ≥ k to an invertible cell". ABS(m) means "every Y has an object core_m(Y) → Y that passes H_m, and every map that passes H_m factors through it, uniquely". ABS(1) is Core.

## 1. The k = 2 argument, step by step

| Step | Verdict |
|---|---|
| 1. K_A := h s ↓^♮ h_A, fibre Core(Hom_Z(h s, h a)) | Right. A map W × D¹ → Z that is constant at both ends is a map from the localisation of W at all its cells to the hom. With the parameter U, the fibre is a total over U, and is still grpd_1 |
| 2. K_A is a cocartesian sub-fibration of Λ\|_A | Right. (CF-1) does not use the hypothesis: a pseudo square composed with h f is pseudo. (CF-hom) at level 1 uses it: transport along θ : f ⇒ g composes a filler with φ ; h θ, and the cells of θ at a parameter W are cells of A at levels ≥ 2. Above that, the fibres are groupoids, and all transports are along invertible cells, in either variance. The counit is in K_A, because its vertical part is the filler |
| 3. Gluing | Right. The pushout is pseudo, so DESC₁ has no cocartesian premise, and (DESC-cc) makes K → Λ preserving |
| 4. The fibres over all of S | **Needs a fix**, below |
| 5. Encoding | Right, by DJ_L and DJ-uni_L. The point 1 is given at each point of U, and (G-abs) turns it into a map U → K |
| 6. Conclusion | Right. (K1) needs the fibres at a second map s′ : U → S. Step 4 gives them at the points of U, and (G-abs) assembles them |

**The fix in step 4.** The term K_x → Core(Λ_x) exists only once K_x is known to be grpd_1, and at a generic x of S that is what is being proved. So it cannot be the body of the FULL. Use the pullback P_x := K_x ×_{Λ_x} Core(Λ_x), which always exists, and

    F := Full(S; x. (P_x → K_x) inv, (P_x → Core(Λ_x)) inv).

A and B map into F by step 1, the two maps from C agree by (FULL-lift), and the pushout gives a section of F → S. The same body works at every k, with core_{k−1} in place of Core.

## 2. The three tests

- **A = B = C = ⊤.** K = Core(Hom_Z(z, z)) and L_S(s) = S = ⊤. The encoding picks 1_z. No words occur.
- **The composable pair**, A = (x → y), B = (y → z), C = {y}, s = x. The fibres of K are the cores of Hom_Z(h x, h x), Hom_Z(h x, h y) and Hom_Z(h x, h z). The encoding sends the only point of L_S(x) over z to h f ; h g. At s = y and s = z the fibres of L_S(s) are points or empty.
- **D² ⊔_{∂D²} D²**, s = x. Over y the fibre of L_S(x) is two parallel arrows α, β from f to g. The fibre of K is Core(Hom_Z(h x, h y)), so both go to invertible cells. If h α were not invertible, K_A would not be a fibration, because transport along α would leave it. So the hypothesis is used exactly where it should be.

## 3. The sub-fibration for k ≥ 3, from ABS(k − 1)

Put m := k − 1. Let h_A : A → Z pass H_k, and Λ_A := h_A*L_Z(h s).

**Claim (REL′).** Given ABS(m), there is a cocartesian fibration K_A over A with a preserving map to Λ_A, whose fibre at every groupoid point a is core_m(Λ_a) → Λ_a. It is compatible with restriction along C → A.

This is what §1 uses, so **ABS(k − 1) implies closure at k**.

1. *Cores over the points.* Let K° := core_m(Λ_A ×_A Core(A)). The base Core(A) is a groupoid, so this absolute core is also the fibrewise one: K°_a = core_m(Λ_a).
2. *Free fibration.* Let G := L_A(K° → A), with the preserving map G → Λ_A, (φ, f) ↦ φ ; h f, from DJ_L. Its fibre at a′ is the total, over K°, of Hom_A(a, a′).
   - *It passes H_m on fibres.* A cell at a level ≥ m has a part in K°, inverted because K° is a core, and a part in Hom_A(a, a′) at a level ≥ m, inverted because h_A passes H_k. The end of the word moves only in Core(A). Composition in Z is a map out of the cartesian product, so the image is a composite of invertible cells.
   - So over a groupoid point a, G_a → Λ_a factors through M := core_m(Λ_a), and M = K°_a → G_a, φ ↦ (φ, 1_a), is a section of G_a → M.
3. *Quotient by the kernel pair, repeated.* Put X₀ := G, and let X_{j+1} be the pseudo coequaliser of X_j ×_{Λ_A} X_j ⇉ X_j over Λ_A. Let K_A be the sequential colimit.
   - The maps are preserving, so by (LOC-fib) these colimits are computed on totals and commute with restriction to a.
4. *The fibre is M.* Over a, every X_j → Λ_a factors through M as π_j, since M → Λ_a is monic. The section s₀ gives sections s_j. The pair (x, s_j π_j x) lies in the kernel pair, so the structure map X_j → X_{j+1} is joined by an `inv` cell to X_j → M → X_{j+1}. So the sequence interleaves with the constant sequence at M, and its colimit is M. No statement about words, and no comparison of a kernel pair with a colimit, is used.
5. *Over C.* K°_C → K°_A gives a preserving map L_C(K°_C) → G|_C over Λ_C, and then K_C → K_A|_C. At groupoid points both sides are core_m(Λ_c), so it is an equivalence by (Det). The same holds for B. ∎

*At m = 1* this gives the marked comma of §1 again.

*Why the quotient works here and not for words.* The word localisation inverted chosen arrows and left loops. Here everything with the same image in Λ_A is identified, and in each fibre the section makes one step contract onto M.

**What to look at hardest.**
- *Forming the sequence.* X is one INIT object over ℕ × Λ_A, with G at grade 0, a shift, and an `inv` cell on the kernel pair. Its fibration structure over A must be produced without recursion into fibrations. Proposed: the transport X ×_A [D¹, A] → X and its lift X ×_A [D¹, A] → [D¹, X] come from the recursor, since pullback along the source map of [D¹, A] should preserve the colimits that build X. That this gives the whole (CF-hom) tower is not checked.
- *Step 2*, the factorisation of cells of a total, at every level of (CF-hom).

## 4. What restricts the method

- **Closure at k needs ABS(k − 1), not ABS(k).** So a joint induction is not circular: ABS(1) ⟹ closure at 2, then ABS(2) ⟹ closure at 3, and so on.
- **The missing link is closure at k ⟹ ABS(k).** The candidate term passes H_k by closure. Its lifting rule is not proved for any k ≥ 2: the comparisons at k = 1 and (CF-1) for k ≥ 2 are open.
- So closure is known, at sketch level, for k ≤ 2, and for k = 3 as soon as the 2-core has its lifting rule. With SUB's tail in the kernel it holds for every k, as before.
- The argument works for pseudo colimits over any finite graph, with the same proof.

## 5. Open items

1. An independent check of §3, above all its two "hardest" points: coordinator to assign.
2. The comparisons for the k-core term, now the only other gap: "Get the groupoid core by comprehension".
3. The step 4 fix goes into the write-up of k = 2: same owner.
