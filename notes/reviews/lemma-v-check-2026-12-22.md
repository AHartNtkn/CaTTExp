# Independent check of Lemma V (repair of G1), `groupoid-core.md` §1.30

*Thread "Check kernel derivations and research answers", 2026-12-22. By hand, argument level. Checked against `groupoid-core.md` §1.30 (PR 2282), `truncation-of-initial-models.md` §§1–4, spec ch. 3 §3.2–3.3 and ch. 9 §9.3 ("The low-cell datum"). G1 is from `reviews/sub-narrowing-section4-check-2026-12-22.md`.*

**Verdict: CORRECT WITH PRECISIONS.** Lemma V closes G1 for every signature of `truncation-of-initial-models.md` §1 (unbased sorts), once the several-sort case is run over the dependence closure (P2). The height question asked in its "Open" line has a positive answer (P1). Three dependencies it uses are stated today through SUB or `grpd_1` and must be listed for the kernel without SUB (P3). None of them is a gap in the argument.

## 1. The height at lax d-cells (the "Open" question)

A point of L = [⟦Dᵈ⟧, X] is a d-cell of X. A cell of L is a lax cylinder. ht := h_X ∘ src, where src : L → [⟦D⁰⟧, X] ≅ X is restriction along the source point ⊤ → ⟦Dᵈ⟧.

Lemma F needs only ht ∘ a_L ≅ max_i(1 + ht(l_i)) as maps S_L(L) → ℕ (step 3 there, the split of L × ℕ along lt). This is a statement about maps, so no cell of L enters, and lax against pseudo does not matter. It follows from three facts.
1. *src is natural in the coefficient.* src_C ∘ [⟦Dᵈ⟧, f] ≅ f ∘ src_C for f : C → C′. Both sides are maps into C defined by the cotensor's universal property at the same cone, so they are joined by an invertible cell (uni at level 1).
2. *src commutes with the comparisons of step 1.* For products this holds by uniqueness of maps into a limit. For coproducts, the inverse of the splitting is the copairing of [⟦Dᵈ⟧, in_A] and [⟦Dᵈ⟧, in_B], and src commutes with each by fact 1. So src ∘ a_L ≅ a_X ∘ S(src), where the A_j-factor goes to A_j by src_{A_j} and is then discarded.
3. *h_X satisfies the height recursion on X,* by INIT.

Together, ht ∘ a_L ≅ h_X ∘ a_X ∘ S(src) ≅ max_i(1 + h_X(src l_i)). This is the same argument as §3 step 3 for P(X).

The 0-target gives the same height. Step 1's equivalence L ≃ S_L(L) puts both ends of a d-cell in one summand j, recursively, and that is the reason. Lemma V does not need this.

*Precision P1.* Write facts 1–2 into step 2. "As in §3 step 3" names the argument but not the comparison through the coproduct splitting, which is where Dᵈ connected is used a second time.

## 2. Steps 3–6

- **Step 3.** FULL-uni's premise at a generic point w of [⟦Dᵈ⟧, A_j] × V^{k_j} holds:
  - π₀ w is `inv` by the reader of A_j's V_d datum. A_j is a finite product of parameters, Q₀, F_k and ⊤ after distributing, so the reader is applied factorwise and then (LIFT-inv).
  - ι π_i w is `inv` by (FULL-mark).
  - The tuple is `inv` by (LIFT-inv), and its whisker by a_j is `inv`.
  - One identification is used tacitly: the d-cell read from a_L(w) is a_j whiskered with the tuple of d-cells, up to an invertible cell. This is naturality of the point reading λ in the coefficient together with the comparison of step 1, the same as fact 1–2 above. Then `inv` transports along that cell.
  - ε is invertible, as FULL-uni gives it. Copairing ε needs the 2-dimensional universal property of the coproduct, which (U-⊔) has.
- **Step 4.** b_⊥ needs S_L(V ⊔ ⊤) distributed into summands, which (U-⊔) and T-coprod give, as in Lemma F.
- **Step 5.** The intertwining (ι ⊔ 1) ∘ b_⊥ ≅ (a_L)_⊥ ∘ S_L(ι ⊔ 1) holds summand by summand. On all-V summands it is ε. On the others both sides are ⊥. Whiskered by S_L(f) ∘ a_L⁻¹ and transposed as in Lemma F step 1, it gives an invertible cell (ι ⊔ 1)_* ∘ Φ_V ≅ Φ_L ∘ (ι ⊔ 1)_* between maps L\Y → L\Y′. Its invertibility is what INIT-J2 needs. Correct.
- **Step 6.** Correct. The factorisation of g_⊥ through in_V is pullback-stability of the coproduct V ⊔ ⊤ along g_⊥, together with strictness of ∅ to kill the ⊤-part. (Alternatively it is DESC over ⊤ ⊔ ⊤, which the truncation note already uses.) Then in_L ∘ ι ∘ g ≅ in_L, and in_L full and mono (Prop. U) gives ι g ≅ 1 with the cell `inv`. *Precision P4:* name the rule; "disjoint and universal (T-coprod)" covers it if T-coprod's row includes strict ∅.

Lemma V does not use initiality of X against V, so the obstacle of PR 2260 (initiality gives X → V_d(X) sending points to degenerate cells) does not arise. The reduction to Lemma F's bounded recursion on L is sound.

## 3. Coverage: every signature whose free sorts carry `linv_p`

The signatures are those of `truncation-of-initial-models.md` §1. After reductions (a)–(c) every free sort is an initial algebra of a finitary polynomial whose parameter factors are parameters, Q₀, F_k and ⊤.

**P2 (several sorts): run the recursion over the dependence closure.** The single-sort text says that the parameters of the polynomial carry `linv_p`. With several sorts, the summands of a marked free sort X can contain *unmarked* free sorts. §1 does not require free sorts to carry the mark, only parameters and capped sorts. Example: Δ = (X : ⋆^{linv_2}, Z : ⋆, b : B → Z, e : Z → X), with B `linv_2`. Step 3 for X needs Z's 1-cells `inv`, which is V_1(Z)'s datum, and Z carries no mark. The fix is to take the set D of free sorts that X depends on, directly or through other sorts, X included, and run steps 1–6 jointly over ∏_{i ∈ D} L_i\Y_i. This computes V_d(X_i) for every i ∈ D, unmarked sorts included. Every parameter and capped sort that a sort of D depends on is one that X depends on, so by §1's clause "directly or through other sorts" each carries `linv_p`. Every source of a sort in D mentions only sorts in D, so the joint polynomial is closed. Sorts outside D do not enter. With this reading the lemma covers every §1 signature. "For several sorts, use ∏_i L_i\Y_i" should name D and say that the datum is produced for its unmarked sorts too.

**Covered as stated:**
- nested sources (reduction (a));
- capped sorts with free sorts in their sources (reduction (b): Q₀ is a parameter of the free part);
- `inv` operations X → X (reduction (c): F_k is a parameter);
- empty, unit, sum and product sources (distributing);
- every d with 1 ≤ d < p, one at a time.

p = ∞ is `grpd_1`, which is (O-init-g) and not Lemma V.

**Not covered, and not claimed:** sorts over a base B, which §1 excludes. Their relative low-cell datum (spec §9.3, s_d : X ×_B Sub(B; π_d) → Sub(X; π_d)) needs a V_d form for the kernel without SUB, with X ×_B V_d(B) as the source. This is outside G1. It belongs to precondition 5's ch. 9 §9.3 rewrite ("Get the groupoid core by comprehension").

## 4. Dependencies stated today through SUB or `grpd_1` (P3)

Lemma V's "Uses" line leaves out three things. Each is available in K_A, but by a route that should be written down.
1. **ℕ `grpd_1`, and §9.6's source clause** (L ⊗ ℕ ≃ L × ℕ). Lemma F step 3 uses both. In K_A `grpd_1` is the cotensor datum, and (O-init-g) at k = 1 is precondition 3 of §1.30, through Core_def's rule. So Lemma V depends on precondition 3 at k = 1, for ℕ and for F_k. F_k is `trunc 0` by §3 of the truncation note, which uses (O-init-g) too.
2. **The entailment `grpd_1 ⇒ linv_p`.** Lemma V uses it for F_k. Spec ch. 3 §3.2 states it as "SUB-uni at ι or 1_C". In K_A it is FULL-uni at 1 : [⟦Dᵈ⟧, C] → [⟦Dᵈ⟧, C], with the premise (λ ∘ w) `inv` given by (OBJ-1) from the cotensor datum. It is one line, but it is a new derivation and should replace the SUB one.
3. **Q₀'s `linv_p` datum.** Q₀ gets it by (O-init), which is spec §9.3's "generic model" datum for the low-cell entries. That datum is stated as SUB-uni at s_d := ⟨π₁⟩ over Sub(X; π_d). Over V_d the same premise, (λ ∘ u) `inv` at a generic point by (LAM-inv) and transport, feeds FULL-uni instead. This belongs to the same §9.3 rewrite.

None of these is circular with Lemma V. Items 2 and 3 are formal substitutions of FULL-uni for SUB-uni with the same premise. Item 1 is already an owned precondition.

## 5. Summary

| Item | Status |
|---|---|
| ht natural at lax d-cells | yes; only restriction along the 0-point is used (P1: write facts 1–2) |
| Steps 3–6 | correct; tacit identification in step 3 and the rule in step 6 to be named (P4) |
| Coverage | all §1 signatures, with the joint recursion over the dependence closure D (P2) |
| Based sorts | outside Lemma V; needs a V_d form of §9.3's relative datum (precondition 5) |
| Dependencies | precondition 3 at k = 1 (ℕ, F_k); `grpd_1 ⇒ linv_p` and Q₀'s datum to be restated over FULL (P3) |

So G1 is closed at argument level for the kernel without SUB, given precondition 3 at k = 1.
