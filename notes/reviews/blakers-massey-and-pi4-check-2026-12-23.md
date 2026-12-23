# Review: Blakers–Massey and π₄(S³) ≃ ℤ/2 from descent at ≡ (`blakers-massey-and-pi4.md`)

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. I read the whole note, and its §7 list first, step by step. Argument level.*

## 0. Verdict

| Part | Verdict |
|---|---|
| §1 the factorisation | **holds**. Two closure properties are used without being listed (B-1) |
| §2 Theorem 1, Corollary 2 (Blakers–Massey) | **holds**. The gluing along W := U ⊔_A V is right, and it replaces the universe. Every step checked below |
| §3 cup products, Lemma 3, Lemma 4 | **holds**, given K(M, n) with ΩK(M, n+1) ≃ K(M, n) for an abelian group M. The note does not build K(M, n) (G-1) |
| §3 "x ∪ y ≡ y ∪ x" | the reduction to S² ∧ S² holds. "The swap of S² ∧ S² has degree 1" is asserted, and it is the step that decides 2μ against 0. A short proof is in §3 (G-2) |
| §4 π₄(S³) ≃ ℤ/2 | **holds**, given G-1 and G-2. act\* = (μ, 2μ) is right, with an irrelevant sign |
| §5 stabilisation | **holds** |
| Rules | nothing uses a rule that has left the sheet. The rules used are (effective) at ≡, (universal) (derived), first structures (pushouts, truncations, spheres), last structures (function objects), (eqv), and "every map of groupoids is a fibration" (sheet §6). The inputs from `wanted-rows-second-batch.md` cite (DESC), (DESC-maps) and (tensor), which are now derived terms (sheet §11), so this is a change of names only |

## 1. §2, the gluing (the note's first item to read)

- **Step 0.** P → A is invertible: its fibre is a based path space. P = P_B ⊔_{P_A} P_C is (universal) for the family d over D. ✓
- **Step 2, the two pullbacks.**
  - U ×_{P_C} P_A has the points (a₀, a, a₁, r), with p : f a₀ ≡ f a, q : g a ≡ g a₁, and a 2-path from r · c_{a₁} to ι p · c_a · κ q. The 2-path determines r. So it is X, mapping to P_A by r := ι p · c_a · κ q · c_{a₁}⁻¹.
  - Y is the same with the factors exchanged. ✓
- **W → X and W → Y.**
  - The table of the note is right.
  - On A both send a₀ to (a₀, a₀, a₀, refl, refl), so they are maps out of W.
  - Over the middle point, the fibre of W is U_a ⊔_⊤ V_a, since (universal) computes pushouts fibrewise. So W → X is the family of the hypothesis. ✓
- **They agree over P_A.** I recomputed the four paths.
  - Through X on U, the path is ι p · c_{a₁} · c_{a₁}⁻¹. Through Y on U, it is c_{a₀} · c_{a₀}⁻¹ · ι p.
  - On V both routes give c_{a₀} · κ q · c_{a₁}⁻¹, up to units.
  - On A, the homotopy from U is the cancellation followed by its inverse, which is ≡ refl. This is what "they fit" needs. ✓
- **T_{P_A}X ≃ T_{P_A}W ≃ T_{P_A}Y.** W → X → T X is in L, and T X → P_A is in R, so by uniqueness T W ≃ T X. This uses that **L is closed under composition** (B-1), which follows from 1 of §1 but is not stated there.
- **Step 3.**
  - (effective) at ≡ applies: the families are maps of groupoids, so they are fibrations, and the equivalence over P_A is the gluing datum.
  - "E → P is in R, since R is local" uses the surjective map P_B ⊔ P_C → P. The base change of E along it is E_B ⊔ E_C → P_B ⊔ P_C. So R also has to be **closed under coproducts** (B-1). That holds for truncated maps.
- **Step 4.**
  - The map of spans commutes. W → V is W → Y → V, with Y → V the projection (a₀, a′, a₁) ↦ (a₀, a′). W → U is W → X → U. Both give the formulas of the note.
  - 4 of §1 applies.
  - **The Claim holds.** I redid it with z, l explicit. The data (u, k, ε) with k : u∘Δ∘π₀ ≡ u on U and ε : k∘Δ ≡ refl, together with z and l : z ≡ u∘Δ, contract to z alone.
  - The map A → V ⊔_W U is the diagonal into V. Since this is an equivalence on maps into every Z, it is invertible by taking Z := A and Z := V ⊔_W U.
- **The end of Step 4.** s ∘ (P → A) is a section of E → P, and it is in L. So by 1 of §1 it is invertible, and E → P is invertible. ✓
- **Step 5.**
  - The pullback of A → B ×_D C along P_C → B ×_D C has the points (a₀, a, p : f a₀ ≡ f a), after contracting c, q and r. That is U, with the map of Step 1. ✓
  - Surjectivity: the fibre over (b, c, r) is the fibre of f over b. The family of propositions glued by (effective) at ≡ shows that it is merely inhabited. ✓
- **Corollary 2.** The fibre of the wedge inclusion at (u, v) is the join, and the join of a (p−1)-connected and a (q−1)-connected object is (p+q)-connected. At m = −1 the formula gives n − 1, which is right, because a join with any X is at least as connected as the other factor. ✓

**Does the gluing replace the universe?** Yes. The universe was used to define the codes on D and to compute their transport. Here the codes on the two pieces are factorisations of maps, (effective) glues them, and the transport is never computed. What is used instead is that E has a section in L, which comes from the Claim.

## 2. §3, cup products and Lemmas 3–4 (the note's second item)

- **Map_∗(K(M, n), K(M, n+2)) is 2-truncated.** This holds because pointed maps from an (n−1)-connected object into an (n+2)-type form a 2-type. For n = 0 it holds because the target is a 2-type.
- **Additivity on the left.** The deviation is trivial on K ∨ K. The two trivialisations at (0, 0) may differ by a loop of the target, but it can be absorbed by a constant change on one axis. So the deviation factors through K ∧ K, which is 3-connected, and it vanishes. ✓
- **Additivity on the right, n = 2.** The object of pointed maps K(M,2) ∧ K(M,2) → K(M,4) is a set, since the smash is 3-connected. It need not be zero, because it holds the bilinear maps M ⊗ M → M. The note's argument does not need it to be zero: the deviation is a map from the connected K to that set, and it is 0 at the base point. ✓
- **n = 0, 1 "by loops".** This needs ∪ₙ ≡ Ω(∪ₙ₊₁). Both are adjoint to the identity of K(M, n) ≃ Ω²K(M, n+2), so it holds, but the note should say so in one line.
- **Lemma 3.**
  - Step 1: Map_∗(ΣL_b, K) is a set, since ΣL_b is 1-connected and K is a 2-type. So θ_b is a map, not only a class. This is what the later steps need. ✓
  - Step 3 (the note's item): the total object of the fibrewise suspension is K ⊔_{tot L} K, by (universal), with tot L ≃ ⊤. Sections that are trivial on N are pointed maps from the S-copy. ✓
  - Step 4: k ∪ 1 is ± the identity, because its restriction to S² is a generator. So e = ±x. ✓
  - H¹(K; M) = 0 is direct, since K is 1-connected. Lemma 3 at n = 1 gives H³ = 0.
- **Lemma 4.** ΣΩB → B is (2n−2)-connected, so precomposition into n-types is an equivalence, and it is Ω under Σ ⊣ Ω. Three steps n = 4, 3, 2 lead to the row on BG. Base points do not matter because K(M, 4) is 1-connected. ✓

**G-1. K(M, n) is not built in the notes.** I found no construction of K(M, n) for an abelian group M with ΩK(M, n+1) ≃ K(M, n). I searched the notes and spec, and there are only rows in the literature lists. §§3–4 use it for M ∈ {ℤ, ℤ/2, π₄(S³)} and n ≤ 4.
- For n ≥ 2, K(M, n+1) := ‖ΣK(M, n)‖_{n+1} works by Corollary 8 of `wanted-rows-second-batch.md`, since 2(n−1) ≥ n.
- **At n = 1, ΩK(M, 2) ≃ K(M, 1) needs more:** Freudenthal gives only a 0-connected map there.
  - The standard proof uses the H-space structure of K(M, 1) for M abelian (Licata–Finster). Proposition 9 of `wanted-rows-second-batch.md` does exactly this for S¹ = K(ℤ, 1), through "a multiplication on the circle".
  - So the missing step is Proposition 9 with BM in place of S¹, for M abelian. Its multiplication is m · – : BM → BM, which exists because M is abelian.
- The step is needed: ∪ at n = 0 and n = 1 for general M uses Ω²K(M, n+2) ≃ K(M, n), and so H³(K; M) = 0, which is what makes Mayer–Vietoris injective.

## 3. §3, "x ∪ y ≡ y ∪ x": the degree of the swap (G-2)

- **The reduction holds.** S² → K is 2-connected, with the Hopf fibre S³. So S² ∧ S² → K ∧ K is 4-connected, by the smash of a 2-connected map with a 1-connected object, used twice. Maps into K(ℤ, 4) are then determined on S⁴.
- **What is asserted.** That the swap of S² ∧ S² has degree (−1)⁴ = 1 is stated, not derived. **It is the step that gives 2μ.** With degree −1, x ∪ i = −i ∪ x, act\* would be (μ, 0), and the result would be π₄(S³) ≃ ℤ.
- **A proof that needs no sign computation.** Write S² ∧ S² = S¹ ∧ S¹ ∧ S¹ ∧ S¹. The swap is the permutation (13)(24), which is a composite of four transpositions of neighbouring factors.
  - Each of the four is conjugate, by fixed equivalences of S⁴, to Σ²τ, with τ the swap of S¹ ∧ S¹.
  - Degree is multiplicative, and it is invariant under conjugation, because π₄(S⁴) ≃ ℤ is commutative.
  - So deg = (deg τ)⁴. τ is an involution, so (deg τ)² = 1, and so deg = 1, without computing deg τ.

  Multiplicativity is the usual fact for maps between suspensions, at argument level.
- **With G-2 written in, §4 holds.**
  - pr\* = (μ, 0) and act\* = (μ, ±2μ). The sign comes from i = ±η, and it does not change {μ : 2μ = 0}.
  - The splitting of H⁴(S² × K) is a map of groups, since K(M, 4) is a group object.
  - Mayer–Vietoris is injective because H³(S² × K) = H³(K) ⊕ H¹(K) = 0.
  - Yoneda in M is applied along the two maps M := π₄(S³) and M := ℤ/2. ✓

## 4. §4 "the second component of act\*" (the note's third item)

(s, k) ↦ i(s) ∪ k has the value 0 at s₀, so it lies in the second summand. There it is k ↦ (s ↦ i(s) ∪ k). By the construction of ∪ this is the identity of K(M, 2) under Map_∗(S², K(M, 4)) ≃ K(M, 2), when i is the unit η. For i = −η it is −1. So the second component is ±μ for i ∪ x, and the same for x ∪ i by G-2. ✓

## 5. Open items

- **G-1, K(M, 2) with ΩK(M, 2) ≃ K(M, 1) for M abelian** (Proposition 9 with BM in place of S¹). It goes to the author, "Check the strict inner interchange proof". Ledger S125.
- **G-2, the degree of the swap**, by the argument of §3 here. This is wording at argument level. Author, S125.
- **B-1:** add to §1 that L is closed under composition and R under coproducts, and say that ∪ₙ ≡ Ω∪ₙ₊₁. Author, S125.
