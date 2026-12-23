# Blakers–Massey, π₄(S³) and stabilisation, from descent at ≡

*2026-12-23, ledger S125 item H. By "Check the strict inner interchange proof", at the coordinator's request. Argument level. **Read** (`reviews/blakers-massey-and-pi4-check-2026-12-23.md`): it holds given two items, G-1 and G-2, and with the remarks B-1. They are written in: Lemma 2a, the proof that ∪ is commutative, and points 5 and 6 of §1. Lemma 2a is read, and right (`reviews/k-theory-additivity-and-repairs-check-2026-12-23.md`); the argument for G-2 is the reader's. All objects here are groupoids, and f ; g is f first. X ⊔_Z Y is the pseudo pushout. "Family over X" is a map of groupoids into X, and every such map is a fibration.*

## 0. Outcome

| Row of [`wanted-results-literature-compared.md`](wanted-results-literature-compared.md) | Answer |
|---|---|
| F8, Blakers–Massey, for any stable factorisation given over the bases in use | **derived**, §2. No universe, no family of codes defined by a map into types, no transport of codes |
| F9, π₄(S³) ≃ ℤ/2 | **derived**, §4, by the 3-connected cover of S³ and cohomology in degree 4. The James construction is not needed |
| E5, stabilisation | **derived for groupoids**, §5. For n-categories unknown |
| B26, B33, D5, D8, D34, E11, E14, E15, E22, H3 | still unknown. §6 names the missing step of each |

*Rules used in §§2 to 5:* first and last structures, (eqv), and descent at ≡: (effective), and (universal), which is derived. In addition the results of [`wanted-rows-second-batch.md`](wanted-rows-second-batch.md) §§3 to 5, and the group rows F4 and F10 of the comparison, which are sketches there.

*Why no universe is needed.* The proof in homotopy type theory defines a map from the pushout into the universe and computes how the codes are transported. Here the two families are given as objects, their agreement over the overlap comes from **one object that maps to both**, and the total of the glued family is a pushout that can be computed. That is all.

## 1. The factorisation

Let (L, R) be a factorisation of maps of groupoids, X → T_P X → P for X over P, with X → T_P X in L and T_P X → P in R. It is needed that:
1. it is unique, so a map in L and R is invertible, and a section s : P → E of a map E → P in R is invertible if it is in L;
2. T is stable under base change in P;
3. L and R are local: if a base change along a surjective map is in L (in R), the map is;
4. L is closed under pushouts of arrows: if the three components of a map of spans are in L, so is the map of pushouts;
5. L is closed under composition. This follows from 1;
6. R is closed under coproducts. With 3, a map into P is in R if its base changes along the two parts of a pushout P are.

For k-connected and k-truncated maps, k ≥ −2, 6 is clear, and 1 and 2 are §3 of `wanted-rows-second-batch.md`. For 3, being an equivalence is a proposition, so T_P X → P may be tested after a surjective base change; for truncated maps see also [`truncated-families-glue.md`](truncated-families-glue.md). For 4, let Z → X ⊔_W Y be in R. By (universal) its sections are pairs of sections over X and Y with a path over W, and each of the three is unchanged along a map in L.

## 2. The theorem

Let f : A → B and g : A → C, and D := B ⊔_A C, with the cell c_a : ι f a ≡ κ g a. Put
```
U := A ×_B A = {(a, a′) : f a ≡ f a′},        V := A ×_C A = {(a, a′) : g a ≡ g a′},        Δ : A → U,  Δ : A → V
```
Over a in A let U_a be the fibre of f through a and V_a that of g, both pointed by a.

> **Theorem 1.** Suppose that the family over A of the maps U_a ⊔_⊤ V_a → U_a × V_a is in L. Then the map A → B ×_D C is in L.

> **Corollary 2 (Blakers–Massey).** If f is m-connected and g is n-connected, m, n ≥ −1, then A → B ×_D C is (m + n)-connected.

*Proof of the Corollary.* The fibre of U_a ⊔_⊤ V_a → U_a × V_a at (u, v) is the join (a ≡ u) ∗ (a ≡ v), by (universal). The two are (m−1)- and (n−1)-connected, so the join is (m+n)-connected. For m, n ≥ 0 this is the wedge lemma, Lemma 6 of `wanted-rows-second-batch.md`. ∎

*Proof of the Theorem.*

**Step 0. The path object.** Over A, with variable a₀, put P := {(a₀, d) with a path ι f a₀ ≡ d}. The projection P → A is invertible. By (universal), P = P_B ⊔_{P_A} P_C, where
```
P_B = {(a₀, b, r : ι f a₀ ≡ ι b)},     P_C = {(a₀, c, r : ι f a₀ ≡ κ c)},     P_A = {(a₀, a₁, r : ι f a₀ ≡ ι f a₁)}
```
and P_A → P_C composes r with c_{a₁}.

**Step 1. Two families.**
```
U → P_C,   (a₀, a)  ↦ (a₀, g a,  ι f a₀ ≡ ι f a ≡ κ g a)                        E_C := T_{P_C} U
V → P_B,   (a₀, a′) ↦ (a₀, f a′, ι f a₀ ≡ κ g a₀ ≡ κ g a′ ≡ ι f a′)             E_B := T_{P_B} V
```

**Step 2. They agree over P_A.** By base change, the pullbacks of E_C and E_B to P_A are T_{P_A} X and T_{P_A} Y with
```
X := {(a₀, a, a₁) :  f a₀ ≡ f a,   g a ≡ g a₁ },          Y := {(a₀, a′, a₁) :  g a₀ ≡ g a′,   f a′ ≡ f a₁ }.
```
Let **W := U ⊔_A V.** It maps to both, over (a₀, a₁):

| | on U, f a₀ ≡ f a₁ | on V, g a₀ ≡ g a₁ |
|---|---|---|
| W → X | a := a₁ | a := a₀ |
| W → Y | a′ := a₀ | a′ := a₁ |

- *Both are in L.* X is the family U_a × V_a over the middle a, and W → X is U_a ⊔_⊤ V_a → U_a × V_a. The same holds for Y over the middle a′, with the factors exchanged.
- *They agree over P_A.* On U the paths from ι f a₀ to ι f a₁ are p · c · c⁻¹ and c · c⁻¹ · p, where p comes from f a₀ ≡ f a₁. On V both are c · q · c⁻¹. So there is a homotopy on U, by cancelling, and the identity on V. On A both are the cancellation of c · c⁻¹, so they fit.

So T_{P_A} X ≃ T_{P_A} W ≃ T_{P_A} Y over P_A.

**Step 3. Glue.** By (effective) at ≡ there is a family E → P with E_B, E_C as its restrictions. It is in R, since R is local. By (universal) E = E_B ⊔_{E_A} E_C, with E_A := T_{P_A} W.

**Step 4. E → P is invertible.** The maps V → E_B, W → E_A and U → E_C are in L, and they form a map of spans, with
```
W → V :   (a₀, a₁) ↦ (a₀, a₁) on V,   ↦ (a₀, a₀) on U            W → U :   (a₀, a₁) ↦ (a₀, a₁) on U,   ↦ (a₀, a₀) on V.
```
So V ⊔_W U → E is in L.

> *Claim.* V ⊔_W U ≃ A, by the diagonals.

*Proof.* A map out of V ⊔_W U into Z is: maps v : V → Z and u : U → Z, a homotopy h on V from v(a₀, a₁) to u(a₀, a₀), a homotopy k on U from v(a₀, a₀) to u(a₀, a₁), and h ≡ k on A. The pairs (v, h) are contractible, with v(a₀, a₁) := u(a₀, a₀) and h constant. What is left is u, and k from u(a₀, a₀) to u(a₀, a₁) with k constant on A. Put z := u ∘ Δ, so z : A → Z with an identification l : z ≡ u ∘ Δ. Then (u, k) is contractible, and the condition fixes l. What is left is z. ∎

So a map s : A → E is in L. It sends a₀ to the class of (a₀, a₀) in E_B, which lies over (a₀, ι f a₀, refl), by the cancellation of c · c⁻¹. So A → E → P is inverse to the projection P → A. By 1 of §1, E → P is invertible.

**Step 5. Conclusion.** E_C → P_C is a restriction of E → P, so it is invertible, and U → P_C is in L. That map is the base change of A → B ×_D C along
```
P_C = {(a₀, c, r : ι f a₀ ≡ κ c)}  →  B ×_D C,      (a₀, c, r) ↦ (f a₀, c, r).
```
This is surjective: glue the propositions "b is merely in the image of f" over B and ⊤ over C to a family of propositions over D. They agree over A. A path ι b ≡ κ c carries the point over c to b. So by 3 of §1, A → B ×_D C is in L. ∎

*Literature.* The statement is that of Anel, Biedermann, Finster and Joyal ([arXiv:1703.09050](https://arxiv.org/abs/1703.09050), Theorem 4.1.1), whose hypothesis is that the pushout product of the two diagonals over A is in L. Their proof is modelled on the one in homotopy type theory. I read their statement and not their proof, so I do not claim that the one here is new.

*Where 5 and 6 are used.* 5 in step 2, for W → X → T X. 6 in step 3, for E → P.

*Checks.* With B = C = ⊤ it gives that an n-connected X has X → (N ≡ S) 2n-connected, Freudenthal. With f invertible, U_a = ⊤, the hypothesis holds for every L, and A → B ×_D C is invertible. ✓

## 3. Tools for degree 4

M is an abelian group (a set), K(M, n) its Eilenberg–Mac Lane object (Lemma 2a), Hⁿ(X; M) := ‖X → K(M, n)‖₀, and K := K(ℤ, 2) = ‖S²‖₂ with x ∈ H²(K; ℤ) the identity.

**The objects K(M, n).** K(M, 0) := M, K(M, 1) is BM (`wanted-rows-second-batch.md` §1), and K(M, n+1) := ‖ΣK(M, n)‖_{n+1}.

> **Lemma 2a.** K(M, n) is an (n−1)-connected n-type for n ≥ 1, and K(M, n) → ΩK(M, n+1) is an equivalence for every n ≥ 0.

*Proof.* The first part is clear, since Σ raises connectivity by one. n = 0 is ΩBM ≃ M. For n ≥ 2, X := K(M, n) is (n−1)-connected, so X → ΩΣX is (2n−2)-connected, and 2n − 2 ≥ n. So it is an equivalence after ‖–‖ₙ, and ‖ΩΣX‖ₙ ≃ Ω‖ΣX‖_{n+1}.

n = 1 is Proposition 9 of `wanted-rows-second-batch.md` with X := BM in place of the circle:
1. *A multiplication.* X × X is a pointed connected groupoid with the loops M × M, so it is B(M × M). As M is abelian, addition M × M → M is a map of groups. By the universal property of B it gives a pointed μ : X × X → X. On each axis μ is induced by the identity of M, so μ(y, ∗) ≡ y and μ(∗, z) ≡ z. So μ(y, –) is invertible at y = ∗, and so for every y, since X is connected.
2. *A family over ΣX* with fibres X and X and the gluing (y, z) ↦ (y, μ(y, z)) over X, by (effective) at ≡. Transport of ∗ along loops is a map τ : ΩΣX → X with τ ∘ σ ≡ 1, for σ : X → ΩΣX. So σ is injective on π₁.
3. σ is surjective on π₁, by Freudenthal at n = 0, as in step 1 there.
4. X and ‖ΩΣX‖₁ are connected 1-types, and σ is an isomorphism on π₁. So X ≃ ‖ΩΣX‖₁ ≃ Ω‖ΣX‖₂ = ΩK(M, 2). ∎

For M = ℤ, K(ℤ, 1) = S¹, so K(ℤ, n) = ‖Sⁿ‖ₙ.

**Cup products.** Pointed maps K → Map_∗(K(M, n), K(M, n+2)), for n = 0, 1, 2. The target is 2-truncated, so these are the pointed maps from S², which are the pointed maps K(M, n) → Ω²K(M, n+2) = K(M, n). Take the identity. This is ∪ : K × K(M, n) → K(M, n+2).
- *It is additive in both variables.* On the left the deviation is a pointed map from K ∧ K, which is 3-connected, to a 2-type. On the right it is, for each point of K, a pointed map K(M, n) ∧ K(M, n) → K(M, n+2). For n = 2 the object of these is a set, and K is connected, so the deviation is that at the base point, which is zero. For n = 0 and 1 use the loops of the case n + 1: ∪ for n is Ω of ∪ for n + 1, by Lemma 2a, as both correspond to the identity of K(M, n) = Ω²K(M, n+2). Maps of the form Ωh respect composition.
- *x ∪ y ≡ y ∪ x on K × K.* Maps K ∧ K → K(ℤ, 4) are determined on S² ∧ S², since S² ∧ S² → K ∧ K is 4-connected. *There the swap has degree 1.* Write S² ∧ S² as S¹ ∧ S¹ ∧ S¹ ∧ S¹. The swap is the permutation (13)(24), a composite of four transpositions of neighbours. Each is conjugate, by a permutation of the factors, to Σ²τ with τ the swap of S¹ ∧ S¹. Degrees multiply, so they do not change under conjugation, and the degree of the swap is (deg τ)⁴. As τ ∘ τ ≡ 1, (deg τ)² = 1. So it is 1, and the sign of τ is not needed. *This is the step that decides between 2μ and 0 in §4.*
- By construction, for a generator S² → K the map y ↦ (s ↦ s ∪ y), K(M, n) → Map_∗(S², K(M, n+2)), is an equivalence.

> **Lemma 3 (Gysin).** For n ≥ 0, y ↦ x ∪ y is an isomorphism Hⁿ(K; M) ≃ H̃ⁿ⁺²(K; M), for n ≤ 2.

*Proof.* For b in K let L_b := (b ≡ ∗). The total object of L over K is contractible, and L at ∗ is ΩK ≃ S¹. So ΣL_b is a family of 2-spheres, pointed by N.
1. The set of pointed maps ΣL_b → K up to homotopy is a family over K with fibre ℤ. The mapping objects are sets, and K is 1-connected, so the family is constant. Let θ be the section that is a generator at ∗.
2. K(M, n) → Map_∗(ΣL_b, K(M, n+2)), y ↦ θ_b ∪ y, is an equivalence at b = ∗, so at every b.
3. A section over K of the right side is a map on the total object of ΣL that is trivial on N. That object is K ⊔_⊤ K, by (universal). So it is a pointed map K → K(M, n+2).
4. So y ↦ e ∪ y is an isomorphism, with e(b) := θ_b(S), up to the sign from the choice of the pole. At n = 0, M = ℤ, it takes 1 to e. So e generates H²(K; ℤ) = ℤ, and e = ±x. ∎

So H¹(K; M) = 0, H³(K; M) = 0, and **H⁴(K; M) ≃ M by μ ↦ μ_∗(x ∪ x),** with μ : ℤ → M.

> **Lemma 4.** For Z pointed and 3-connected, H⁴(Z; M) ≃ Hom(π₄(Z), M), naturally in M.

*Proof.* Maps Z → K(M, 4) factor through B := ‖Z‖₄. For n ≥ 2 and B, B′ pointed (n−1)-connected n-types, Map_∗(B, B′) ≃ Map_∗(ΩB, ΩB′): the fibre of ΣΩB → B is ΩB ∗ ΩB, which is (2n−2)-connected, and 2n − 2 ≥ n. This is used three times, and at n = 1 it is the row on BG. Base points do not matter, since K(M, 4) is 1-connected. ∎

## 4. π₄(S³) ≃ ℤ/2

Let Z be the fibre of the truncation S³ → ‖S³‖₃ = K(ℤ, 3). By the long exact sequence Z is 3-connected and π₄(Z) ≃ π₄(S³).

**Z as a pushout.** S³ = ΣS². The family over S³ with total object Z has the fibre ΩK(ℤ, 3) ≃ K over each pole. By (universal)
```
Z  ≃  K ⊔_{S² × K} K,        with the two maps   pr(s, k) = k    and    act(s, k) = i(s) + k,
```
where i : S² → K(ℤ, 2) = ΩK(ℤ, 3) is the transpose of S³ → K(ℤ, 3), a generator.

**Cohomology of S² × K.** Map(S², K(M, 4)) ≃ K(M, 4) × K(M, 2), by the value at the base point and the rest. So
```
H³(S² × K; M) ≃ H³(K; M) ⊕ H¹(K; M) = 0,           H⁴(S² × K; M) ≃ H⁴(K; M) ⊕ H²(K; M) ≃ M ⊕ M.
```
The second part of i ∪ y is y, by the construction of ∪.

**The two maps in degree 4,** at μ_∗(x ∪ x) in H⁴(K; M):
- pr\* gives (μ, 0).
- act\* gives μ_∗ of (i + x) ∪ (i + x) = i ∪ i + i ∪ x + x ∪ i + x ∪ x. Here i ∪ i comes from H⁴(S²) = 0, and x ∪ i = i ∪ x. So it is **(μ, 2μ).**

**Mayer–Vietoris.** Maps Z → K(M, 4) are pairs of maps on K with a path between their restrictions to S² × K. The choices of the path are a quotient of H³(S² × K; M) = 0. So
```
H⁴(Z; M)  =  { (μ, μ′) :  (μ, 0) = (μ′, 2μ′) }  =  { μ in M : 2μ = 0 }  =  Hom(ℤ/2, M).
```
With Lemma 4, Hom(π₄(S³), M) ≃ Hom(ℤ/2, M), naturally in M. Take M := π₄(S³) and M := ℤ/2 for the two inverse maps. ∎

> **Theorem 5.** π₄(S³) ≃ ℤ/2. With Corollary 8 of `wanted-rows-second-batch.md`, π_{n+1}(Sⁿ) ≃ ℤ/2 for every n ≥ 3.

*Where the 2 comes from.* It is the middle term of (i + x)², so it uses that ∪ is commutative in degree 2. The proofs in homotopy type theory, by Brunerie ([arXiv:1606.05916](https://arxiv.org/abs/1606.05916)) and by Ljungström and Mörtberg ([arXiv:2302.00151](https://arxiv.org/abs/2302.00151)), use the James construction and the Hopf invariant. The way here is the classical one, by the fibre of S³ → K(ℤ, 3).

*M is a variable of the context*, a set with a group structure. The naturality used is that along the two maps in the last step.

## 5. Stabilisation for groupoids (E5)

A *k-tuply groupal n-groupoid* is a pointed (k−1)-connected (n+k)-type Z, k ≥ 1.

> **Proposition 6.** For k ≥ n + 2, Ω and Z ↦ ‖ΣZ‖_{n+k+1} are inverse between the pointed k-connected (n+k+1)-types and the pointed (k−1)-connected (n+k)-types, also on pointed maps.

*Proof.*
- Z → ΩΣZ is 2(k−1)-connected, by Freudenthal, and 2k − 2 ≥ n + k iff k ≥ n + 2. So Z ≃ Ω‖ΣZ‖_{n+k+1}.
- For Z′ on the other side, the fibre of ΣΩZ′ → Z′ is ΩZ′ ∗ ΩZ′, which is 2k-connected, and 2k ≥ n + k + 1. So ‖ΣΩZ′‖_{n+k+1} ≃ Z′.
- On maps, Σ ⊣ Ω. ∎

This is about one object at a time, which is all the kernel can say. The groupal structure is *defined* by the delooping. So the comparison with an operad (E14) and the recognition theorem (E15) are not touched. For n-categories, one would need Freudenthal for directed suspensions, with Hom_{ΣX}(0, 1) and lax pushouts. Nothing is known here.

## 6. The rows that stay unknown

*Later the same day:* B26, D5, D8, E11 and E15 are derived in [`filtered-colimits-finality-lax-adjoints.md`](filtered-colimits-finality-lax-adjoints.md), and what this section says of B33 is corrected there (§6). The table is the state before that.

| Row | What I have | What is missing |
|---|---|---|
| B26, filtered colimits commute with finite limits | For families of groupoids over J the colimit is the localised total object. So the claim is that \|E ×_G H\| → \|E\| ×_{\|G\|} \|H\| is invertible for families over a filtered J | that for a point g of G over j the fibre of \|E\| → \|G\| is the localisation of E pulled back along j ↓ J → G. This is Theorem B for J filtered, so A18 should come first. Ind(C) needs a universe |
| D34, squares | An object is determined by its squares, trivially: [⟦Dᵐ⟧ ⊗ ⟦D⁰⟧, C] are its cells, and (cells) applies to a map | which families of squares come from an object. That is the realisation problem, item D of the comparison |
| D5, finality for lax colimits | the unmarked case is A17 | marked cocones, and the localisation of a marked comma |
| D8, adjoints of lax transformations | the adjoint exists over the core | that a lax square of right adjoints is the same as one of left adjoints, for whole objects. It needs mates for lax cells (C1), written for objects of squares |
| B33, additivity | the definition | the realisation of a simplicial groupoid commutes with the pullbacks used. This is again item D |
| E14, E15 | §5 is the form by deloopings | a definition of the coherent operad by a finite signature |
| E11 | | E10 with lax cells |
| E22, H3 | | not tried beyond the comparison |

B33 and D34 wait for item D (an object from its homs), and E15 waits for E14.

## 7. To be read

1. §2, step 2, that the two maps W → P_A agree with the cell on A, and the Claim in step 4.
2. §3, the additivity of ∪ at n = 0, 1, 2, and Lemma 3, step 3.
3. §4, the second component of act\*.
