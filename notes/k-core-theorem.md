# The k-core as a term, with its lifting rule, for every k ≥ 2

> **Not a proof in the present kernel (2026-12-23).** It uses tests at a generic point ((EQ-pt), (INV-pt), (Det)), which are no longer available. The statement has a new and shorter proof in [`k-core-by-classifier.md`](k-core-by-classifier.md).

*2026-12-22, ledger S90. By "Check the strict inner interchange proof", at the coordinator's request. One proof in the final kernel: with (EQ-pt), without SUB. Argument level. **Independently checked 2026-12-22: CORRECT WITH FIXES** (`reviews/k-core-theorem-check-2026-12-22.md`, PR 2334). The fixes K1–K3 and the small ones are applied here. It replaces, for the spec's purposes, `k-test-closure.md`, `k-core-by-homs.md` §5 and `reviews/k-core-monicity-2026-12-22.md` §3, whose arguments it reuses and shortens.*

## 0. Statement

I = ⟦D¹⟧. C_jS := [⟦Dʲ⟧, S] is the lax cotensor, σ* : C_{j−1}S → C_jS the degenerate cells. A *point* is a variable x : ⊤ → S in the context. Statements about a generic point are derivations in Γ, x. They do not give the same statement at a map U → S by substitution. Where a family over a groupoid is needed, (G-abs) supplies it, inside (Det) and T2 (§1).

**The k-test.** For k ≥ 1 and h : S → Z, H_k(h) says that the generic k-cell of S goes to an `inv` cell of Z. As one mark: the mono C_kS ×_{C_kZ} C_{k−1}Z → C_kS is `inv`.

**ABS(k).** For every Y, in every context, there is t_k : T_k(Y) → Y such that:
- (tail) every cell of 𝒦(W, T_k(Y)) of level ≥ k is `inv`, for every W. So t_k passes H_k;
- (mono) t_k is monic;
- (points) every point of Y lifts to T_k(Y);
- (lift) every h : W → Y with H_k(h) factors through t_k.

By (mono) the factorisation is unique up to contractible choice. (lift) and (mono) at W ⊗ Dʲ give the rules for cells, the analogues of (SUB-lift) and (SUB-cons).

> **Theorem.** ABS(k) holds for every numeral k ≥ 1, with the terms T_1(Y) := Core(Y) and T_k(Y) of `groupoid-core.md` §1.31, recalled in §3. (tail) gives the cotensor datum of `grpd_k` on T_k(Y).

*The four claims of `groupoid-core.md` §1.31.* (i), monicity, is (mono). (ii), t_k passes H_k, is Lemma 3, and also follows from (tail). (iii), the lifting rule, is (lift) with (mono). (iv), T_k(Y) is `grpd_k`, is (tail): see the end of §5.

*Base.* ABS(1) is `collage-rule.md` §8 with `reviews/core-without-sub-check-2026-12-22.md`. Core(Y) is the limit term.

**The induction** is on the external numeral k. Write m := k − 1 ≥ 1 and core_m := T_m. Assume ABS(m).

    ABS(m)  ⟹  closure at k (§2)  ⟹  the stages and T_k pass H_k (§3)
            ⟹  the homs of T_k are core_m of the homs of Y (§4)  ⟹  ABS(k), by (EQ-pt) twice (§5).

**What (EQ-pt) removes.** The earlier route went through density: (D)^k, the collapse of the high cells of W, and a map into a bifibration for monicity. None of these is needed. Once the homs of T_k are known, (EQ-pt) gives (mono) and (lift) directly.

## 1. Tools

> **(G-abs) and (Det) are not needed** (2026-12-23). `conjectures/answered/g-abs-fixed-marks.md` §§2–5 replaces every step here that uses them: T1, T2, step 8 of Lemma 2, and "Full faithfulness from homs". It is checked, `reviews/g-abs-fixed-marks-s2-5-check-2026-12-23.md`. The replacements are the test of cells over a groupoid (`g-abs-uses.md` §5, Corollary 2), Lemmas D⁺ and D⁻, Lemma GM, and one hom object with both ends varying over the core. That is the argument in use. The steps below with (Det) and (G-abs) stay as the proof at points.

**Rules and lemmas used.**

| Name | Where | Used in |
|---|---|---|
| limits, cotensors, (LIFT-inv), (LAM-inv) | spec ch. 3, 6 | throughout |
| (INV-fac), (S-conj), (COH-inv) | spec ch. 3 | throughout |
| FULL: (FULL-uni), (FULL-lift), clause at points | spec §6.8 | §§2, 4 |
| (EQ-pt) | `collage-rule.md` §5 | §5; (INV-pt) |
| (INV-pt) | from (EQ-pt), `collage-rule.md` Prop. 3 | (Det) |
| (G-abs) | spec §6.10 | (Det), T2 |
| (Det), (Det°): (G-abs) with Lemmas D⁺, D⁻ | below; `rule-replacements.md` B.2 | T1, §§2, 5 |
| (×-out), the target clause of the gap mark | spec ch. 8 | §2 at k ≥ 3, item 4 |
| products preserve colimits (F8) | spec §9.6 | §§2, 4 |
| DESC₀, DESC₁, (DESC-cc), (DESC-univ), at both variances | spec §9.2 | §§2–4 |
| (FIB-tr), with (tr-nat), (tr-map), (tr-cc) | spec §9.2 | §§2, 4 |
| (LOC-fib); colimits in Fib(A) of finite graphs of preserving maps | spec §9.2; `k-core-inputs.md` Theorem 7 | §§2, 4 |
| commas p ↓ S are cocartesian (DJ-cocart_L), and the composition map out of (K° → A) ↓ A | spec §9.4 | §§2, 4 |
| INIT, ℕ and ℕ-recursion, pseudo colimits | spec §§9.2, 9.3 | §§2, 3 |
| (MIX-intro), (MIX-refl) | spec ch. 8, `collage-rule.md` §8 | §2 at k = 2 |

The uniqueness half of DJ_L is not used. Where one would expect it, transport along the universal cell does the work:

**Transport of the identity.** Let s, x be points of S, H := Hom_S(s, x), and c : H ⊗ I → S the universal cell. Then (tr_c of s ↓ S) takes 1_s to 1_H, by (tr-cc). (This is step 2 of Lemma 2 in `collage-rule.md` §8.1.)

(Det): a map of cocartesian fibrations over S that preserves cocartesian cells is `inv` if it is `inv` over a generic point of S. (Det°) is the same for cartesian fibrations.
*Proof.* Let G := Core(S). At a generic point g of G the map has an inverse, by hypothesis. By (G-abs), used twice, it has an inverse over G (the example of spec §6.10; `truncation-from-homs.md` Proposition Q). That is the premise of Lemma D⁺, resp. D⁻. ∎ (EQ-pt) does not replace (G-abs) here: its full-faithfulness premise is the same statement one level up, without end.

SUB, (GLB) and the marks `grpd_k` for k ≥ 2 are not used. (G-abs) is used only through (Det) and T2. `grpd_1` is used for ℕ, for Core(–), and for objects over them. It is the cotensor datum.

**T0. Higher levels.** *If H_k(h), then h sends every cell of level j ≥ k, over every W, to an `inv` cell.*
*Proof.* Let θ : W ⊗ Dʲ → S and a := j − k. The collapse c : Dᵃ ⊗ Dᵏ → Dʲ has the principal cell as a section, up to coherence. θ ∘ (W ⊗ c) is a k-cell β of 𝒦(W ⊗ Dᵃ, S). So h β is `inv`. Its component at the top cell of Dᵃ is a Gray cell with the later factor h β, so it is `inv` by (INV-fac). That component is h θ, up to coherence. (S-conj). ∎

**T1. The hom-wise test.** *For k ≥ 2, H_k(h) holds iff H_m holds for Hom_S(s, s′) → Hom_Z(h s, h s′) at generic points s, s′.*
*Proof.* H_k(h) says that v has a section, and v is monic, because an `inv` cell between degenerate cells comes from an `inv` cell of their bases (`collage-rule.md` Prop. 3, step 2). So H_k(h) says that v is `inv`. Here v : E := C_kS ×_{C_kZ} C_mZ → C_kS. By the lemma below, E and C_kS are cocartesian over S by the 0-target, and v is a preserving map between them. By (Det) we may fix the target s′. Over the source copy of S the same objects are then cartesian. By (Det°) we may fix s. There v is C_mH ×_{C_mH′} C_{m−1}H′ → C_mH for H := Hom_S(s, s′) and H′ := Hom_Z(h s, h s′). That is H_m of H → H′. ∎

*Lemma (cells as arrows between lower cells).* Let M_S := C_mS and N := M_S ×_{M_Z} C_{m−1}Z, along M_S → M_Z and σ*. Let d : S → M_S and d′ : S → N send a point to its degenerate cell. Then

    C_kS ≃ (S × S) ×_{M_S × M_S} [I, M_S],      E ≃ (S × S) ×_{N × N} [I, N],

and v is induced by N → M_S. So over the 0-target C_kS is the base change along d of the comma d ↓ M_S, and E is the base change along d′ of the comma d′ ↓ N. Both are cocartesian, and v preserves the lifts, because a map of commas that comes from a map of the bases does. At a fixed target the same holds over the 0-source, with the commas into a point, which are cartesian.
*Proof.* The collapse q : I ⊗ Dᵐ → Dᵏ sends {0} ⊗ Dᵐ and {1} ⊗ Dᵐ to points, and Dᵏ is the pseudo pushout it describes, for each numeral k. A map W ⊗ I ⊗ Dᵐ → S is a map W → [I, M_S]. This gives the first formula. σ_k q factors through I ⊗ σ_m. So C_mZ → C_kZ is [I, –] of C_{m−1}Z → M_Z, with the ends over Z. [I, –] preserves limits. So E, an arrow of M_S and an arrow of C_{m−1}Z that agree in M_Z, is an arrow of N, with its ends in the image of S. ∎ (q reverses some faces of Dᵐ. That relabels the shape and does not matter here. The fibre over (s, s′) is read with the other collapse, Dᵐ ⊗ I → Dᵏ, which gives C_m(Hom_S(s, s′)).)

**T2. Families over a groupoid.** *If B is `grpd_1` and S → B, then H_k(h) for h : S → Z holds iff it holds on the fibre S_b at a generic point b.* C_jB ≃ B, by the `grpd_1` datum, σ* monic, and T0. So C_kS is the total of the C_k(S_b), and a map over B with an inverse at a generic b has one over B, by (G-abs) at G := B. For the same reason core_m of a total over B is the family of the core_m of the fibres: K_b → H_b has (tail) and (mono) by restriction, and a map W → H_b that passes H_m lifts to K, over b. ∎

**T3. Sliding.** *For r : H → K and s : K → H, the pseudo coequaliser of 1 and s r on H is equivalent to that of 1 and r s on K.* The maps are induced by r and s, and the homotopies are the cocone cells themselves. ∎ Write Q(H, σ) for the pseudo coequaliser of 1 and σ. *Example:* Q(K × ℕ, 1 × succ) ≃ K.

**T4. Precomposition and products.** H_k(h) implies H_k(h g). If f : S → Z and f′ : S′ → Z′ pass H_k, so does f × f′, and so does g ∘ f for every g : Z → Z″. ((LIFT-inv) for the limit; whiskering.) ∎

## 2. Closure

> **Proposition 1.** Let S be the pseudo colimit of a finite graph of objects, with legs from the pieces A, and h : S → Z. If each h_A : A → S → Z passes H_k, then h passes H_k.

*Proof.* By T1, fix a point s of S and prove H_m for Hom_S(s, –) → Hom_Z(h s, h –) at a generic point. Put L(s) := s ↓ S and Λ := h*(h s ↓ Z), both cocartesian over S, and ĥ : L(s) → Λ, (u, φ) ↦ (u, h φ). Write Λ_A for the restriction to a piece.

**Lemma 2.** For each piece A there is a cocartesian fibration K_A → A with a preserving map to Λ_A, which at a generic point a is core_m(Λ_a) → Λ_a. For an arrow C → A of the graph, K_C ≃ K_A|_C over Λ_C.

*Proposition 1 from Lemma 2.*
1. DESC₀ glues the K_A to K → S. DESC₁ glues the maps to K → Λ, which is preserving by (DESC-cc).
2. *At a generic point x of S, K_x ≃ core_m(Λ_x) over Λ_x.* Put P_x := K_x ×_{Λ_x} core_m(Λ_x) and F := Full(S; x. (P_x → K_x) inv, (P_x → core_m(Λ_x)) inv). Each piece maps into F by Lemma 2 and (FULL-uni). The comparison cells of the colimit lift by (FULL-lift). So F → S has a section, and every point of S satisfies the test.
3. The identity 1_{h s} is a point of Λ_s. By (points) at m it lifts to a point κ₁ of K_s. Let x be a generic point of S, and c the universal cell of H := Hom_S(s, x). Transport of K along c gives tr_c(κ₁) : H → K_x. K → Λ is preserving, so by (tr-map) the image of this in Λ_x is tr_c(1_{h s}), taken in Λ. ĥ is preserving too, so that is ĥ_x(tr_c(1_s)) = ĥ_x, by (tr-map) and the transport of the identity.
4. So at a generic point ĥ factors through core_m(Λ_x), and it passes H_m by (tail) and T4. ∎

### Proof of Lemma 2 at k = 2 (m = 1)

K_A := {h s} ×_Z I\ᵐZ ×_Z A, the marked comma, a limit.
- *Fibre at a.* Maps W → K_a are the maps f : W → Hom_Z(h s, h a) such that the corresponding W ⊗ I → Z has mix(W | I). If f passes H_1, the mark holds by (MIX-intro). If the mark holds, f passes H_1 by (MIX-refl). So K_a has the lifting rule of Core(Λ_a).
- *Fibration.* (CF-1) holds because a pseudo square composed with an arrow of A is pseudo. (CF-hom) at level 1 transports along a 2-cell θ of A by composing with φ ; h θ, which is `inv` since h_A passes H_2. Above that the fibres are groupoids. (`reviews/k-core-closure-k2-check-and-rel-2026-12-22.md` §1.)
- *Restriction to C* is a pullback, so it is compatible. ∎

### Proof of Lemma 2 at k ≥ 3 (m ≥ 2)

There is no limit formula here. K_A is the fibrewise image of a free fibration.

1. *Cores over the points.* K° := core_m(Λ_A ×_A Core(A)). By T2 its fibre at a is M_a := core_m(Λ_a).
2. *Free fibration.* G := (K° → A) ↓ A, with the preserving map g : G → Λ_A, (φ, f) ↦ φ ; h f, the composition map of commas. Its fibre at a′ consists of the pairs (φ ∈ M_a, f : a → a′).
   - *g passes H_m on fibres.* It is the composition map out of the product Hom_Z(h s, h a) × Hom_Z(h a, h a′), over the groupoid Core(A), after M_a → Λ_a and Hom_A(a, a′) → Hom_Z(h a, h a′). The first passes by (tail), the second by T1 for h_A. Use T2 and T4.
   - So g_a : G_a → Λ_a factors through M_a, by (lift). And M_a → G_a, φ ↦ (φ, 1_a), is a section, since M_a → Λ_a is monic.
3. *Cylinder.* Cyl is the fibration over A × I with ends G and Λ_A and transport g (`k-core-inputs.md` Theorem 7, step 2), read over A. It maps to I. Its part over 0 is G and its part over 1 is Λ_A. It retracts onto Λ_A.
4. *Partial tuples.* Let Č be the object of (N : ℕ, λ, σ : ℕ → Cyl over the constant λ) such that S := {i : σ(i) over 0} is nonempty and i < N on S. Both conditions are `inv` marks on canonical cells, so FULL forms Č inside a limit:
   - *i < N on S:* the cell from (i ↦ σ(N + i)) to the constant 1, in ℕ\I.
   - *S nonempty, given the bound:* the cell from 0 to the finite meet ∧_{i<N} σ(i), in I. The meet is defined by ℕ-recursion on N from a meet I × I → I, with ∧_{i<0} := 1. The meet comes from the connection (I, I ▸ I) of spec §9.0. I is `grpd_2`, so the target clause at p = q = 1 gives the connection mix(I|I), and by (×-out) it factors through I × I. At a point the σ(i) lie in Core(I) ≃ ⊤ ⊔ ⊤, so by recursion the meet is 0 iff some σ(i) with i < N is.

   They are stable under transport over A, which acts on each entry. ℕ\(–) preserves limits and marked cotensors. So Č is a cocartesian fibration over A, and Č → Λ_A is preserving.
5. *Localise and shift.* Let 𝒲 be the family of arrows of Č that forget entries and leave a nonempty set. In each coordinate they are the cocartesian lifts over I. They have constant λ, so they are vertical over A, and transport preserves the family. Let L be the localisation at 𝒲 (LOC-fib). The shift τ(N, λ, σ) := (N + 1, λ, σ) preserves 𝒲. Put K_A := Q(L, τ), the coequaliser in Fib(A) (`k-core-inputs.md` Theorem 7). All of this commutes with restriction to a point.
6. *Č_a → Λ_a passes H_m.* By T1 (m ≥ 2) take points x, x′ of Č_a. S(x′) is a map ℕ → Core(I) ≃ ⊤ ⊔ ⊤, so it is decidable. It is bounded and nonempty, so ℕ-recursion gives its least element i. The index i, and the case whether σ(i) lies over 0 or 1, are functions of points only: an arrow of Č_a can move an entry from 0 to 1. So take them as maps on G := Core(Č_a)², where arrows are `inv` and lie over identities of I. Then G ≃ G₀ ⊔ G₁ by the case. The claim H_m at (x, x′) is an `inv` mark, so it defines a full sub-object of G, and it is enough to map G₀ and G₁ into it, by (FULL-uni). The map Hom_{Č_a}(x, x′) → Hom_{Λ_a}(λ, λ′) factors through the coordinate i.
   - If σ(i) lies over 0, it factors through Hom_{G_a}(σ(i), σ′(i)), and G_a → Λ_a passes H_m by item 2.
   - If σ(i) lies over 1, the hom at coordinate i is empty, since I has no arrow 1 → 0.

   So Č_a → Λ_a factors through M_a, by (lift).
7. *The fibre is M_a.* Let p : L_a → ℕ × M_a be the induced map (𝒲 has constant λ), and j : ℕ × M_a → L_a, (N, μ) ↦ (N + 1, μ, the single entry (μ, 1_a) at place N). Consider the tuple e that adds this entry, for μ = p(λ), to σ at the free place N. Forgetting it gives τ, and forgetting all the others gives j p. Both arrows are in 𝒲, naturally in the tuple. So τ ≅ j p on L_a. And p j is 1 on M_a and the successor on ℕ. By T3, K_{A,a} = Q(L_a, j p) ≃ Q(ℕ × M_a, succ) ≃ M_a, over Λ_a.
8. *Restriction to C.* The steps are natural in preserving maps, and K°_C → K°_A|_C gives K_C → K_A|_C over Λ_C. At a generic point both sides are core_m(Λ_c), so it is an equivalence by (Det). ∎

(`k-test-closure.md` §3 with J1–J4. New here: item 6 by T1, which needs no reduction to groupoid parameters, and item 7 by T3, which needs no interleaving.)

## 3. The term

This is the term of `groupoid-core.md` §1.31, unchanged. C := Core(Y), with c : C → Y. B := C × C, which is `grpd_1`. H := B ×_{Y × Y} [I, Y], the pseudo pullback. K := core_m(H). By T2 the fibre of K over (c, c′) is K_{cc′} = core_m(Hom_Y(c, c′)). X over ℕ × Y is the initial algebra with
- at grade 0: j : C → X, a multimap e : (K, I ▸ X), and `inv` cells e₀, e₁ that attach the ends of e to j h₀ and j h₁,
- a shift i : X → X over the successor and 1_Y,
- an `inv` cell κ : i π₁ ≅ i π₂ on X ×_{ℕ×Y} X, over the pullback's cell.

**The grade-0 part as an object.** Let A over Y be the initial algebra of j, e, e₀, e₁ alone. For this proof only, let Σ_BK be K ⊗ I with its two ends collapsed to B. By initiality A is the pseudo pushout of C ← B ⊔ B → Σ_BK, by the source on the first copy and the target on the second. And an algebra for the whole signature is an object V over ℕ × Y with a map A → V at grade 0, a shift and a κ. So A may be used in proofs, although the term does not name it.

**T_k(Y) := Q(X, i)**, with q : X → T_k(Y) and t : T_k(Y) → Y. Write |x| for the grade.

**Lemma 3.** A, X and T := T_k(Y) pass H_k over Y.
*Proof.*
1. *Σ_BK.* By T2 work at a point of B, with ΣK for K := K_{cc′}. The points of ΣK are s and t: its fibres over the ends of I are ⊤, and Core(I) ≃ ⊤ ⊔ ⊤. Its homs are ⊤, ∅, ⊤ and Hom(s, t) ≃ K (`reviews/core-without-sub-check-2026-12-22.md` §2; for the source t the same descent with ∅ over s). K → Hom_Y(c, c′) passes H_m by (tail). So T1 applies.
2. *A.* C and B are `grpd_1`, so they pass H_1, and H_k by T0. Use Proposition 1.
3. *Unfolding X.* Algebras for the signature are algebras for the functor F(V) := A ⊔ coeq(V ×_{ℕ×Y} V ⇉ V), with A at grade 0 and the second part one grade up. By Lambek's argument the structure map F(X) → X is an equivalence. So X₀ ≃ A, and X_{n+1} is the pseudo coequaliser of X_n ×_Y X_n ⇉ X_n.
4. *X.* "X_n → Y passes H_k" is an `inv` mark at the point n. Let N′ := Full(ℕ; n. that mark). Then 0 ∈ N′ by 2. If n ∈ N′, then X_n and X_n ×_Y X_n pass (T4), so X_{n+1} passes by Proposition 1. By ℕ-recursion N′ → ℕ has a section. So every X_n passes, and X does by T2 with base ℕ.
5. *T* is the pseudo coequaliser of 1, i : X ⇉ X. Use Proposition 1. ∎

## 4. The homs of T

> **Proposition 4.** At generic points z, z′ of T, the map Hom_T(z, z′) → Hom_Y(t z, t z′) is core_m(Hom_Y(t z, t z′)).

**Iterates.** ℕ-recursion in the slice over T gives iⁿ : X → X with q iⁿ ≅ q, and iⁿ i ≅ i iⁿ over T, by uniqueness of recursion (`low-cores-higher-cuts.md` §1).

*Step 1: homs of T are a retract of a sequential colimit.* Fix a point x of X. Over y in X put

    D_n(y) := Hom_X(i^{n+|y|} x, i^{n+|x|} y),    σ : D_n → D_{n+1}, φ ↦ i φ.

Both ends have grade n + |x| + |y|.
- D := ∐_n D_n is a cocartesian fibration over X. It is a pullback of the comma of the map ℕ → ℕ × X, n ↦ (n, iⁿx), along a map that depends on y and on grades. σ is preserving. So D̄ := Q(D, σ), taken in Fib(X), is a cocartesian fibration over X, with fibre Q_n(D_n(y)) (`k-core-inputs.md` Theorem 7).
- D_n(i y) ≃ D_{n+1}(y). So i*D̄ ≃ D̄, by T3 for the shift. DESC₀ glues D̄ to a cocartesian fibration D^T over T.
- *Decode.* d : D^T → (q x ↓ T), φ ↦ q φ conjugated by q iⁿ ≅ q. It is preserving, and compatible with σ and with the gluing. (DESC₁.) It sends [1], the class of 1 ∈ D_0(x), to 1.
- *Encode, at a point y.* Let c be the universal cell of Hom_T(q x, q y). Put enc := tr_c[1] : Hom_T(q x, q y) → D^T_{q y}, by (FIB-tr).
- d ∘ enc ≅ tr_c(d[1]) = tr_c(1) ≅ 1, by (tr-map) and the transport of the identity.

So at a point y, Hom_T(q x, q y) is a retract of Q_n(H_n), H_n := D_n(y), over Hom_Y(t x, t y). *That d ∘ enc ≅ 1 is all that is used. The other composite is not needed.*

*Step 2: the sequential colimit is K.* Put K := core_m(Hom_Y(t x, t y)) and H := ∐_n H_n.
- *r : H → K × ℕ.* X passes H_k, so H_n → Hom_Y passes H_m by T1. Use (lift) at m.
- *s : K × ℕ → H, over the successor.* The points t x and t y lift to points c, c′ of C. The pair (x, i^{|x|} j c) is a point of X ×_{ℕ×Y} X. So is (i^{n+|y|} x, i^g j c), with g := n + |x| + |y|, and κ at it gives i^{n+1+|y|} x ≅ i^{g+1} j c. The same holds for y and c′. The generic arrow of A over K, shifted g + 1 times and corrected at both ends by these values of κ, is a map K → H_{n+1} over Hom_Y.
- *r s ≅ 1 × succ,* since K → Hom_Y is monic.
- *s r ≅ σ.* Over H_n let φ be the generic arrow, and φ̃ : i^g j c → i^g j c′ the arrow of A over its image r φ, shifted g times. φ and φ̃ have the same image in Y, up to the given `inv` cells. So (φ, φ̃) is an arrow of X ×_{ℕ×Y} X with parameter H_n. The naturality cell of κ at it is `inv` by (INV-fac), and it joins i φ to i φ̃ corrected by κ at the two ends, which is s r φ. (The corrections are values of κ at the ends of this very arrow. Shifts of κ(x, i^{|x|} j c) would agree with them only one stage later, because κ on the diagonal need not be 1.) The cell lies over the identity of Y, since κ does.
- By T3, Q(H, σ) ≃ Q(K × ℕ, 1 × succ) ≃ K, over Hom_Y.

*Step 3.* So there are maps Hom_T(q x, q y) → K → Hom_T(q x, q y) over Hom_Y with composite 1. The other composite K → K is over Hom_Y, so it is 1, since K → Hom_Y is monic. This proves the proposition at stage points.

*Step 4: all points.* Put P := Hom_T(z, z′) ×_{Hom_Y(t z, t z′)} core_m(Hom_Y(t z, t z′)) and

    F := Full(T × T; (z, z′). (P → Hom_T(z, z′)) inv, (P → core_m(Hom_Y(t z, t z′))) inv).

X × X maps into F by step 3. T × X is the pseudo coequaliser of X × X in the first variable, and T × T that of T × X in the second, since products preserve colimits (F8, spec §9.6). The comparison cells lift by (FULL-lift). So F → T × T has a section. ∎

## 5. ABS(k)

**(tail).** By T1 for 1_T: 1 on Hom_T(z, z′) passes H_m, by Proposition 4 and (tail) at m. Then T0.

*The datum of `grpd_k`.* H_k(1_T) says that σ* : C_{k−1}T → C_kT, the base change of itself along 1, has a section up to an `inv` cell: a map s : C_kT → C_{k−1}T with σ* s ≅ 1. This is the cotensor datum, so T_k(Y) is `grpd_k`.

**(points).** Let y : ⊤ → Y. ⊤ is `grpd_1`, so y lifts to C, which maps to A, X and T.

**Full faithfulness from homs.** *Let v : J → W. If Hom_J(a, b) → Hom_W(v a, v b) is `inv` at generic points a, b of J, then [I, J] → J² ×_{W²} [I, W] is `inv`.* Both sides are cocartesian over the target copy of J, and over a fixed target they are cartesian over the source copy. The map preserves both structures. Use (Det), then (Det°). ∎

**(mono).** Apply (EQ-pt) to Δ : T → P := T ×_Y T.
- *Fully faithful.* On homs at points it is H → H ×_{Hom_Y} H for H := Hom_T(z, z′). This is `inv`, since H → Hom_Y is monic, by Proposition 4 and (mono) at m.
- *A generic point lifts.* It is (z, z′, γ : t z ≅ t z′). γ is a point of Hom_Y(t z, t z′), so by (points) at m and Proposition 4 it lifts to u : z → z′. In the same way γ⁻ lifts to u′. The cells γ γ⁻ ≅ 1 and γ⁻ γ ≅ 1 lift too: Hom_T(z, z) → Hom_Y(t z, t z) is monic, which means that its diagonal is `inv`. The first cell makes (u u′, 1) a point of Hom_T(z, z) ×_{Hom_Y} Hom_T(z, z), and the inverse of the diagonal turns it into u u′ ≅ 1. The second is the same at z′. So u is `inv`, and (1_z, u) joins Δ(z) to (z, z′, γ).

So Δ is `inv`, and t is monic.

**(lift).** Let h : W → Y pass H_k. Apply (EQ-pt) to v : M := T ×_Y W → W.
- *Fully faithful.* At points (z, w), (z′, w′) of M, the map on homs is Hom_T(z, z′) ×_{Hom_Y} Hom_W(w, w′) → Hom_W(w, w′). It is the base change of core_m(Hom_Y) → Hom_Y along Hom_W(w, w′) → Hom_Y. The latter passes H_m by T1. By (lift) and (mono) at m the base change is `inv`.
- *A generic point w lifts,* since h w lifts to T by (points).

So v is `inv`, and h factors as W ≃ M → T. ∎

This completes the induction. ∎

## 6. Checks on the proof

**No circle.** At k, §§2–5 use ABS(m), on objects built from Y and on Λ_a, and nothing about T_k before it is proved. Proposition 1 is used at k only. T1 lowers k by one, and is used at k ≥ 2, and at m only when m ≥ 2 (Lemma 2, item 6). (EQ-pt), (INV-pt) and (Det) come before the k-cores: Proposition 3 of `collage-rule.md` uses neither (Det) nor any core, and (Det) uses Core only.

**No use of SUB.** The only abstraction rule used is (G-abs), which reads `grpd_1` only. Lemmas D^± take Core(W) and need only its rules. Core is the limit term. The (GLB) test at SUB's tail premise, which `k-core-closure.md` (K1) used, is replaced by T1.

**Where each hypothesis is needed.**
- *h_A passes H_k* (§2): for the walking 2-cell α with h α not `inv`, k = 2, transport along α leaves K_A, so K_A is not a fibration.
- *The iterated kernel pairs in X.* A single colimit of overlaps of A does not do. For Y = [2] the arrows 01, 12 and 02 are all in A, and the composite 01 ; 12 is a second arrow 0 → 2 there. κ identifies the two one stage later.
- *The lax cotensor in (EQ-pt).* With the pseudo one, (lift) would hold for ∂D² → D² (`reviews/eq-pt-check-2026-12-22.md` §5).

**Test.** k = 2, Y = D² with 2-cell α : f ⇒ g. C = {s, t}, K_{st} = {f, g} is discrete, and K_{ss}, K_{tt} are points. So A is ∂D² with a free loop e(1_s) at s and one at t. The pair (e(1_s), 1_s) is an arrow of the kernel pair, so κ makes i e(1_s) equal to i 1_s = 1. The homs of T_2 are ⊤, ⊤, ∅ and {f, g}, so T_2 = ∂D², the 2-core. ✓ (The degenerate arrows in K are why A itself is not the answer even here.)

**Inputs that were sketches.** Until 2026-12-22 this list had five entries. They are now proved in `k-core-inputs.md`, which is independently checked (correct with fixes, applied):
1. Commas F ↓ G of two maps are fibrations over their ends (Lemma 1 there; `former-certificates.md` §5 has the case of a family).
2. C_kS over its two ends, with fibres C_m(Hom) (Lemma 2; the lemma in T1).
3. ℕ\(–) and a transport-stable FULL keep the whole (CF-hom) tower (Lemmas 3, 5, 6). Used in item 4 of Lemma 2.
4. Finite graphs of preserving maps have colimits in Fib(A), computed at points (Theorem 7). Colimits over a non-trivial base are read in Fib(A), not on total objects.
5. The iterates of i over T with their coherence (Lemma 8).

(EQ-pt) itself is a rule, sound, with its gluing row argued (`reviews/eq-pt-check-2026-12-22.md`).

**Not covered.** (tail) is for a shape input in the last gap. For k ≥ 2 the inner-gap reading of (OBJ-k) is derived separately, by GT′ (`reviews/globe-test-gt-check-2026-12-22.md` §2, second reading `reviews/gt-prime-second-reading-2026-12-22.md`).

**Scope.** The coinductive model and the marked gluing; C for evidence without towers, as for (EQ-pt).

## 7. Owners

- Done: the repaired items 4 and 6 of Lemma 2, (Det) and the lemma in T1 were read again by "Build comparison cells for closed binders" and by "Review the Rocq port", and are right.
- Done: the spec cites the theorem with (G-abs) in its list of tools (ch. 6 §6.9), and the inner-gap clause at k ≥ 2 is derived.
