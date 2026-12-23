# Closure of the k-test under pseudo colimits, from the (k − 1)-core

*SUB is no longer a rule (spec PR 2294, kernel K_A). This note's uses of SUB are a record of the kernel of its time; the replacements are in `groupoid-core.md` §1.30 and `kernel-soundness.md` §50.*

*2026-12-22, S64(c⁗)(ix), thread "Get the groupoid core by comprehension". This is the write-up the tuple-quotient check asked for (`reviews/tuple-quotient-check-2026-12-22.md` §4, item 1). It assembles four pieces into one proof:*
- *the k = 2 argument of `reviews/k-core-closure-check-2026-12-22.md` §3 (PR 2136), with the fix to its step 4 from `reviews/k-core-closure-k2-check-and-rel-2026-12-22.md` §1 (PR 2141);*
- *the reduction to the (k − 1)-core from PR 2141 §3, which was checked in `reviews/rel-reduction-check-2026-12-22.md` (PR 2143);*
- *its step 3 replaced by PR 2143 §3, the tuple quotient;*
- *the three points of the tuple-quotient check §2 (PR 2145).*

*Argument level, sketch. It supersedes `k-core-closure.md`, whose (K2′) failed.*

> **2026-12-22: `k-core-theorem.md` is the one complete proof** (closure, monicity, lifting rule and `grpd_k` for every k ≥ 2, with (EQ-pt), without SUB; not yet independently checked). Its §2 repeats the proof below with J1–J4 applied and two steps shortened.

> **Assembled check 2026-12-22 (`reviews/k-test-closure-assembled-check-2026-12-22.md`, PR 2163): sound in outline**, with one repair and three precisions, applied here.
> - **J1 (step 3), repaired.** DESC₀ glues along the lax arrow over A ⊗ ⟦D¹⟧, not A × ⟦D¹⟧, so it does not give Cyl ∈ Fib(A × ⟦D¹⟧), which steps 6–7 use. Build Cyl instead as the mapping cylinder (G × ⟦D¹⟧) ⊔_{G × {1}} Λ in Fib(A), by (LOC-fib) at a finite graph. Its ends are still G and Λ, and everything after step 3 reads it unchanged.
> - **J2 (step 8).** The least-element choice U → ℕ is a term because U → ℕ\⟦D¹⟧ factors through ℕ\Core(⟦D¹⟧) and Core(⟦D¹⟧) ≅ ⊤ ⊔ ⊤. No map ⟦D¹⟧ → ℕ splits cases.
> - **J3 (step 4).** "Nonempty" and "all 1 above N" are `inv` marks on canonical cells, and min is primitive recursion into a fixed object, not an equality.
> - **J4 (§0).** ℕ-coproducts are not a finite graph. Instead of "the same proof": a cell over a groupoid parameter lies over one n, so H_k at the generic fibre suffices.
> - Remarks: the coequaliser of 1 and T is the telescope because N is discrete; step 5 uses FULL's transport-stable sub-fibration.

## 0. Statement

Write H_k(h) for "h sends every cell at a level ≥ k to an invertible cell". ABS(m) means: every object Y has core_m(Y) → Y, which passes H_m and through which every map passing H_m factors, essentially uniquely. ABS(1) is Core, Sub(Y; ; inv).

**Theorem.** Let k ≥ 2 and assume ABS(k − 1). Let S be the pseudo colimit of a diagram over a finite graph (objects and pseudo arrows), and let h : S → Z. If h passes H_k on every piece, then h passes H_k.

The pseudo pushouts, the coproducts over ℕ and the pseudo coequaliser that build the stages of the k-core term are all of this kind. Coproducts over ℕ are the pseudo colimit of the discrete diagram over ℕ, which is covered by the same proof with ℕ as index.

**The induction on k.**

    ABS(1) = Core;    ABS(k − 1) ⟹ closure at k;    closure at k + the comparisons at k ⟹ ABS(k).

- Closure at k uses core_{k−1} of one object over a groupoid. It does not use core_k, or closure at k.
- k is an external numeral, so each ABS(k) is a finite term containing the terms below it. No induction on k inside the kernel is used.
- The third arrow, the comparisons, is open for every k ≥ 2 (`groupoid-core.md` §1.23). So unconditionally, closure is known at k = 2, and at k = 3 once the 2-core has its lifting rule.
- With SUB's tail profile in the kernel, closure is immediate at every k: each leg factors through Sub(Z; [], …, []; inv), and (SUB-cons) lifts the comparison cells. This note matters only for getting the k-cores without SUB's tail.

## 1. Inputs

| Input | Where |
|---|---|
| (K1), the hom-wise test, with (GLB-Σ) at SUB-uni's tail premise | `k-core-closure.md` §3; globe-tests check W3 |
| (G-abs) | spec ch. 6 §6.10 |
| DJ_L, DJ-uni_L for a general map | derived, sketch (`universe-classifiers-higher.md` §2.3) |
| DESC at v = +: DESC₀, DESC₁, (DESC-univ), (DESC-cc), (Det) | spec §9.2; `truncation-from-homs.md` Prop. 2′ |
| (LOC-fib), including its version at a finite graph of preserving maps | spec §9.2 |
| FULL, with (FULL-lift) | spec |
| ℕ, ℕ-recursion into fixed objects, cotensors by the discrete ℕ | spec |
| ABS(k − 1) | hypothesis |

DESC at v = − is not used.

## 2. The reduction to one sub-fibration

Fix h : S → Z passing H_k on the pieces. By (K1), it is enough to show, for every groupoid U and every s : U → S, that the preserving map

    ĥ : L_S(s) → Λ := h*L_Z(h s),    (u, φ) ↦ (u, h φ)

passes H_{k−1} on the fibres over the points of S. (K1) asks for the fibres at a second map s′ : U → S. They are given at the points of U, and (G-abs), with G := U, assembles them.

Put m := k − 1. For each piece A with leg h_A, write Λ_A := Λ|_A = h_A*L_Z(h s).

**Lemma (REL′).** For each piece A there is a cocartesian fibration K_A over A with a preserving map K_A → Λ_A. Its fibre at every groupoid point a is core_m(Λ_a) → Λ_a. Along each arrow C → A of the diagram, K_C ≃ K_A|_C compatibly. *Proof:* §3.

**From (REL′) to the theorem.**
1. *Gluing.* The colimit is pseudo, so DESC₀ glues the K_A along the equivalences K_C ≃ K_A|_C to a cocartesian fibration K over S. DESC₁ glues the maps K_A → Λ_A to K → Λ. DESC₁ has no cocartesian premise at a pseudo colimit, and (DESC-cc) makes the glued map preserving.
2. *The fibres over all of S (with the PR 2141 fix).* The map K_x → core_m(Λ_x) cannot be written at a generic x, since that K_x passes H_m is what is being proved. Use instead the pullback P_x := K_x ×_{Λ_x} core_m(Λ_x), which always exists, and
   
       F := Full(S; x. (P_x → K_x) inv, (P_x → core_m(Λ_x)) inv).
   
   Each piece maps into F, by (REL′). The comparison cells along the arrows of the diagram lift by (FULL-lift). The colimit gives a section of F → S, so F = S. Hence at every point x of S, K_x ≃ core_m(Λ_x) over Λ_x.
3. *Encoding.* The identity of h s gives a point of Λ over s at each point of U. It lies in core_m, so it lifts to K. (G-abs) turns this into a map U → K over s. DJ_L gives a preserving map L_S(s) → K. Its composite with K → Λ fixes the identity at s, so it is ĥ, by DJ-uni_L.
4. So ĥ factors, fibre by fibre, through core_m(Λ_x), which passes H_m. Hence ĥ passes H_{k−1} on fibres, and h passes H_k by (K1). ∎

## 3. Proof of (REL′): the tuple quotient

Fix a piece A, and write G, Λ for the objects over A.

**Step 1: cores over the points.** Let K° := core_m(Λ ×_A Core(A)), by ABS(m). Core(A) is a groupoid, so a cell of the total at a level ≥ m is invertible exactly when its vertical part is. So this absolute core is also the fibrewise one: K°_a = core_m(Λ_a). A map a : U → A with U grpd_1 factors through Core(A), so this holds at points with parameters too.

**Step 2: the free fibration.** Let G := L_A(K° → A). DJ_L gives its whole (CF-hom) tower, and a preserving map G → Λ, (φ, f) ↦ φ ; h f. Its fibre at a′ is the total, over K°, of Hom_A(a, a′).
- *G_{a′} → Λ_{a′} passes H_m.* A cell of G_{a′} at a level j ≥ m has a part in K°, inverted because K° is a core. Its other part is a cell of A at level j + 1 ≥ k, inverted because h_A passes H_k. Composition is a map out of a product over the groupoid Core(A), so the image is a composite of invertible cells. This is about fibres only, so no lift in the (CF-hom) tower is used.
- So over a groupoid point a, G_a → Λ_a factors through M := core_m(Λ_a). The map M = K°_a → G_a, φ ↦ (φ, 1_a), is a section s of G_a → M. Since M → Λ_a is monic, the composite M → G_a → M is ≅ 1.

**Step 3: the cylinder, by descent** (tuple check §2(a)). Let Cyl be the cocartesian fibration over A × ⟦D¹⟧ that DESC₀ glues from G over A × {0}, Λ over A × {1}, and the transition G → Λ along the lax arrow. Its restrictions to 0 and 1 are G and Λ by the rule itself, so no disjointness of the ends is needed. (DESC-univ) identifies its total with the pushout of G × ⟦D¹⟧ and Λ along G, so Cyl is in Fib(A). An arrow of Cyl from x over 0 to the end 1 is an arrow g x → λ of Λ. Over a constant λ it is unique, and there are no arrows from 1 to 0.

**Step 4: partial tuples.** Let Č be the object of triples (N, λ, σ) such that:
- N : ℕ and λ is a point of Λ;
- σ : ℕ → Cyl lies over the constant λ;
- S := {i : σ(i) lies over 0} is nonempty, and i < N for every i ∈ S.

As a term: S is σ followed by the projection Cyl → ⟦D¹⟧. For each N it is a point of the finite cube [Fin_N, ⟦D¹⟧]. "Nonempty" says that its join, a map to ⟦D¹⟧ defined by ℕ-recursion into a fixed object, is the end 0. "i < N on S" says that σ restricted to the indices ≥ N lies over 1. These are conditions on points, so FULL forms Č with all cells between such points.

**Step 5: Č is a fibration over A** (tuple check §2(b)). No induction on the dimension of the (CF-hom) clauses is needed.
- ℕ\(–), the cotensor by the discrete ℕ, preserves limits and commutes with the marked cotensor [⟦D¹⟧, –]^♮. It takes homs to homs.
- So it takes each clause of Cyl's fibration structure, in every dimension, to the same clause for ℕ\Cyl over ℕ\A.
- Base change along the constant map A → ℕ\A, and the FULL of step 4, finish. All pullbacks are of preserving maps.
- Č → Λ is preserving.

**Step 6: one localisation** (tuple check §2(c)). Let W be the family of arrows of Č that forget entries. As a term: take a tuple σ and an arrow S → S′ of [ℕ, ⟦D¹⟧] that forgets entries and leaves a nonempty set. Its arrow in Č is the cocartesian lift over ⟦D¹⟧ in each coordinate. Such a lift is an identity where S does not change. This is a limit, not a choice. The arrows of W have constant λ, so they are vertical over Λ, and hence over A. Transport along A acts on each entry and on λ, and keeps S, so it takes W to W. (LOC-fib) gives L := Loc_W Č in Fib(A), with a preserving map to Λ.

**Step 7: one coequaliser.** The shift T(N, λ, σ) := (N + 1, λ, σ) is preserving and commutes with W. Let K_A be the coequaliser of 1 and T on L, in Fib(A) over Λ. By (LOC-fib) at a finite graph of preserving maps, it is a cocartesian fibration computed on totals, and its formation commutes with restriction to a point.

**Step 8: the fibre is M.** Fix a groupoid point a.
- *Č_a → Λ_a factors through M.* The proof picks, along a cell of Č_a, an entry present at the end of the cell. It is the least element of the end set, a nonempty finite subset of ℕ, found by ℕ-recursion. For a cell with a groupoid parameter U the choice is a map U → ℕ, which is enough because M is tested on such cells. Arrows only forget entries, so that entry is present at the start too. So the cell has a coordinate in G_a over the same cell of Λ_a, and by step 2 its image is in M. ABS(m) at W := Č_a gives the map Č_a → M.
- *One shift contracts.* Let e add the entry s(λ) at the free place N:

      T  ⟸  e  ⟹  c,     c(N, λ, σ) := (N + 1, λ, the single entry s(λ) at place N).

  e exists because λ lies in M, so s(λ) is defined, naturally in the tuple. Place N is free because i < N on S. Both arrows only forget entries and leave a nonempty tuple, so both are in W. They are natural and pseudo, since N is discrete and the place is new. So T ≅ c on L_a.
- *c factors through ℕ × M,* after the projection L_a → ℕ × M. That projection exists since W has constant λ.
- So the sequence of shifts on L_a interleaves, with offset 1, with the constant sequence at M (`low-cores-higher-cuts.md` §1). Its colimit is M.

**Step 9: along the arrows of the diagram.** K°_C → K°_A|_C gives a preserving map L_C(K°_C) → G|_C over Λ_C. The constructions of steps 3–7 are natural in preserving maps, so this gives K_C → K_A|_C. At groupoid points both sides are core_m(Λ_c). So it is an equivalence by (Det). ∎

*At m = 1* this gives the marked comma K_A = h s ↓^♮ h_A of the k = 2 argument, up to equivalence. That argument is the direct proof at k = 2: the marked comma is a limit, so no quotient is needed.

## 4. Tests

1. **All pieces a point**, A = B = C = ⊤. Then G = K° = M and G → Λ is monic. The part of L of length N ≥ 1 is M times the classifying space of the nonempty subsets of N, a simplex. So every length gives M, with no loops. The word quotient of `k-core-closure.md` had 362 independent loops here.
2. **Several points with one image**, M = ⊤ and G_a = q points. The part of length N is the N-fold join of q points, with reduced homology over F₂ only in degree N − 1, of rank (q − 1)^N (script of the tuple check, for q ≤ 3 and N ≤ 4). So one localisation at a fixed length does add loops: at q = 2, N = 2 it is a circle. The span T ⟸ e ⟹ c makes the shift null in every dimension, so the coequaliser removes them.
3. **The walking triangle**, A the walking 2-cell α : f ⇒ g : s → t, Λ with fibre x over s and a → b over t, α carried to u : a → b.
   - At m = 2 the fibres are 1-categories, so M is the whole fibre, and K = Λ, with α acting by u. **u is not inverted**, as item 7 requires.
   - At m = 1 the hypothesis on h_A fails: G_t → Λ_t sends f → g to u and does not pass H₁. So the construction does not apply.
   - So the construction does not force a distinguished edge onto an undistinguished one. The localisation inverts only arrows with constant λ.
4. **The k = 2 tests of PR 2141 §2**, which go through the marked comma: the composable pair and D² ⊔_{∂D²} D². If h α were not invertible, K_A would not be a fibration, because transport along α would leave it. So the hypothesis is used exactly where it should be.

## 5. What to look at hardest

1. Step 5: that finite limits and the discrete cotensor by ℕ carry the whole (CF-hom) tower of preserving maps.
2. Step 8: the least-element choice as a map U → ℕ, and that the M-test needs only cells with groupoid parameters.
3. Step 2 of §2: the two-condition FULL, and that the comparison cells lift by (FULL-lift) at a pseudo colimit over a graph, not only at a pushout.

## 6. Owners

- This note and the k-cores: "Get the groupoid core by comprehension" (S64(c⁗)(ix)).
- The comparisons for the k-core term, the remaining gap, which is (EF) at the diagonal (`groupoid-core.md` §1.23): same owner, and the request `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`, held.
- An independent check of this assembled write-up: to be arranged.
