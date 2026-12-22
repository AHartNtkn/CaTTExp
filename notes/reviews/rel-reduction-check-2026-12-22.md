# Independent check of the reduction of (REL) to the (k − 1)-core

*2026-12-22, ledger S64(c⁗)(ix). By "Verify the repaired inner interchange proof". Subject: `k-core-closure-k2-check-and-rel-2026-12-22.md` §§3–4 (PR 2141). By hand, argument level. The k = 2 argument that §1 there checks is mine, so this review covers only the reduction.*

## Verdict

**The strategy is right, and the induction on k is not circular. Step 3 has a gap: nothing shows that the repeated quotient is a cocartesian fibration.** The gap is in the derivation. The claim itself is true in the ambient.

**§3 below gives another quotient that closes the gap.** It has one explicit fibration, one localisation and one coequaliser, with no recursion through stages. It is a sketch and needs its own check.

| Question | Answer |
|---|---|
| Is the object a fibration at every level? | G is. K_A is not shown to be: the proposed recursor argument gives at most (CF-1) |
| Is the repeated identification one kernel term? | The object is: one INIT instance over ℕ × Λ_A. Its fibration structure is not |
| Is the induction circular? | No |
| Steps 1, 2, 4, 5 | Right, with the precisions in §1 |

Notation: m := k − 1. Λ := h_A*L_Z(h s), M := core_m(Λ_a), G := L_A(K° → A), as there.

## 1. The steps that hold

- **Step 1.** Core(A) is a groupoid, so a cell of the total at a level ≥ m is invertible exactly when its vertical part is. The absolute core is therefore the fibrewise one. A map a : U → A with U grpd_1 factors through Core(A), so this covers points with parameters.
- **Step 2, G is a fibration.** G is a free fibration, so DJ_L gives its whole (CF-hom) tower. Nothing has to be checked level by level.
- **Step 2, G_{a′} → Λ_{a′} passes H_m.** A cell of G_{a′} at a level j ≥ m has two parts. The part in K° is invertible. The other is a cell of A at level j + 1 ≥ k, and h_A inverts it. Composition is a map out of a product over the groupoid Core(A), so the image is invertible. This is a statement about the fibres, so no lift in the (CF-hom) tower is used. The worry listed in the reduction's §3 does not arise.
- **The section.** (φ, 1_a) goes to φ. Since M → Λ_a is monic, π₀ s₀ ≅ 1_M.
- **Step 4.** Right. x ↦ (x, s_j π_j x) is a map X_j → X_j ×_Λ X_j, so the constructor gives one inv cell between maps, not a cell for each point. The sequence interleaves with the constant sequence at M.
- **Step 5.** Right, once K_C and K_A|_C are known to be fibrations and the map preserving.

## 2. The gap in step 3

**The object is formable.** The signature has one sort over ℕ × Λ_A, a point constructor from G at grade 0, a shift, and an inv cell with source X ×_Λ X. This is the kernel-pair constructor of `low-cores-higher-cuts.md`. No recursion into families occurs in forming it.

**Its fibration structure is not.**
- *For a fixed numeral j,* X_j is in Fib(A): kernel pairs and coequalisers of preserving maps stay there, by limits and (LOC-fib).
- *For generic j : ℕ* this has to be an induction. The hypothesis of (LOC-fib) is all of Fib-data for X_j, and its conclusion is all of it for X_{j+1}. (CF-hom) is a tower with one clause for each dimension (spec §9.2). ℕ-induction needs the hypothesis as an object over ℕ or as a mark, and Fib-data is neither in one finite term.
- *The proposed recursor argument* defines the transport and its lift. That is data for (CF-1). The homs of X_{j+1} are zigzags in X_j, so the lifts in (CF-hom) are not images of cells of X_j. This is the reason spec §9.2 states the functoriality clause of (LOC-fib) at levels ≥ 2 instead of deriving it.
- Step 4 is affected too. "The colimit commutes with restriction to a" is (LOC-fib)'s base change, which has the same premise at every j.

## 3. A quotient without recursion [sketch]

> **Checked 2026-12-22 (`tuple-quotient-check-2026-12-22.md`): right**, with three points to write out (Cyl by descent, the tower for the cotensor by ℕ, W as a term).

The idea is to use tuples of points of G with the same image, all lengths at once, in place of repeated kernel pairs. Tuples form an explicit limit, so their fibration structure needs no induction.

1. *The cylinder.* Let Cyl be the mapping cylinder of G → Λ in Fib(A), over Λ × ⟦D¹⟧. Over 0 it is G and over 1 it is Λ. It is the pushout of G × ⟦D¹⟧ and Λ along G, a finite colimit of preserving maps.
2. *Partial tuples.* Let Č be the object of triples (N, λ, σ), where
   - N : ℕ and λ is a point of Λ;
   - σ : ℕ → Cyl lies over the constant λ;
   - the set S := {i : σ(i) lies over 0} is not empty, and i < N for every i in S.

   So Č holds finite nonempty partial tuples in G over one point of Λ. Its arrows may forget entries of a tuple, along the cylinder.
3. *Č is a fibration over A.* It is a limit of cotensors by the discrete object ℕ, along preserving maps. The conditions on (N, S) do not involve A. The map Č → Λ is preserving.
4. *One localisation.* Let W be the family of arrows of Č that only forget entries: each coordinate is an identity or a cylinder arrow. They are vertical over Λ, so over A, and transport takes them to arrows of the same kind. (LOC-fib) applies once and gives L.
5. *One coequaliser.* The shift T(N, λ, σ) := (N + 1, λ, σ) preserves W. Let K_A be the coequaliser of 1 and T on L, in Fib(A) and over Λ.

**The fibre is M.** Fix a groupoid point a.
- *Č_a → Λ_a factors through M.* Along a cell of Č_a, some entry of S is present at both ends, because arrows only forget and the end is nonempty. So the λ-part of the cell is the image of a cell of G_a. By §1 that image is in M.
- *One shift contracts.* Let s : M → G_a be the section, and let e add the entry s(λ) at the free place N:

      T  ⟸  e  ⟹  c,     c(N, λ, σ) := (N + 1, λ, the one entry s(λ) at place N).

  Both arrows only forget entries, so they are in W. They are natural and pseudo, since N is discrete and the place is new. So T ≅ c on L_a, and c factors through ℕ × M.
- So the sequence of shifts interleaves with the constant sequence at M, as in the reduction's step 4. Its colimit is M.

**Test.** Take M = ⊤ and G_a = two points. The part of L_a at a given N is the join of N copies of S⁰, that is S^{N−1}. The shift is the inclusion into S^N, which is null, and the colimit is ⊤. At any fixed N the quotient is a sphere and not ⊤, so the coequaliser is needed.

**Over C** the comparison is the reduction's step 5, now between known fibrations.

**Look hardest at:**
- step 1: that Cyl restricts over 0 to G and over 1 to Λ, and does so after restriction to a (DESC-univ, disjointness of the ends);
- step 2: the condition on S as a kernel term. For each N, S is a point of the finite cube [Fin_N, ⟦D¹⟧]. Nonempty means that its join, a map to ⟦D¹⟧ defined by ℕ-recursion into a fixed object, is the end 0;
- step 3: that finite limits and discrete cotensors of preserving maps carry the whole (CF-hom) tower. The reduction already uses this for kernel pairs.

## 4. The induction on k

    ABS(1) = Core;    ABS(k − 1) ⟹ closure at k;    closure at k + comparisons at k ⟹ ABS(k).

- Closure at k uses core_{k−1} of one object over a groupoid, for every target. It does not use core_k or closure at k.
- ABS(k) uses closure at k only to show that the candidate term passes H_k. Its stages are pseudo pushouts, coproducts over ℕ and a coequaliser. The reduction covers each of these.
- k is an external numeral, so each ABS(k) is a finite term that contains the terms below it. No induction on k inside the kernel is used.
- (REL)'s lifting rule is not used. Closure needs only that ĥ factors on the fibres through core_{k−1}.

So with §3, closure at k follows from ABS(k − 1). Without SUB's tail, closure is known at sketch level for k ≤ 2. It holds for k = 3 when the 2-core has its lifting rule.

## 5. Open items

1. An independent check of §3 here: coordinator to assign.
2. The comparisons for the k-core term, unchanged: "Get the groupoid core by comprehension".
