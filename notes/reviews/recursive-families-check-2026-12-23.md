# Check of `recursive-families-and-sequential-colimits.md`

*2026-12-23, ledger S108. "Check the strict inner interchange proof", at the coordinator's request. By hand, argument level, of the version on main after PR 3463 (with Lemma F and the corrected Proposition 3). I wrote none of it.*

## 0. Verdict

**Everything holds:** Theorems 1, 2 and 5, Propositions 3 and 4, Lemma F, the swap lemma and Corollary 6. The signature of U is first. Two steps are shorter than they should be, and I have written them out.

| | Where | What | Status |
|---|---|---|---|
| Q-1 | Thm 5, step 3 | "by recursion on k": the maps T_{m,k} → Z have a source that depends on k, so this is induction in a family of function objects | written in |
| Q-2 | "drop the stages before m", used in Thm 5 and Cor. 6 | m varies with the point, so the swap lemma has to be used by induction on m | written in |
| Q-3 | §0, Thm 1 | the equivalence needs no descent; uniqueness needs U≡ for the examples of Φ given | table corrected |

## 1. Theorem 1

*Step 2.* Φ(U) lies over S₀(T) and by con over T. The structure Φ(a) lies over con, as it should. r is a morphism, so a ; r ≡ Φ(r) ; Φ(a). a is a morphism, since both ways around its square are Φ(a) ; a. All maps are over T, and that is where Φ acts on maps. So this is Lambek's argument for a family. It does not use that T is a groupoid.

*Step 3* uses it, for the locus. With a_U ; r ≡ Φ(r) ; a_F and both a's equivalences, r is an equivalence over con(z) if Φ(r) is one over z. The section S₀(G) → G over con and induction give G ≃ T.

## 2. Rose trees

*The signature is first.* Both targets are X. The sources L × L and L × X × L are covariant. The term p x in the ends of e uses the structure map of the sort, which counts as an entry. The base has the carrier Θ₀ with node(l ++ l′) and the cell given by associativity. Also Θ₀ itself needs only one sort: List(X) is an expression μΔ′ with X in its sources only, so node : List(X) → X is an entry.

*Φ(X)* is a pushout with X in its sources only, so it is covariant, and v, e are one map a. A cell between two maps out of L × X × L is a map out of (L × X × L) ⊗ I, so the glueing is the one in the text. It lies over L, since L is a set and associativity is a cell of type ≡.

*The count.* A cut of t :: ts is ([], t :: ts) or (t :: l₁, l′) with (l₁, l′) a cut of ts. A place is ([], x, ts) with x over t, or (t :: l₁, x, l′) with (l₁, x, l′) a place of ts. The cell of the first place goes from ([], t :: ts) to ([t], ts), which is the first cut of ts. The other cells match. No place lies over []. Correct.

*Lemma F* holds. A map to a groupoid is a fibration of both variances. The vertical arrows of W_K → W are pairs of an arrow of K and an identity of W, so they are invertible, and ⟦J¹⟧ ⊗ I ≃ I makes the square of an invertible arrow invertible. The proof uses of B only that it is a groupoid.

## 3. Sequences

*Proposition 3.* The input of (effective) at → on ℕ ⊗ I is E, suc*E and any map between them over ℕ, that is, a map s over suc. The two ends are glued to ℕ by equivalences. The total object is E with (ℕ ⊗ I) ×_ℕ E glued on along 1 and s. (K2′) with V := ℕ and P := E applies, and it is stated for the cells y ⊗ c of every dimension.

*Swap lemma.* The pairs (h, k) with h ≡ f ; k and k ≡ g ; h are the h with h ≡ f ; g ; h, and also the k with k ≡ g ; f ; k. A map h on A × ℕ with h ≡ suc ; h is a morphism of first structures ℕ → Fun(A, X), where the step on Fun(A, X) is 1. So it is given by h(0).

**Q-2.** For fixed m one uses the lemma m times. In Corollary 6 the number m depends on the point. Let E_{≥•} be the family over ℕ with the fibre E_{≥m} at m. The m for which colim E_{≥m} → Q is an equivalence form a locus in ℕ. It contains 0, and it is closed under suc by the lemma. So it is all of ℕ, and the statement holds for m as a variable.

## 4. Proposition 4

Q is the pseudo pushout of E ← E ⊔ E → E along (1, 1) and (1, s). E≡ gives two families over E that agree along 1 and along s, so one family F with F ≃ s*F. 2 is U≡. In 3, E → C × ℕ → C is a composite of fibrations, and s is a map of fibrations over C. The diagram has one object and one cell of type ≡, so Proposition B applies.

## 5. Theorem 5

*Step 2.* σ commutes with transport, since s(h) followed by s^{k+1} u is s(h followed by s^k u). Everything is done for all m at once, over E × ℕ, with the base C := E in Proposition 4.3. s*T_{m+1,k} is T_{m,k+1}, both with Hom(s^{m+k+1} x, s^{k+1} y) at y. Correct.

*Step 3, the order of the colimits.* Let T be the union of the T_{m,k}, Y ⊂ T the part k ≥ 1, i the inclusion and j : Y → T, (y, h) ↦ (s y, h). By 4.2 the total object of H is T/σ glued along the map H_m ≃ s*H_{m+1} → H_{m+1}. This glueing is indexed by H_•. By the swap lemma H_• is also Y/σ, and there the glued cell is i ≡ j. So a map out of the total object is a map φ on T with cells φ ≡ σ ; φ on T and i ; φ ≡ j ; φ on Y and one filler on Y. The filler makes sense, since σ commutes with i and with j: both ways send (y, h) to (s y, s h). This is symmetric in the two kinds of cells, so the colimits may be exchanged. The text says this in one sentence, and it is right.

**Q-1.** It remains that coeq(i, j) ≃ T_•. Let Z be any object. Let P → ℕ have the fibre Fun(T_{•,k}, Z) at k. It exists, since T → ℕ is a map to a groupoid and so a linear source. Composition with j is a map P_k → P_{k+1}. A map φ on T with i ; φ ≡ j ; φ is a section of P that commutes with these steps. By induction on ℕ there is exactly one for each value at k = 0, and that value is a map T_• → Z. With parameters in Z this is the universal property. The equivalence is (y, h) ↦ (s^k y, h).

On T_•, σ becomes σ ; j, and this is s. Correct.

*Step 4.* Maps of families over Q are maps over E that respect the equivalences (Proposition 4.1). H_m is glued from the T_{m,k}, so a map out of it preserves lifts iff its restrictions do. The restriction to T_{m,k} is (s^k)* of φ on T_{m+k}. Yoneda is used with the parameter ℕ. It is an equivalence of objects, so it also takes the cells φ ≡ s ; φ to the cells p_n ≡ p_{n+1}. Such a p is a map from coeq(1, suc) on ℕ, which is ⊤, to F over Q. So it is a point of F over ι x, and it is the value at u = 1_x. Correct.

*Step 5* is the uniqueness of the representing family.

## 6. Corollary 6

- *Groupoids.* A monic map with a section is an equivalence. Correct.
- *n = −1.* Correct with Q-2, since a map from E to "Q is contractible" needs m as a variable.
- *n = 0.* A map into Q × Q that is monic lifts the cells of type ≡ between maps that lift. So the map E × E → locus descends in one variable and then in the other. Correct. For x and y at different stages, move the earlier one forward: y ≡ s^k y in Q.
- *n ≥ 1.* The two loci are needed as written: the first contains the objects from E by Theorem 5 and the case n − 1, and so it is everything. The second then contains them too. "With every object from E" is a last structure over the groupoid Core(E).

## 7. Items

| Item | Owner |
|---|---|
| Q-1 to Q-3 | written in with this check |

Nothing else is open.
