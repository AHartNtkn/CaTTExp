# Independent check of the heads r6 response

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S66(c). Subject: `conjectures/answered/semistrict-surface-heads-r6-analysis-2026-12-22.md` ("analysis") and `-followup-2026-12-22.md` ("follow-up"), against the prompt `semistrict-surface-heads-r6-2026-12-22.md`. Argument level: every step below was followed on paper, and nothing here is formalized. The response's own checks were rerun: `.ktt` files 11 of 11 and 21 of 21, the braid file 33 of 33, `check.py` and `diagonal-braid-model.py` pass. They test typing, the unit words and the small models, not the homotopy arguments.*

## 1. Verdicts

| Claim | Verdict |
|---|---|
| Follow-up §§1–2: e_r : HD → UV_rD and e_∞ are weak equivalences for every finite pure computad D | **correct relative to its inputs** (§2 lists them). I found no gap in the relative steps, which are new |
| Follow-up §3.1: decorated comparisons are contractible, relative to a boundary, and stable under raw substitution | **correct**, given §§1–2 |
| Follow-up §5.3: the exact test, and the case that closes | **correct**, but the closing case has a hypothesis that monad-like computads are not known to satisfy (§4) |
| Use of these in `conservativity-reduction.md` §8 for (I2) | **the citation has to change and the claim has to be narrowed** (§4). For A, U, D₀ insertions the result holds and follows from §3.1 alone |
| Q3, criterion A | correct, but most of the difficulty is in its hypotheses |
| Q3, class B | correct for inhabitation. Contains no former of 𝒦 |
| Q1, second example (analysis §5) | **a valid counterexample**. One wording doubt, removed by a small change (§6) |
| Q1, first example (§§1–3) | separation correct. Whether it satisfies (b) depends on how (b) treats object symbols (§6) |
| What refutes Q1 | the prompt's wording allows a guard that tests literal equality. Q1 with that excluded is open |

## 2. The weak equivalence: inputs, and which of them we have

> **2026-12-22, later.** The D₀ rows below relied on `whisker-distribution-check` §§3–4, whose contractibility step failed a second reading. The replacement is `../whisker-distribution-resolution.md`, since rechecked (`whisker-distribution-resolution-recheck-2026-12-22.md`). For A and U alone nothing changes.

"Paper, checked" means that a project note proves it at argument level and another thread has read it. **None of the inputs is formalized.**

| Input | Where it is proved | Status |
|---|---|---|
| Raw model structure on variable-form algebras: every object fibrant, trivial fibrations detected by globe lifting, two-out-of-six | `raw-homotopy-variable-form.md` | paper, checked. Rests on fullness (`lax-sc-completeness.md`, Theorem 1), which is proved on paper from cited literature and one argued lemma |
| Left properness | unit-condition r6, with the remark in AU §8 for the variable rule | researcher's proof. Its three hypotheses were checked for the variable rule, and the proof was not re-derived |
| Functorial right frames, and the comparison of the two mapping complexes | unit-condition r5 and AU §5 | paper, checked in the restated form of AU §5 |
| H(P) → V_r(P) → 𝔉(P) are weak equivalences for finite **globular** P | AU §2. For D₀, `whisker-distribution-check` §2 | paper, checked |
| The rank operad, and the equivalence K(L) → O(L) | AU §§3–4 for A, U. For D₀, `whisker-distribution-check` §3 (chain resolution) | paper. A, U checked. The D₀ resolution is at construction level, and its equivalence was supplied by the check itself, so nobody has read that part since |
| Charts, path instructions, cylinder lifts | AU §5. For D₀, `whisker-distribution-check` §4 (metric trees with level lines) | the same. The convention 1_{h·a} for an action on a constant is the one used in the follow-up |
| Quillen equivalence along an equivalence of coloured operads | Berger–Moerdijk, math/0512576 | published. Applies because the operads are symmetrizations of nonsymmetric ones |
| Right properness and left properness of simplicial presheaves, homotopy limits by matching fibrations | standard | published |

So the least-checked input is the D₀ resolution. For A and U alone every project input has been read by a second thread, and the claim for {A, U} does not use the D₀ row.

## 3. What was followed in §§1–3.1

- **§1.2.** Let l and q be the two legs, and let s = q b. From e_{r−1} a weak equivalence, l i = e_{r−1} and freeness give j with j e_r = q i a weak equivalence. The maps a i and b e_r have the same left image e_r, so they are joined by a path over that constant assignment. Its projection extends over V_rD because the 1-simplices of N_B form a V_r-algebra. This joins g j to s. As s is a weak equivalence, so is g j, and two-out-of-six applies to e_r, j, g. The path is lifted one declaration at a time against a sphere path that is already evaluated, so compound attachments cause no difficulty. Cofibrancy of V_rD is never used.
- **§1.1, the common lower data.** V_{r−1}D and V_rD agree in degrees below r, because an equation of rank r identifies r-cells only, and a head of lower degree has no argument of degree r. So one operad serves both ends.
- **§2.2.** Replacing 𝔉(P) by UV_r(P) is legitimate by AU §2 for V_r and two-out-of-three. It gives every B-tuple a strict point, natural for V_r-substitutions. That is what makes the later prescriptions possible.
- **§2.3.** The added strip I × Δ¹ meets the terminal copy in I × {1}, so (3) is a trivial cofibration. The prescriptions agree on subdivisions, grafts, units and constants, because the strict point of a substituted tuple is the substituted strict point.
- **§2.4.** B_r is free over O(L) on the rank-r declarations of D. This is the only place where freeness of D is used, and it holds for arbitrary attaching terms, since these lie in L. The points go through C′ and are restored by the pushout of §2.1. That step needs D_{C′} → D_{RC} to be an equivalence. It is, because C′ maps to a discrete algebra by a trivial fibration.
- **§2.5.** The operations are lifted at the target first and relatively at the source. Only heads of degree at most r satisfy equations, so the choices for higher heads are free and s respects them by the prescription on points. The span is under the points, so b is a raw homomorphism.
- **Union.** An inhabitant, with the finite proofs that its faces agree, lives at a finite stage, and the witness is carried forward.
- **§3.1.** (4) is a weak equivalence of Kan complexes, over a fixed boundary too. A raw substitution HD → HE extends to V_∞ strictly, so tuple, path and joins move together. For a substitution into a term algebra with heads, the raw joins are formed over the pure D and then substituted. The decoration does not survive that step, and it is not needed there.
- **Joins as cells.** A path between parallel raw cells with fixed boundary is a coinductively invertible raw cell. By analysis §6.2 it has finite evidence over a finite unmarked computad. I followed the size bound (m > |t| implies t `inv`) and the descent, and both are correct.

**A corollary worth recording.** Let J ⊇ I be finite pure computads, with a raw assignment of I in HD. If it extends to J in V_∞D, it extends to J in HD. Proof: (4) is surjective on components, and the fibration property fixes the boundary. So pure conservativity holds for whole telescopes, not only for one type at a time.

## 4. (I2): §5.3 is the wrong tool, and §3.1 is enough for A, U, D₀ insertions

`conservativity-reduction.md` §8 joins two insertions over one generic computad G, the hole's with μ, δ and η as generators, by "§5.3's case that closes". That case assumes that **HG → U𝔉(G) is a weak equivalence**. It is known for finite globular sets, pasting arities and the homwise Steiner class. It is not known for a G with μ : t ; t ⇒ t and η : 1 ⇒ t, and for scalars it is false (the braid ℓ). So §8's argument does not go through as cited.

It can be repaired without that hypothesis.

**Proposition.** Assume e_∞ : HG → UV_∞G is a weak equivalence. Let c₁, c₂ : u ⇝ v be raw cells of HG built by whiskering and composing coherences coh_{Δ, w → w′}[σ] whose two faces w, w′ are equal in V_∞(Δ), that is, by A, U, D₀ and the identity prescription. Then c₁ and c₂ are joined by an invertible cell of HG, the joins of joins exist in every dimension, and all of this may be pushed along any raw substitution out of G.

*Proof.* In V_∞ such a coherence is the identity on the common face. A whiskering or composite of identities is an identity, by U, D₀ and 1_a ∗ 1_b = 1_{a ∗ b}. So c₁ and c₂ have the same value 1_{e(u)} in V_∞G. Both are vertices, with constant decoration, of the fibre of (4) for the pair (sphere, disk) over the boundary (u, v) and that value. The fibre is contractible. ∎

No common pasting presentation, no condition on 𝔉(G) and no Lemma CR is used. The same argument with moving faces covers (I2′): if t and t′ have elaborations of equal value in V_∞G, they are joined by a cylinder with constant decoration.

**What it does not cover.** Both exclusions are real, since the filler makes such cells (`surface-producers.md`, the filler: "same strict normal form", and RC).
- *Interchange inside a hom.* The filler also fills p ; q-type exchanges (the control item of vignette 32). Their two faces differ in V_∞, so the inserted cell is not an identity there. Two such insertions are joined when they are instances over one pasting context (Lemma CR and the coherence rule). In general they need not have the same value, and ℓ is the case where they do not.
- *Operation-case fills (RC),* which are directed. They have no constant decoration.
- *Coherences between a word and an unbiased or unary composite head,* such as d(g) → g. V_∞ leaves these heads free, so the faces differ. Treat the head as a generator or use Lemma CR.

So §8's sentence "every cell the filler inserts … carries such a decoration" should read "every cell inserted for an A, U or D₀ step".

**§5.3 itself.** Its test is stated correctly. If two lifts are compared through paths p and q in W with the same ends, contractibility of (4) needs p ≃ q relative to the ends, and equality of the ends does not give it. For A, U, D₀ insertions both paths are constant, so the test is met, which is the proposition above. For Q2 it is not met in general, as the response says.

## 5. Q3

**Criterion A.** The proof is right: carry the assignment along the spans, interpret the surface derivation at the far end, lift back at the raw goal's own boundary. Condition 2 (interpret every guarded rule, binders included, at all interpreted inputs) and condition 3 (the raw goal has compatible values in the middle) contain the difficulty. For 𝒦 neither is known. It is a useful statement of what must be shown, not a reduction of Q2.

**Class B.** The proof by P_D holds. Object terms are literal, hom classes are ordered by raw 2-cells, and a true guard has raw witnesses at any representatives because each witness is chosen separately. In degree 2 the inequality gives a raw cell at the written faces, and from degree 3 the fillers do. Two remarks:
- It proves conservativity of inhabitation. It says nothing about reflecting a mark judgment.
- It requires a marked filler for all parallel cells of dimension at least 2. No signature containing 𝒦's formers at all dimensions is in the class.

The repaired lifting rule at the end of analysis §5 is covered by the same proof, including its mark clause, because of the reverse option in the guard.

## 6. Q1 against (a)–(e) as written

**Second example (analysis §5).** I checked the separation (raw types are unique, so no raw s has both types), the 2-category at all assignments of the parameters, the marks, and the failure in dimension 2. All hold. (b) and (e) hold because every choice has dimension at least 2 and every later boundary has a filler. (c) and (d) hold by inspection.

*One doubt about (a).* The prompt puts the admissible class on the cells u, u′, and the example puts it on θ. Its guard depends only on p, q and R, but it mentions the pair and not each cell. The following variant removes the doubt.
- Call a map u : W → X *admissible for R* if there is a map X → W, or if one s has both types s : u;R ⇒ u;R and s : (u;R);1_Y ⇒ u;R.
- For admissible u, u′ and **every** θ : u;R ⇒ u′;R, give v : u ⇒ u′ with its comparison, and accept all inputs in higher dimensions, as in the response.

In T_≈ every map is admissible, so p ⇒ q is inhabited over the same context. In T the second disjunct never holds. In the same 2-category, a map X → W together with u : W → X forces W = X, whose hom is trivial, so the lift is an identity. The class contains every `inv` cell between admissible ends, because nothing is excluded above dimension 1. It is invariant under invertible changes of u, R and the objects. So Q1 fails in dimension 2 on the strictest reading.

**First example.** The separation in the poset 0 < 1 is right. (b) is less clear. The object B with 1_B satisfies all the rules given for A with !_A, and A and B are not equivalent in T. If (b) covers objects given by a rule, the example violates it. The response reads (b) as covering cells only, as the prompt does for the generic head of its item 3. The second example has no formation rule, so Q1's failure does not depend on this.

**What was refuted.** With unique raw types, "there is one s with s : a ⇒ a and s : c ⇒ a" holds in T exactly when a and c are the same expression. So the guard is a test of literal equality, written without mentioning syntax. The prompt excluded such tests only for binders. This is a loophole in the wording, not a new obstruction. The response itself shows that closing the guard under ≈ makes its signature conservative.

**The condition to add.** (f) *The premises of every rule, hidden witnesses included, form a telescope: each entry is declared once, at one type, and a mark premise is about one entry or term at that type.* 𝒦 satisfies it, by SID's reading in `conservativity-reduction.md` §8. For pure witnesses the corollary in §3 shows that such guards cause no loss, given the weak equivalence. Q1 with (f) is open, and so is Q2.

## 7. Open items

| Item | Owner |
|---|---|
| §8 of `conservativity-reduction.md`: replace the use of §5.3 by the proposition of §4, and narrow it to A, U, D₀ steps | "Settle what the surface may identify" (a box is in place) |
| (I2) for interchange and RC insertions | same thread |
| A second reading of the D₀ resolution (`whisker-distribution-check` §§3–4), now the least-checked input of the weak equivalence | needs a thread other than this one, which wrote it. Requested from the coordinator |
| If Q1 is asked again, add (f) | same thread as the first row |
