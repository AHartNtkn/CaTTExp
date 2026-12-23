# Check of `kernel-soundness.md` §50: the kernel without SUB

*2026-12-22, ledger E31. By "Verify the repaired inner interchange proof", at the coordinator's request. Text: §50 as of PR 2338, read against the spec on main (chapters 3, 6 and 9 and the kernel sheet, PRs 2294, 2335, 2337, 2338). By hand, argument level. I wrote (EQ-pt) and its derivation of (INV-pt), so the rows for these two are not checked by an outsider here; their earlier check is `reviews/eq-pt-check-2026-12-22.md`.*

## Verdict

**The additions are sound and glue as §50 says, once two missing pieces are put back (F1, F2) and the SUB steps inside two older proofs are replaced (F6).** I found no rule that fails. (EQ-pt) holds in the marked gluing, including its syntactic part. **The conservativity column argues the wrong way (F3).** Canonicity gives the conclusion instead. Several lines are behind the spec on main (F5).

| Addition | Sound | Canonicity | Note |
|---|---|---|---|
| (EQ-pt) | yes | yes (§1) | F4: it does bind a variable |
| (INV-pt) from it | yes | yes, as a derivation | F1: row 48 cannot go completely |
| V_d, `linv_p` | yes | yes for terms; the row for V_d **as a target** is missing | F2, supplied in §2 |
| `grpd_k` datum | yes | yes (§3) | the INIT line must cover every k |
| (OBJ-k), entailments | yes | yes, as derivations | |
| (OBJ-gap), k ≥ 3 | yes | yes (§4) | says too little about ⊗ |
| (GRPD-intro), full and (GLB) form | yes | yes (§4) | |
| (GRPD-intro-rel) | yes | yes, by row 50 | F1 |
| Core_def, T_k | yes | yes, as derivations after unfolding | T_k's line is out of date |

## 1. (EQ-pt) in the marked gluing

The question was whether a map of the gluing that hits every groupoid point is an equivalence, *including its syntactic part*. A map of triples (S, X, s) is an equivalence when both parts are.

**The syntactic part does not come from points at all.** From premises that hold in the gluing one gets a syntactic derivation of both premises. So the rule itself applies in the syntax and gives v `inv`. So v is in the class D, and E_D makes D-cells equivalences. No statement "points detect equivalences in the syntax" is used, and none is available: E_D is not known to satisfy it for maps that are not already `inv`. So the rule must be in the kernel for this step, and a glued map that only happens to hit every point need not be an equivalence. That is no gap, since the gluing is only asked to follow derivations.

*In other contexts.* The premise at w is about a term in an extended context, which closed points of E_D do not detect. So the syntactic side of the premise has to be the term itself, translated to the shape in question, and not a choice made at closed points (`reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §2.4). The argument above has this form: it applies the rule to the translated derivation.

*Does putting v into D add something?* D changes nothing beyond what every evidenced `inv` does. v's inverse and cancellation cells are terms by (DES), and they are again in D.

**The displayed part.**
1. G preserves pullbacks and the lax cotensors by disks, and right maps are closed under these limits (row for limits, §47). So the displayed first premise is about [I, S_J] → (S_J × S_J) ×_{S_W × S_W} [I, S_W]. It is an equivalence by §39.6, whatever its evidence.
2. A glued point of W is a closed term w, a point x of S_W and a path s(x) ≅ [w].
   - *Every x arises.* s(x) is a point of GW = E_D(⊤, W). E_D is made from the syntax by making D-cells invertible, and these already have inverse terms. So every point of GW is joined to a closed term.
   - The displayed second premise at (w, x) gives y in S_J with v(y) ≅ x, since e is displayed as an equivalence.
3. So S_J → S_W is fully faithful and surjective on components in C. Both statements are now about genuine equivalences, so soundness in C applies.

*Where canonicity could have failed.* If some x lay over a point of GW that is no closed term, the premise would say nothing about x. That is excluded in step 2. Row 53 says this with a slip: "every point of X_W is joined to a closed term" should be "every point of GW".

**Diagrams.** For a shape J and a vertex k, the points of W(k) are the maps from the constant diagram ⊤ over k/J, because k is initial there.
- k/J is again a product of the allowed factors: for the span Λ it is Λ at the apex and a point at each end; an 𝔼 factor stays contractible.
- By naturality for end faces, the premises restrict to k/J. So step 2 applies at each vertex, and vertices detect equivalences of diagrams.

**F4.** §50 says that (EQ-pt) "is not a binder, so it adds no package". It binds w in the evidence. No package is needed for another reason: the conclusion is a property, and the paragraph above proves it at every J. Please replace the reason.

## 2. V_d and `linv_p`

*As terms.* V_d is FULL at the test (λ ∘ θ) `inv`. The displayed object is the full sub-object of [Dᵈ, S] on the points that pass, over G(V_d). The test is replete, so row 33 applies. ι is mono, so a datum (s_d, ε_d) is unique, and transport along D is transport of the terms.

**F2: V_d as a target has no row.** §50 drops row 23 and says that its limit clause "is now V_d". Row 26, which stays, also refers to §39.3, and that section is about the wide sub-object Sub(T; π). V_d(F) is a different kind of object: full, on the points of the lax cotensor [⟦Dᵈ⟧, F]. The spec allows it as a `lim` target (chapter 9 §9.3), so INIT and BREP need it. Here is §39.3 redone for it.

> **Displayed target.** Let T′(U) → G(TM) be the displayed target of T. Put V_d(T)′(U) := the full sub-object of [Dᵈ, T′(U)] ×_{G[Dᵈ, TM]} G(V_d(TM)) on the points whose d-cell in T′(U) is invertible.

1. *Right over G(V_d(TM)).* [Dᵈ, T′(U)] → [Dᵈ, G(TM)] is right, and so is its base change. A full sub-object of the source keeps the same cells of dimension ≥ 1 between its points. Rightness is a condition on such cells (reversal towers over equivalences), so it is inherited.
2. *Limits in the slice.* A d-cell of a conical limit is invertible exactly when its components are. [Dᵈ, –], base change and full sub-objects on such a test preserve these limits. The functor is accessible, since the test is an orthogonality condition. It does **not** preserve lax limits. The spec says so too, and A §3 takes only conical ones.
3. *Covariance.* V_d(f) := ⟨[⟦Dᵈ⟧, f] ∘ ι⟩ exists, because maps preserve invertible cells.
4. *Change of algebra.* Pullback along G(TM) → G(TM′) commutes with the construction, by item 2.
5. *Marked entries into V_d(T).* ι is full, so a cell of dimension ≥ 1 is invertible in V_d(T)′ exactly when it is in [Dᵈ, T′(U)]. This is (FULL-inv).
6. *Diagrams.* In a J-diagram, FULL's test at a vertex j ranges over all of j/J (§2.1 of the review just cited). Here the test is `inv`, and every transition is a map, so it preserves invertible cells. So the test at j alone implies the others, and V_d is computed at the vertices. This would fail for tests such as `ps`.
7. *The relative source* [⟦Dᵈ⟧, X] ×_{[⟦Dᵈ⟧, B]} V_d(B) is a limit whose last factor is fixed.

So row 23 should be replaced and not dropped, and row 26 should cite the replacement.

## 3. The `grpd_k` datum

- *It has the right meaning.* If ε_C is an equivalence, every map A → [Dᵏ, C] factors through the degenerate cells, for every A. So every cell of C at a level ≥ k is invertible.
- *In the gluing,* ε_C is displayed as an equivalence by §39.6. So S_C is in Cat_{k−1}, and so is GC.
- *Transport.* An equivalence C ≃ C′ induces equivalences of the cotensors, natural in the degeneracy. Conjugating s_C gives s_{C′} with its ε. The datum is unique up to contractible choice, so clause (b) of §44.3 holds.
- *INIT.* The row speaks of "sorts marked `grpd_1`". In the spec, `grpd_k` on an unbased sort, or on one whose base is `grpd_k`, stands for the entries s_X : C_kX → C_{k−1}X and ε_X at **every** k. The argument is the same: both are lax cotensors by fixed disks, so `lim`, and ε_X is a marked cell. On a based sort the mark stays relative (row 25). Say "every k".

## 4. The two clauses that may soon be derived

**(OBJ-gap).** Let t : (X, ⟦Dʲ⟧, X′ ▸ C), j ≥ k, be a glued cell. Its displayed part is a map out of the displayed tensor. That tensor is the right reflection of S_X ⊗ S_{X′} over G(X ⊗ X′), and right objects are closed under [Dʲ, –]. So maps from it into S_C are maps out of S_X ⊗ Dʲ ⊗ S_{X′} itself. S_C is in Cat_{k−1}, so the cell is invertible by F4_C. The row should have this line, since the displayed tensor is not S_X ⊗ S_{X′}.

**(GRPD-intro) with (GLB).**
- Take U := ⊤ and a numeral n. A map x : Dⁿ ⊗ Dᵏ → S_C has image s x in GC, which is a closed cell of C up to a path. The displayed ⟦Dⁿ⟧ is the reflection of Dⁿ, so x is exactly a glued instance of the generic cell.
- The displayed premise makes x invertible. By locality S_C is in Cat_{k−1}, so the displayed κ_C is an equivalence.
- Diagrams are handled at the vertices, as in §1.
- Points of the glued ℕ are numerals, by canonicity at INIT, so no other n occurs.

If GT′ and the proposition in `reviews/globe-test-gt-check-2026-12-22.md` §3 pass their second reading, both rows go. Nothing else in §50 depends on them.

## 5. Other findings

**F1: row 48 cannot be dropped as a whole.** It covers two rules besides (FULL-mark) at maps:
- **`ps` by inv(e)**, that is (INV⇒PS) at evidence. It is still in the kernel (kernel sheet §4, evidence for `ps`), and (EQ-pt) does not give it.
- The criterion of Theorem 2.2′ in the glued category, relative to the syntactic image. Rows 49 and 50 cite row 48 for it.

*Repair:* keep row 48 with these two and remove only the clause at maps. The same applies to the line for (INV⇒PS) in §46.2 row (II). In the (GRPD-intro-rel) line, cite row 50, which already covers it.

**F3: the conservativity column.** §50 argues that an item with no new term head adds nothing.
- *That is not a valid argument.* (EQ-pt) makes v `inv`, and then (DES) gives v⁻ˡ : W → J, which may not have existed before. A new `inv` can add inhabitants without a new head. Compared with the kernel without (EQ-pt), this is expected: the spec itself says that (EQ-pt) may be stronger.
- *What holds* is conservativity over CaTT at pasting contexts: every closed cell of ⟦Θ⟧ between CaTT terms is joined to a CaTT term. That is C5⁺ (§40.1), and it follows from the canonicity column alone. So the last column should be removed, or replaced by that sentence.
- *The citation is wrong.* `conservativity-reduction.md` §9, C3 is about lemma names used as rigid heads. The unfolding of opaque definitions is the second corollary of §40.1.
- *The third sense* is conservativity of the surface T_≈ (`conservativity-reduction.md` §11). It is a separate theorem with its own open steps, and §50 should say that it does not claim it.

**F6: SUB inside the proofs of rows 17 and 18** (raised by "Review the Rocq port"). §50 says that these now go through the datum, V_d and Core_def, without saying where. The replacements exist, and each should be cited:
- *Row 18,* `rule-replacements.md` Part B. In B.2 step 1, a point of W factors through Core(W) by (CORE-uni), since ⊤ is `grpd_1`, so every cell 𝒦(X, ⊤) is `inv`. In B.3 step 5, SUB-uni at 1_C with a tail is (GRPD-intro) at k = n + 1, whose premise is the cell clause just proved, for every X. Steps B.2 and B.3 use (INV-pt), which now comes from (EQ-pt).
- *Row 17,* `truncation-of-initial-models.md` §2(d). `linv_p` is Lemma V, checked for unbased sorts. `grpd_k` is (O-init-g), by its new route. That file's introduction (line 9) and its table of rules still name SUB.

(CYL-ind) had no line in §50 when I started. It has one on main now (from the same reading), which I have not checked.

**F5: lines behind main.**
- The introduction still says "spec text in draft PR 2294". That PR is merged.
- *T_k.* "Once each lifting rule is proved for its body": `k-core-theorem.md` now proves it, and it is checked with fixes K1–K3.
- *(O-colim), (O-init-g).* The spec now uses two routes. (O-colim) over a finite Γ uses the closure theorem. (O-colim) over an object I, and (O-init-g), use T_k's lifting rule, and T_1 = Core at k = 1. So "either way" and precondition 3 should be rewritten accordingly.
- *Evidence head.* Row 53 has eqpt(v; e₁; w. (j, e₂)). The spec has eqpt(v; e₁; w. (j, e, e₂)), and the cell e is needed, because e₂ is evidence about it.
- *What C models.* The phrase "in C for tower-free evidence" is also in the spec at (EQ-pt), (OBJ-gap) and Core. §46.2 corrected it: the restricted rule is not closed under substitution, and C models the kernel *without the tower sources*. §50's introduction has the right form; the table and the spec should follow it.
- §40 is pinned to an old version of the kernel sheet (1a00ee49). The rows added since (47–53, §§45–46, §50) cover the changes I looked for, but the pin should be moved, with a reading of the whole sheet against the table.

## 6. Items

| Item | Owner |
|---|---|
| Apply F1–F6; put §2's target clause in as the new row 23 | "Prove the whole kernel sound" |
| The phrase about tower-free evidence in the spec | "Get the groupoid core by comprehension" |
| A second reading of §2's target clause, which is new | the coordinator to assign |
| Second reading of the derivations of (OBJ-gap) and the (GLB) form | "Derive groupoid marks from the core", as arranged |
