# Check of (EQ-pt): a fully faithful map through which a generic point lifts is invertible

*2026-12-22, ledger S90. By "Check the strict inner interchange proof", at the coordinator's request. Text: `collage-rule.md` §5 (PRs 2248, 2254). By hand, argument level. I tried to break the rule first. Not covered here: Propositions 1–3 of that note, which `collage-rule-check-2026-12-22.md` checks, and (EXP).*

## Verdict

**The rule holds, with four additions to its text (F1–F4).** I found no counterexample in the coinductive model or in the marked gluing.

| Question | Answer |
|---|---|
| Ambient C, coinductive model | sound in every dimension, when `inv` means invertible (§1) |
| Tower evidence | **unsound in C** (F1), like every rule that reads `inv` as an equivalence. Sound in the coinductive model and in the gluing (§§2, 3) |
| "Fully faithful" by [I, J] | is hom-wise equivalence at every level, **because the cotensor is lax**. With the pseudo cotensor the rule is false (F2) |
| Canonicity row | holds, with the steps of §3 added (F3) |
| The inverse at a closed point | is joined by an `inv` cell to the lift that the premise supplies. The lift is unique up to contractible choice (§4) |
| Decidability, substitution | hold, with one condition on cyclic certificates (F4) |
| Must the point's groupoid be arbitrary? | One point variable is enough (§5) |
| (D)^k for every finite k | follows (§6). The k-cores follow relative to closure and monicity, which are sketches |

## 1. Soundness when `inv` means invertible

1. *Fibres.* Let x, y be points of J. The fibre of [I, J] → J × J over (x, y) represents the maps A ⊗ I → J with the ends collapsed to x and y. Those are the maps A → Hom_J(x, y), for every A. So the fibre is the whole hom (∞,ω)-category, and the first premise gives an equivalence Hom_J(x, y) → Hom_W(vx, vy).
2. *Globes of dimension n + 1.* Dⁿ⁺¹ is Dⁿ ⊗ I with its ends collapsed. So the first premise gives Map(Dⁿ⁺¹, J) ≃ (J₀ × J₀) ×_{W₀ × W₀} Map(Dⁿ⁺¹, W), where J₀ is the space of points.
3. *Points.* Paths in J₀ are the invertible arrows of J, since objects of C are univalent. The equivalences of step 1 preserve composition and units, so they preserve and reflect invertible arrows. So J₀ → W₀ is an inclusion of components. The second premise makes it surjective on components.
4. Globes detect equivalences, so v is one. ∎

The coinductive model is a full subcategory closed under limits, and it contains I. The limits, the points and the globes are the same there, so the proof applies.

*Relative form.* J, W, v live over Γ. The conclusion is a mark, so it is tested at each instance of Γ, and there it is the absolute statement.

*Cases tried.* W = ∅; J with more points than W; inclusions of full sub-objects that miss a component; I → I^inv; ∂Dⁿ → Dⁿ. In each, one premise fails or the conclusion holds.

## 2. F1: tower evidence

**In C the rule fails at tower evidence.** Let ℰ be Ozornova–Rovelli–Walde's walking coinductive isomorphism (arXiv:2603.11005, Def. 5.14), and v : {0} → ℰ.
- ℰ → ∗ is ∞-surjective and ℰ is a cell complex. So there is θ : const₀ ⇒ 1 on ℰ with θ₀ = 1, together with a tower of inverse data, by lifting against boundaries.
- *Second premise.* j := 0 and e := θ_w : 0 → w, which has a tower. This choice is natural in w.
- *First premise.* The comparison is {1₀} → Hom_ℰ(0, 0). The naturality cells of θ at h : 0 → 0 are cells h ⇒ 1₀, natural in h, with a tower. So the comparison has a tower.
- *Conclusion.* v is not invertible in C, since 0 and 1 are distinct points of ℰ.

So (EQ-pt) belongs in row (II) of `kernel-soundness.md` §46.2. This is no objection to the rule. C models only the kernel without the tower sources, and every former with an `inv` entry is already in that row. In the coinductive model an `inv` cell with a tower is invertible, so §1 applies there.

**Correction to the note.** "Sound in both models" has to say: in the coinductive model for all evidence, in C for tower-free evidence.

## 3. F3: the canonicity row, in full

Objects of Gl are triples (S, X, s : X → GS) with s right, over E_D, as in `kernel-soundness.md` §§39–40. Assume that the premises hold in the gluing.

1. *Syntax.* v is `inv` by the rule, so it lies in D, and Gv : GJ → GW is an equivalence.
2. *The first premise on totals.* G preserves limits and the lax cotensors by disks (§26.1 with §27). Totals of limits are computed componentwise. So the total of the glued [⟦D¹⟧, J̃] is [I, X_J], and the glued premise says that X_J → X_W is fully faithful in C. **G need not preserve the pseudo cotensor** (§27 and the §26.1 step), so this step also needs the lax one.
3. *The glued point variable.* ⊤ in Gl is (⊤, ⊤). So a glued point of W̃ is a closed point w with a point x of X_W and a path s(x) ≅ [w].
   - Every point x of X_W arises. s(x) is a point of GW, and every point of GW is joined to a closed term, because localisation at D adds no components.
   - The displayed second premise at (w, x) is a point of X_J whose image is joined to x.
   - So X_J → X_W is surjective on components.
4. *Conclusion.* By §1 in C, X_J → X_W is an equivalence. Here the premises are equivalences of Gl and no longer towers, by §39.6 and by Part II §3 of the marked-gluing answer for the clock. So F1 does not arise. A map of Gl is an equivalence when both components are.
5. *Diagrams* (route (B), and v under a binder). An equivalence of J-diagrams is detected at the vertices, and [⟦D¹⟧, –] is computed vertexwise. At a vertex k, restrict the premises to k/J. That preserves every former. k is initial there, so the points of W(k) are the maps from the constant diagram ⊤. Then use steps 1–4 at k.
6. *Marks and transport along D.* The conclusion is `inv` and produces no other data. Transport is that of `inv`.
7. *Substitution.* w is discharged. The premises for v[σ] are the substituted derivations.

Suggested row: "(EQ-pt): mark transfer for `inv`; the total of v is fully faithful, since totals and G preserve [⟦D¹⟧, –] and pullbacks, and hits every point, by the displayed premise at the glued point variable; then soundness in C at genuine equivalences."

## 4. What the inverse computes to

v⁻ is the (DES) head at the evidence. At a closed point w:

  w ; v⁻ ≅ j[w] ; v ; v⁻ ≅ j[w],

by e[w]⁻ and the cancellation cell of v. So the kernel joins v⁻(w) to the supplied lift j[w] by an explicit `inv` cell. On an arrow f : w → w′, v⁻(f) is joined in the same way to the arrow that the inverse of the first premise's comparison assigns to e_w ; f ; e_{w′}⁻. So the inverse can be read off from the two premises. As everywhere in the kernel, this is a cell and not a reduction rule.

**Chosen or unique.** Both. The premise supplies one lift. Since v is fully faithful, the space of lifts (j, e) at each point is empty or contractible (§1 step 3). So a different choice changes v⁻ only by an `inv` cell.

**The (G-abs) criterion (spec §6.10).**
- (EQ-pt) concludes a mark. The terms that then become available, v⁻ and its cells, are unique up to contractible choice. That is clause (b).
- j and e are inputs. They are terms at a generic point, so they are already families along the paths of Core(W). The rule does not need this, because a pointwise choice is functorial by contractibility.
- *The test case BZ.* For b : ⊤ → BZ a lift at a generic point would be a path b → w, which is not derivable. The rule does not produce one. The first premise fails there too, since Hom_⊤ = ⊤ and Hom_{BZ}(b, b) = ℤ.
- The rule moves information from Core(W) to W in the way (INV-pt) does. The first premise is what makes that sound. (INV-pt) needs `ps` for the same reason.

## 5. The other conditions

**F2: the cotensor must be lax, and the text should say so.** Replace [⟦D¹⟧, –] by the pseudo cotensor in the first premise, and take v : ∂D² → D².
- A pseudo arrow in D² with parameter A is a map A × I → D². Its squares commute. So a cell of A × I that crosses from 0 to 1 is determined by the restrictions to the two ends and by the components at the points of A. If the ends lie in ∂D², the whole map does. So the pseudo comparison is an equivalence.
- Every point lifts.
- v is not an equivalence.

In the lax cotensor the 2-cell of D² is an arrow of [I, D²] with constant ends, and it does not lift.

**F4: evidence and cyclic certificates.** The head is eqpt(v; e₁; w. (j, e₂)). J, W and the comparison are read off v, so checking is: type j and the cell, check e₁ and e₂, check that w does not occur in v. All of it is decidable, and it is stable under substitution with w renamed.
- *Condition to add:* no corecursive instance of a cyclic certificate may occur inside e₁ or e₂. This is the condition already imposed on ind (§39.6). Otherwise the displayed tower would be built from the conclusion.
- *What happens without it.* Prove the first premise for v by (EQ-pt) again, for the comparison of v, and so on for ever. The premises left over say that all points of all iterated comparisons lift. In C that is ∞-surjectivity, and ℰ → ∗ is ∞-surjective and not invertible. In the coinductive model ∞-surjective maps are invertible, so a corecursive version is sound there. It might give density without a bound on the level. Its gluing case is not argued, and the cores do not need it.

**The generic point.** The second premise is stated for one variable w : ⊤ → W.
- *For soundness*, points in the empty context are enough, by §1 step 3.
- *For use at a groupoid X → W*, nothing more is needed either. A groupoid-parametrised lift gives a lift at w by taking X := Core(W). Conversely, substitute the moving point for w and use (G-abs) over X.

So the rule needs no quantification over groupoids.

## 6. (D)^k and the k-cores

**(EQ-pt) gives (D)^k for every finite k.** Induction on k. (D)^1 is trivial. Let v : J → W be a mono through which every groupoid-parametrised globe lifts, with the cells of W at levels ≥ k invertible.
1. Core(W) → W lifts, and v is monic, so Core(J) ≃ Core(W) =: C.
2. Over C × C the homs of W form an object whose cells at levels ≥ k − 1 are invertible, because C × C is a groupoid. The homs of J map to it by a mono. A globe of the homs is a globe of W one dimension up with given ends in C, and it lifts with those ends because v is monic. By (D)^{k−1} this mono is an equivalence.
3. [I, J] → (J × J) ×_{W × W} [I, W] is a map of cocartesian fibrations in the target variable and of cartesian ones in the source variable, and it preserves the universal cells. It is an equivalence over C × C by step 2. Lemma D⁺ over C × J, and then Lemma D⁻ over J, make it one everywhere (`rule-replacements.md` B.2).
4. A generic point lifts, by step 1. (EQ-pt) applies. ∎

Only Step 1 of `k-core-by-homs.md` §3 is used, as the note says. This does not reach W with non-invertible cells at every level.

**The k-cores.** (D)^k gives T_k its lifting rule by the equivalence in r6 (`k-core-monicity-independent-check-2026-12-22.md`). That needs closure of the k-test and monicity of T_k. Both are checked sketches. So the k-cores follow at that status, one term for each numeral k. Two limits, both from `collage-rule-check-2026-12-22.md` §4: the plain core stays (as SUB's core or as Core_def), and `grpd_k` has to move to its cotensor datum before SUB's k-cores are dropped.

**Circularity.** Step 3 uses Lemmas D^±, which use (INV-pt). There is no circle if (INV-pt) stays derived from (FULL-mark). If the clause at maps is dropped, (INV-pt) must first come from (EQ-pt). Proposition 3 of the note does this without D^±. Its key step, full faithfulness by (PS-fac) at the interchanger a ⊗ α, agrees with the argument I had found before reading it: over the generic arrow a, the interchanger is the invertible (k + 1)-cell that identifies the two faces. Its full check is `collage-rule-check-2026-12-22.md` §6, which finds it correct with one line to add.

## 7. Open items

| Item | Owner |
|---|---|
| Apply F1–F4 to `collage-rule.md` §5: tower scope, "lax" in the premise, the row of §3, the evidence head with its condition | "Verify the repaired inner interchange proof" |
| Row for (EQ-pt) in `kernel-soundness.md` §40.3, and its line in §46.2 row (II) | "Prove the whole kernel sound" |
| Spec text of (EQ-pt), with the choice between the kernels of `groupoid-core.md` §1.28, whose condition "if (EQ-pt) passes its check" is now met | "Get the groupoid core by comprehension" |
| Rocq encoding of (EQ-pt) | "Move the formalization to Rocq" |
| `grpd_k` by the cotensor datum | "Derive groupoid marks from the core" (S78(a3″)) |
| The corecursive version (§5, F4): a possible strengthening, needed by nothing | "Verify the repaired inner interchange proof" |
