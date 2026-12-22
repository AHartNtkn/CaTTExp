# Collapse test of the marked-gluing prompt as the researchers have it

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11. Object: the prompt of commit 523f9714 (the version sent, by the coordinator's account) read with `conjectures/answered/homotopy-canonicity-marked-gluing-correction-2026-12-22.md`. The rule is in `conjectures/README.md`. By hand; nothing was run in a checker.*

## 0. Verdict

**Not sound as stated.** Two rules collapse, one of them only under loose readings:
- *Former 7* (fibrewise localisation) lost the condition that the family of arrows is stable under transport. As written it is false in ∞Cat (§2).
- *Former 5* (descent) speaks of a "compatible family" and does not define it. Loose readings collapse (§3).

The correction now has three more sentences (§5). **The response that came in on 2026-12-22 (commit f23c82f9) says that it reads both rules in the sound way**, so it is not a trivial answer of this kind. I skimmed it for this point only.

**One of the loose readings is also open in the spec (§4).** Nothing in Desc^μ constrains the component over a marked index variable of dimension ≥ 2.

## 1. The six loopholes found today

| Loophole | Here |
|---|---|
| Operation into a fixed object | **Closed.** Targets are built from X and ⊤ only, with fixed objects as exponents |
| Cells of a signature into a coproduct | **Closed by the correction.** Collapses in the sent version |
| Invertible constructors over a base | **Does not apply.** There is one carrier and no base. An inv operation needs a source of target form, and X = ⊤ is then an algebra of every signature |
| Gluing data that ignores index cells of dimension ≥ 2 | **Open**, §3 |
| Gluing cells between maps at a lax colimit | **Half closed.** The correction asks for inv comparisons of *cells between maps*. It does not say so for the maps themselves, §3 |
| Lifting premise for wide sub-objects without its condition at points | **No false rule, but no rule at all.** The prompt only describes the sub-object. A sentence is added |

## 2. Former 7

The spec's (LOC-fib) has the premise τ: the cocartesian transport of a marked arrow is marked, up to an invertible cell. The prompt says only "a family of arrows lying over identities of C".

*Counterexample.* Let BN be the free object on a point x and a loop s : x → x. Let G = BN × I → I, and mark only the arrow (s, 0). Suppose L, the localisation, is a cocartesian fibration, stable under base change.
1. Base change along 1 pulls the family back to the empty family, so L₁ ≃ BN.
2. In L the arrow s₀ over 0 is invertible. Let t be the transport of x₀ to L₁, and σ : t → t the transport of s₀. So σ is invertible.
3. The image of (x, 0 → 1) factors through the cocartesian lift, by an arrow p : t → x in BN. Naturality gives p ∘ σ ≅ s ∘ p.
4. The homs of BN are ℕ. If t = x, then σ = 0 and p = k satisfy k = 1 + k. Contradiction.

*A point of ∅ inside T (sketch).* Every point of BN is merely isomorphic to x: the full sub-object on those points contains x and s, so by initiality it is all of BN. Descent over BN, with fibre ℕ and s acting by successor, turns step 4 into a map k ↦ k + 1 with a fixed point. So this is an inconsistency, not only a failure in one model.

## 3. Former 5

1. *Pseudo arrows.* If a compatible family may have any map along a marked arrow, take the pseudo colimit of ⊤ over the walking arrow, which is ⊤, with fibres ∅ and ⊤. The glued object is both ∅ and ⊤.
2. *Index cells of dimension 2 not mentioned.* Take two parallel arrows f, g and a 2-cell f ⇒ g, all marked, with the constant diagram ⊤. The colimit is ⊤. Put fibres 2 and 2, the identity over f and the swap over g. If the family has no datum over the 2-cell, it glues, and then the identity and the swap are isomorphic.
3. *Marked index cells of dimension 2 not constrained.* Same index, fibres BN and BN, identities over f and g, and over the 2-cell the natural endomorphism s of 1_{BN}. In the glued family the component over the marked 2-cell is invertible. So s is invertible, and ℕ has an inverse for 1.
4. *Maps at a lax arrow.* Over the lax colimit I of ⊤ over the walking arrow, a map of families A → Z, constant fibres, with a non-invertible comparison α : f ⇒ g is any 2-cell of maps. If it glues, α is invertible, since maps out of A × I have pseudo comparison. Both components preserve cocartesian lifts, so the sent condition does not exclude this.
5. *Cells.* The spec also asks that the components of a cell at a lax colimit be cocartesian, that is, have inv naturality cells at cocartesian lifts. The prompt asks it for maps only. Without it the rule has no source. I have no counterexample.

## 4. The same hole in the spec

Spec §9.2 computes Desc^μ from Γ ⊗ D¹. It marks the transversal cells over positive-dimensional variables, and for each marked **1-cell** variable the comparison E_x → γ(x) ×_{γ(y)} E_y. For a marked variable α : f ⇒ g of dimension 2 the component E_α : E_f ⇒ E_g is itself not constrained. In case 3 of §3 every transversal cell lies in ⊤ and is trivial, both comparisons are identities, and E_α = s is allowed. (DESC₀) then gives R_μ(glue(e)) ≅ e, and the component of R_μ over α is the comparison of two lifts along an invertible cell. So s is invertible. **As written, DESC₀ is unsound at a marked index variable of dimension ≥ 2.**

*Repair.* For each marked variable α of dimension ≥ 2, E_α must be distinguished over γ(α): the comparison of the distinguished lift of γ(α) with E_α is marked `inv`. Over an invertible γ(α) this says that E_α is `inv`. It is necessary: over a marked α the colimit has an invertible cell p_α between p_g and the composite of p_f with γ(α), and lifting it shows that the restricted component is the distinguished lift. It is also what the soundness proof means by a diagram whose comparisons along marked cells are cartesian. At dimension 1 it is the existing clause.

Diagrams with an index of dimension 1, or with unmarked higher variables, are not affected. That covers coproducts, pushouts, localisations and sequential colimits.

The same hole is in the prompts `semistrict-surface-heads-r5.md` (step 4 of Desc^μ) and `invertibility-cores-definability-r4.md` (item 7 lists data over pieces and arrows only, which is case 2). Sentences to add:
- *heads r5, step 4:* "For each marked variable α of dimension ≥ 2, mark `inv` the comparison of E_α with the distinguished lift of γ(α)."
- *cores r4, item 7:* "for each index cell of dimension ≥ 2, a cell between the corresponding composites of these maps, over its image under γ; when the index cell is pseudo, this cell is a universal (distinguished) lift of its image, so it is invertible when the image is."

The spec is not changed here. "Settle the kernel mark judgment" decides the wording.

## 5. What was added to the correction

- *Former 5:* the definition of a compatible family, with index cells of every dimension, and the condition on maps and cells.
- *Former 6:* the lifting rule for the wide sub-object.
- *Former 7:* stability under transport.

The prompt on main has the same changes. Since the response is already in, the correction is kept as the record of the rules that the result is about. It need not be sent, unless the answer turns out to use a wrong reading.

## 6. No collapse found

- *Judgment and evidence.* Each clause has a premise that holds in ∞Cat. (UP-inv) asks for a fully faithful Φ. The clock rule is the spec's.
- *Formers 1, 2, 3.* "The marked arrows of the diagram must go to inv cells" in former 2 must mean the cells of the cone. The other reading gives fewer limits and no collapse.
- *Former 4, corrected.* No collapse, by the argument of `c5plus-brep-reduction-check-2026-12-22.md` §5.
- *Former 6, Full.* The premise is at a variable point, and a fully faithful sub-object is determined by its points.
- *Former 8, corrected.* ∀Δ.Φ is Φ at the initial algebra. The rule for W excludes c = 1_X.
- *Points of ∅, fillers, marks on arbitrary cells.* I found no route except through §§2–3.
