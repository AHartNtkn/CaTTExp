# Reading of the pushout lemma and (CONE′), and density with non-invertible 2-cells

*2026-12-22, ledger S64(c⁗)(ix). By "Check the strict inner interchange proof". Subjects: `density-infinity-one-check-2026-12-22.md` §§2 and 6 (PR 2169), and the open question of density. By hand, argument level. J, W, (EF), (SEG), X, A, C, P as in `k-core-by-homs.md`.*

> **§4 checked 2026-12-22 (`density-partial-results-check-2026-12-22.md`).** (a), (b) and (d) hold. In (c) a fibration is not a localisation of a free one at arrows only, and full faithfulness is more than detection. (c) is repaired there for W of finite dimension.

## Verdict

1. **The pushout lemma holds, in every dimension** (§1). So the k = 2 proof stands on it.
2. **(CONE′) holds as a reformulation:** it is equivalent to density, level by level (§2).
3. **(CONE) is false:** I had found this separately, with a smaller example (§3).
4. **Density with non-invertible 2-cells is still open.** I have neither a proof nor a countermodel. New partial results (§4):
   - (CONE′) holds in every dimension when the homs crossing from A₀ to A₁ are groupoids;
   - every map to W from an object built by finite colimits from Gray cylinders on (∞,1)-objects lifts to J;
   - J and W have the same cocartesian fibrations.
5. These say what a countermodel must look like (§5).

## 1. The lemma: C ⊔_P A₁ ≃ A

A → I with A₀ = X a groupoid, C = X ↓ A, P = C ×_A A₁.
- *Fibrations.* C is an outgoing lax comma of a groupoid. A₁ → A is the pullback of {1} → I. P is their product over A. Both maps out of P are base changes of maps to A, and preserve cocartesian cells.
- *The pushout.* Item 8 gives a cocartesian fibration F → A with the pushout as total, and it commutes with restriction to groupoid points.
- *The fibres.* A map from a groupoid to I splits it into two parts. Over a in A₁ the fibre is P_a ⊔_{P_a} ⊤ = ⊤. Over x in X it is the space of arrows x′ → x of A. They lie over the identity of 0, so they are arrows of X, and the fibre is ⊤.
- *Conclusion.* F → A is a preserving map to the terminal fibration and an equivalence at groupoid points, so Lemma D⁺ applies.

No step uses the dimension of A. A test: for A = ΣQ, C has a point 0 and P = Q, with Hom(0, q) = Q / q. Collapsing Q to a point gives the hom colim_q Q / q = Q, as it should.

The other steps of the k = 2 argument that I went through, κλ(c) = K(c, a(c)) and the lift over P × I, are right. The first needs the diagonal c ↦ (c, a(c)) into a *product*, and this is where dimension 1 is used.

## 2. (CONE′)

*It suffices.* Right. c lifts because its two ends do and J → W is fully faithful with any parameter. M′ := C ×_A M is then all of C, and §1 finishes.

*It is necessary.* Right. The hom from 1_x to p = (a, f) is S = Hom_A(x, a) / f. The map sending (v, v ⇒ f) to 1_x → (a, v) → (a, f) is defined on all of S, since it is c restricted along S → P followed by arrows of P, and P lies in M′. It is a section of the mono Hom_{M′}(1_x, p) → S. There are no arrows from P to X. So M′ → C is fully faithful and hits the groupoid points.

*Levels.* The A that is needed has homs of X, homs of J, and the homs Hom_W(g, w). So its cells are invertible at the same levels as those of W.

## 3. (CONE), a smaller counterexample

A = (D²)^◁, the cone on one 2-cell γ : g ⇒ g′, with x the cone point. Then x is initial, C = A and P = A₁ = D². (CONE)'s N inverts g ⊗ I and g′ ⊗ I but not the 3-cell γ ⊗ I. Map N to the strict 3-category with one object, one 1-cell, 2-cells ℕ under addition, and 3-cells m ≤ n. Send γ ⊗ {1} to 1, and the other cells of dimension ≤ 2 to 0. Then γ ⊗ I goes to a non-invertible cell between 0 and 1, and C inverts it.

*A repaired localised form*, (CONE\*): invert u ⊗ I for the universal cells u of P → A₁ at **every** level. It suffices for density, as (CONE′) does. Whether it is equivalent to density I did not settle. (CONE′) is the better statement for the request.

## 4. Density with non-invertible 2-cells: what holds [sketch]

Let v : J → W be fully faithful with all groupoid points lifting. Assume density one level down.

**(a) Groupoidal crossing homs.** *If Hom_A(x, a) is a groupoid at all groupoid points x of X and a of A₁, then C → A factors through M, in every dimension.*
- Hom_C(1_x, p) = Hom_A(x, a) / f is then ⊤, so 1_x is initial.
- The mixed cells of the contraction lie in homs that are ⊤. So the contraction is a map C × I → C, and the k = 2 argument applies word for word.

So 2-cells inside A₁ are harmless. Only non-invertible 2-cells between crossing arrows are a problem.

**(b) Built objects lift.** *Every map Z → W lifts to J when Z is built by finite colimits from objects Q ⊗ Iⁿ, with Q an (∞,1)-object.*
- For n = 0, Q → W factors through core₂(W) by the 2-core's rule. core₂(W) → W lifts to J: J ×_W core₂(W) → core₂(W) is monic, all globes of core₂(W) lift to it because J → W is fully faithful and hits the points, and density holds for (∞,1)-objects.
- For Q ⊗ Iⁿ⁺¹, both ends lift by induction, and full faithfulness lifts the family.
- Lifts are unique, since v is monic, so they glue over colimits.

So every finite shape built from globes lifts, with (∞,1)-parameters. What does not follow is a lift for an object given by a *limit*, such as the A of (SEG).

**(c) The same fibrations.** *Restriction Fib(W) → Fib(J) is an equivalence.*
- Full faithfulness is detection (r6's known list).
- A fibration over J is a localisation of a free one. A free fibration on Z → J extends to the free one on Z → W, and by full faithfulness of v it restricts back. The family to invert extends in the same way.

So no argument that uses only fibrations over W can prove density. The k = 2 proof uses fibrations over ΣW.

**(d) An equivalent form with one side explicit.** The A that matters is S := {maps Z → I and Z → W, with Z₀ → X and Z₁ → J}. The mapping cylinder (X × I) ⊔_X J maps to S, and it maps to J. The map to S is an equivalence on the fibres and on homs at groupoid points. So density holds as soon as

> **(CYL)** (X × I) ⊔_X J → S is an equivalence.

(CYL) is a case of (EF), so it is equivalent to density. It says that a mapping cylinder is determined by the maps into it that the ambient predicts.

*The smallest case I know.* Let A → I have both fibres a point, and let Q be the crossing hom. Is ΣQ → A an equivalence? For Q a groupoid, yes, by (a). For Q = I the question is whether an object with exactly the groupoid-parametrised globes of D² is D².

## 5. Is there a structure with a 2-category not generated by its globes?

I did not find one. By the above, a pair J → W in such a structure would have
- the same groupoid points and the same homs;
- the same maps from every (∞,1)-object and every shape of (b);
- the same cocartesian fibrations;
- a difference seen only by maps from an object Z that is not itself built from its globes.

*Marks on arrows, at every level, are excluded:* they change the homs, so density one level down already rules them out, or they fall in r6's weighted class. *Extra marks on shapes such as D² ∨ I* are not excluded by this. Such a mark is invisible on homs and on (∞,1)-objects. Whether item 7 holds for one is the first thing I would test, starting with fibrations over ΣW where W carries the mark: (CF-1) then fails exactly at the marked families, so the bare criterion is not met, and the lax clause gives no contradiction there. I have not checked the other clauses.

> **Tested 2026-12-22: excluded** (`shape-marks-against-density-2026-12-22.md` §3). Two different fibrations over D² would have the same fibres.

*Attempts at a proof that return to (EF):* extending the diagonal family over J ⊗ I to W ⊗ I (its homs {w → u → w′} have u varying in W); right adjoint sections of a fibration whose fibres have terminal objects at groupoid points; rebuilding C from X ↓^♮ A and P (the pushout lacks the 2-cells between crossing arrows).

## 6. Open items

1. Density for W with non-invertible 2-cells, equivalently (CONE′) or (CYL): "Verify coherence for homwise Steiner diagrams". For the researchers it is r6's lead question: "Get the groupoid core by comprehension". §4 (a)–(d) can go in as known, once checked.
2. An independent check of §4: coordinator to assign.
3. The test of marks on D² ∨ I in §5: this thread, if the coordinator wants the countermodel side pursued.
