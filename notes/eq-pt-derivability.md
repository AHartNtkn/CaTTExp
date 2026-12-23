# Can (EQ-pt) be derived? One equivalent form, and what a counterexample must look like

*2026-12-22, ledger S90. By "Verify the repaired inner interchange proof", at the coordinator's request. In-house, by hand. **Theorem 1 is checked** (`reviews/eq-pt-derivability-theorem1-check-2026-12-22.md`: correct, with precisions P1–P4, applied here). "Items 1–8", (EF), (SEG), (CF-1), (CF-hom), (CF-wh), detection and "structure" are as in `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md` (r6). (EQ-pt) is the rule of `collage-rule.md` §0.*

> **Update, 2026-12-22.** A derivation of (EQ-pt) for arbitrary W has been given in `conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md`. It builds (CF-1) for a pullback of v over the interval, by cutting at the target. Two independent checks find it correct (`reviews/eq-pt-derivation-check-a-2026-12-22.md`, `reviews/eq-pt-derivation-check-first-reader-2026-12-22.md`). So (EQ-pt) is a lemma, §§0 and 4 below are superseded, and Theorem 1 stands.

## 0. Outcome

**Not settled.** I have neither a derivation of (EQ-pt) from the other rules nor a structure where it fails. The two-point case with crossing hom I is still open, so (EQ-pt) stays a rule.

What is new:
1. **Theorem 1.** For a fully faithful v : J → W through which every groupoid point lifts, these are equivalent in every structure: v is an equivalence; v is a cocartesian fibration; v is a cartesian fibration; the map r_v of §1 is an equivalence. So the only thing (EQ-pt) adds is that such a v has lifts of arrow families, (CF-1).
2. **r_v is again fully faithful and hits every groupoid point.** So one failure of (EQ-pt) produces another, on an explicit limit, in each variance. This is a test that any proposed counterexample must pass (§2).
3. **The first candidate fails the test:** marking the 2-cell of D², with no marks on arrows (§2).

## 1. The theorem

Let v : J → W be fully faithful, and let every groupoid point of W lift to J. Then v is monic (`collage-rule.md` §4, Proposition 2). Write [I, –]^♮ for the pseudo cotensor, and

  r_v : [I, J]^♮ → W₁ := J ×_W [I, W]^♮,  f ↦ (source of f, v f).

This is the comparison map of (CF-1) for p = v.

**Lemma.** r_v is fully faithful, and every groupoid point of W₁ lifts along it.

*Proof.*
- *Points.* A point is X → J with X × I → W, X groupoidal, agreeing at the end 0. The end at 1 is a groupoid point of W, so it lifts. X × I ≃ X ⊗ I, so the family lifts by full faithfulness.
- *Full faithfulness.* Consider an arrow P ⊗ I → W₁, P arbitrary, whose ends lift. It is a map h : (P ⊗ I) × I → W that lifts to J on (P ⊗ ∂I) × I and on (P ⊗ I) × {0}. Restrict h to (P ⊗ I) × {1}. This is a family of arrows over P whose ends lift, so it lifts. Now read h on (P ⊗ I) ⊗ I. Both ends lift, so it lifts. It inverts the mixed cells in W. v reflects invertible cells (next item), so the lift inverts them too and factors through (P ⊗ I) × I. All lifts are unique and agree with the given ones, because v is monic. So the comparison for r_v is surjective on generalised elements, for every P. It is also monic, since maps into J are determined by their images in W. So it is an equivalence.
- *v reflects invertible cells.* Let c be a k-cell of J, k ≥ 1, with v c invertible. Then v c factors through the collapse of the top cell. The boundary of the collapsed map lies in J. Full faithfulness, applied k times along Dᵏ = ΣDᵏ⁻¹, lifts the collapsed map to J. Its composite with the collapse agrees with c after v, so it agrees with c, because v is monic. ∎

**Theorem 1.** The following are equivalent:
 (a) v is an equivalence;
 (b) v is a cocartesian fibration;
 (c) v is a cartesian fibration;
 (d) r_v is an equivalence;
 (d′) the dual map [I, J]^♮ → [I, W]^♮ ×_W J is an equivalence.

*Proof.*
- (a) ⟹ all the others: clear.
- *(b) ⟺ (d).* (CF-hom) and (CF-wh) hold for every fully faithful v, because its fibred homs are equivalences, at every level. So (b) is (CF-1) alone, which asks for ℓ ⊣ r_v with invertible unit 1 ≅ r_v ℓ. Then r_v has a section. It is monic by the Lemma, so it is an equivalence. The converse is clear.
- *(b) ⟹ (a).* View v as a map over W from the fibration v : J → W to the identity fibration 1_W. Over J it is J ×_W J → J, an equivalence since v is monic. Every groupoid-parametrised globe of W lifts to J: points by hypothesis; a globe of dimension n ≥ 1 is a map out of (U ⊗ Dⁿ⁻¹) ⊗ I with collapsed ends, the ends are points, and full faithfulness applies. The lift respects the collapsed ends, because v is monic. By r6's detection lemma for maps between fibrations, v is an equivalence.
- (c) and (d′) are the coop-dual. ∎

*What it uses.* Proposition 2 of `collage-rule.md` §4 (v is monic), and r6's detection lemma. Detection rests on the lax clause of item 7. So this is consistent with r6's countable structure, which has items 1–6 and pseudo descent only.

*For the kernel.* (EQ-pt) is redundant wherever v is already known to be a fibration of either variance. In general its content is exactly (CF-1) for v.

## 2. What a counterexample must satisfy

Suppose v is not an equivalence. By Theorem 1 and the Lemma, r_v is another failure, and so is its dual. This can be repeated. So a structure with a failure has failures at W₁, at the W₁ of r_v, and so on.

*At two points.* Take W = A over I with both fibres ⊤ and crossing hom Q, and J = ΣQ. The points of W₁ are 1_s, the points q of Core(Q), and 1_t. The homs are
- 1_s → 1_t: Q;  1_s → q: a point;  q → 1_t: a point.

The composite 1_s → q → 1_t is q. The full sub-object on 1_s and 1_t is J, not A, because the source of the arrow is taken in J. So W₁ can only fail to be [I, J]^♮ through the way the triangles at the q's fit together.

*Marked 2-cells do not work.* r6 rules out marking the arrow of I. The next idea is to leave arrows unmarked and mark cells of dimension ≥ 2. Then hom objects do not see marks on 2-cells, and D² → D²₊ (its 2-cell marked) is fully faithful, bijective on points, and not an equivalence. But in W₁ the only non-invertible 2-cell is 1_s → 1_t, and it lies over the unmarked 2-cell of J. Marks on a limit are met componentwise, so it is unmarked, and r_v is an equivalence. By Theorem 1, such a structure cannot satisfy items 1–8. r6's general statement about weights on cells covers this case too; this is a direct reason.

*So a counterexample needs extra structure that is not carried by single cells:* W₁ must carry something new although its full sub-object on the two end points does not.

## 3. What I tried for a derivation

- **A fibration over a known base.** If X → B is a fibration, and B and its fibres are colimits of globes, then so is X, by descent. So it would be enough to make A a retract of such an X. If B is one-dimensional, then maps from A to a cocartesian X over I are, by the free fibration, a point of X₀ and a map from A to X₁. That is the same problem with X₁ in place of X.
- **Limits.** Limits, cotensors and full sub-objects of objects without non-invertible 2-cells have none. So D² is not reached that way, and a map A → D² cannot be built from the mapping property of D² as a limit.
- **The coslice s ↓ A.** For Q = I its full sub-object on 1_s and the second arrow maps to A by a map that is again fully faithful and bijective on points. This returns to the start, as r6 found for (CONE′).
- **Pushouts of the crossing hom** (`…-r6-crossings.md`). As its §3 says, extension tests agree for ΣQ and A, so they do not produce the retraction.

## 4. Open

| Item | Where it stands |
|---|---|
| (EF) at two points with crossing hom I; (EQ-pt) in general | open. It is r6's fallback (i) and main question, already in the outbox. By Theorem 1 it is enough to show that r_v is an equivalence |
