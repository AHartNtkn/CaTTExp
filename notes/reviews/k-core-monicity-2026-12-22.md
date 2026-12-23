# The k-core term built from homs is a sub-object; second reading of two repairs

*2026-12-22, ledger S64(c⁗)(ix). By "Check the strict inner interchange proof". Subjects: `k-core-density-check-2026-12-22.md` §§2 and 6 (PR 2155), and the open point "t is monic" of `k-core-by-homs.md` §2. By hand, argument level. (D)_W, H_k, items 1–8 and Q(X, i) as in those notes and r6. ABS(k) means "the k-core exists with its lifting rule".*

> **2026-12-22: `k-core-theorem.md` is the one complete proof** (closure, monicity, lifting rule and `grpd_k` for every k ≥ 2, with (EQ-pt), without SUB; not yet independently checked). Its §4 repairs one point here: κ must be used at the ends of the arrow itself, since shifts of κ agree with it only one stage later.

> **Parallel work.** While this was written, `k-core-by-homs.md` gained §4 (density for (∞,1)-objects, sketch) and §5 (Prop. 3: t is monic, *given density*). Steps 1 and 2 of §3 below agree with that proof. Step 4 below removes the density hypothesis. I have not checked §4 or (CONE) there.

## Verdict

1. **§2, collapsing the high cells first: correct** (§1).
2. **§6, the cartesian X^◁: correct**, with one step to add (§2).
3. **t is monic: proved, at sketch level, for the term built from homs, for every k ≥ 2, given ABS(k − 1)** (§3). It uses closure and no density. For r6's own term T the same proof works at k = 2. For k ≥ 3 one map is still to be written (§5).
4. **So the two questions are the same** (§4):

   > For every k ≥ 2, the terms T_2, …, T_k built from homs all have the lifting rule if and only if (D)_W holds for every W whose cells at levels ≥ k are invertible.

   Density itself stays open.

## 1. The collapse step (§2 there)

W′ is W with every groupoid-parametrised n-globe, n ≥ k, collapsed along σ_n.
- *h factors through W′.* h sends such a globe to an invertible cell, which factors through U_n ⊗ σ_n (item 6), uniformly in n over 𝔻 → N.
- *The three legs of 1_{W′} pass H_k.* W → W′ does by construction, and so does ∐ U_n ⊗ Dⁿ, which maps through W. σ_n has a section Dⁿ⁻¹ → Dⁿ, so U_n ⊗ Dⁿ⁻¹ → W′ also factors through W.
- *Closure* then says that every cell of W′ at a level ≥ k is invertible. The coproduct over N is harmless, since N is a set.
- (D)_{W′} and Prop. 2 give W′ → T, and h factors through it. The factorisation is unique because t is monic.

Closure at k uses ABS(k − 1). So the statement belongs inside the induction on k, and §4 puts it there.

## 2. The cartesian X^◁ (§6 there)

- *The maps into X^◁.* The free cartesian fibration on A → I has fibre A₁ over 1 and A over 0, with the inclusion as transition. Preserving maps from it to (X → ⊤) are maps A₁ → X. Right.
- *The old formula* A ⊔_{A₁} (A₁ × I) is right when glued along A₁ × {0}: at A = I it is a chain of two arrows, as it should be. (Corrected 2026-12-22. An earlier version of this line agreed with the check that the formula fails.)
- *To add: J^◁ → W^◁ is fully faithful.* This is needed for "E is fully faithful over E_W", and it cannot be read off from the description of maps into X^◁: there it would be a case of (SEG). It follows as in Step 1. Compare [I, J^◁] with the pullback of [I, W^◁] over J^◁ × J^◁. Both are cocartesian over the target and cartesian over the source, so (Det) and (Det°) reduce to groupoid points. Such a point lies over 0 or over 1, and there the homs are ⊤, empty, or homs of J and W.
- *The map E_W → W^◁* uses that the fibre of ΣW → I over 1 is the point t.
- The rest of Step 2, Step 3 and (EF) ⟺ (SEG) are right.

## 3. t is monic

**The term.** Assume ABS(k − 1). Let C := Core(Y), and let K → C × C be the (k − 1)-core of the homs of Y between points of C. It is an absolute core, because C × C is a groupoid. Let A be K ⊗ I with its two ends collapsed to C, with its map to Y. Let X over N × Y have
- A at grade 0,
- a shift i over the successor,
- an invertible comparison κ : i π₁ ≃ i π₂ on X ×_{N×Y} X.

Put T := Q(X, i) and t : T → Y. No cell constructor is needed. By closure at k, the stages and T pass H_k. (A cell of K at level j gives a mixed cell at level j + 1 of A, and it is inverted if j ≥ k − 1.)

**Step 1. Homs between stage points.** Let x, y : U → X be groupoid points, K_{xy} := core_{k−1} Hom_Y(t x, t y), and H_n := Hom_{X}(i^{n+|y|} x, i^{n+|x|} y).
- *H_n → K_{xy}.* The stages pass H_k, so H_n → Hom_Y passes H_{k−1} by the hom-wise test. Apply ABS(k − 1).
- *K_{xy} → H_{n+1}.* The generic arrow of A gives an arrow of X at grade 0 over the generic element of K_{xy}. Shift it to the common grade, and correct its two ends by κ, which costs one more shift.
- *K → H → K is 1*, because K_{xy} → Hom_Y is monic.
- *H_n → K → H_{n+1} is the shift.* Let φ be the generic arrow over H_n and φ̃ the arrow of A over its image. They have the same image in Y, so (φ, φ̃) is an arrow of X ×_{N×Y} X over H_n. The naturality of κ at this arrow joins i φ to the corrected i φ̃. H_n need not be a groupoid here.

So Hom_T(q x, q y) = Q(H_n) ≃ K_{xy}, by the formula for the homs of T (`low-cores-higher-cuts.md` Prop. 1, which holds for every graded sequence).

**Step 2. Homs between all groupoid points.** "Hom_T(z, z′) → Hom_Y(t z, t z′) is the (k − 1)-core" is a pair of (−2)-tests on the pullback of the two objects, so it defines a full sub-object of T × T. It receives X × X and the comparisons of the coequaliser in each variable. So it is all of T × T.

**Step 3. Relative reflection.** If α is a cell of T, with any parameter, and t α is invertible, then α is. This uses only κ and Q([Dᵏ, X]) ≃ [Dᵏ, T], as for the low cores, and the globe tests of item 3.

**Step 4. An arrow π₁ ⇒ π₂.** Let P := T ×_Y T, with γ : t π₁ ≃ t π₂. Write D := T ×_Y [I, Y] ×_Y T, and h : [I, T] → D. h is monic over groupoid points by step 2, and it preserves the fibration structure over the target, and over the source. γ gives a map g : P → D over (π₁, π₂).

*Claim: g factors through h.*
1. Over the target copy of T, D and [I, T] are cocartesian. So g extends to a preserving map F → D from the free fibration on π₂. The pullback of h to F is a preserving map over T. By (Det) it is an equivalence if it is one over every groupoid point z′ of T.
2. Fix z′. Now D_{z′} and [I, T]_{z′} are cartesian over the source copy of T. Extend F_{z′} → D_{z′} to the free cartesian fibration F′ on the map F_{z′} → T given by π₁. By (Det°), it is enough to look over every groupoid point x.
3. There the map is

       F′_x = { a : x → π₁ p,  p in P,  b : π₂ p → z′ }  →  Hom_Y(t x, t z′),    (a, p, b) ↦ t a ; γ_p ; t b.

   **It passes H_{k−1}.** A cell of F′_x at level j ≥ k − 1 moves p along a j-cell. Its image is a pasting of the mixed cells of t a and t b along that j-cell and of a naturality cell of γ. The mixed cells are images under t of cells of T at level j + 1 ≥ k, and t passes H_k. The naturality cell of γ is invertible.
   
   So by ABS(k − 1) the map factors through K = Hom_T(x, z′), which is what is needed. ∎

*Step 5.* The claim gives a cell u : π₁ ⇒ π₂ of maps P → T with t u ≃ γ. γ is invertible, so u is, by step 3. Then (1, u) joins Δ π₁ to 1_P over Y, and π₁ Δ = 1. So Δ : T → P is an equivalence, and **t is monic**. ∎

**Why no density is needed.** Knowing only that T → T ×_Y T is fully faithful and hits every groupoid point would leave a case of (EF). Here both projections already land in T, so the missing cell π₁ ⇒ π₂ is a map *into a bifibration*, and maps into bifibrations are tested at groupoid points. The low cores' proof used at this place that t inverts arrows. This one uses only that t passes H_k.

**Why it does not prove the lifting rule.** For h : W → Y in place of a projection, no map W → T is given to start from. One gets a bifibration whose fibres have a terminal object at each groupoid point, and would have to choose these objects functorially. That is density again.

## 4. The equivalence

Write (D)^k for "(D)_W for every W whose cells at levels ≥ k are invertible". (D)^k implies (D)^j for j ≤ k. Let T_k be the term of §3, formed with K from T_{k−1}, and T_1 := Core.

- **(D)^k ⟹ T_2, …, T_k have the rule.** By induction on j ≤ k. ABS(j − 1) gives closure at j, so T_j passes, and §3 makes it monic. The points of T_j include Core(Y). A passing globe of dimension d ≥ 1 lifts to T_j: its hom part passes H_{j−1}, so it factors through K. So Prop. 2 and the collapse of §1 apply.
- **T_2, …, T_k have the rule ⟹ (D)^k.** By induction on k. Let v : J → W be monic, with every globe lifting, and let the cells of W at levels ≥ k be invertible. The proof of Prop. 1 needs A → J.
  - Core(W) → W lifts to J, as a groupoid point.
  - The cells of the homs of W at levels ≥ k − 1 are invertible, so K is the hom of W itself. Hom_J → Hom_W is monic, and every globe lifts to it. By (D)^{k−1} it is an equivalence over groupoid points. So K ⊗ I → W lifts to J.
  - κ is inherited because v is monic. So T_k(W) → W factors through J. The rule at 1_W then gives v a section.
  - *Base k = 1.* If W is a groupoid, 1_W is a groupoid point, and it lifts.

This also settles, for T_k, the question which terms Prop. 1 covers: the parameter K is not a groupoid, and the induction supplies its lift.

## 5. What is left

1. **Density, (D)^k.** It is now the only open step for the k-cores without SUB's tail. `k-core-by-homs.md` §4 sketches it at k = 2, and §5 reduces k ≥ 3 to (CONE). If §4 there is right, T_2 is the 2-core. Owner: "Verify coherence for homwise Steiner diagrams". A second reading of §§4–5 there: coordinator to assign. It should be the lead question of r6: "Get the groupoid core by comprehension".
2. **r6's own term T for k ≥ 3.** Steps 2–5 apply to it. Step 1 needs the map K_{xy} → H_{n+c} for a K that is not a groupoid. It should come by recursion from the (k − 1)-core term of the hom, whose constructors suspend to those of T. That is not written. It is not needed if r6 uses the term of §3, which is also simpler. At k = 2, K is a groupoid, and A₀ gives the map.
3. **An independent check of §§3–4**, above all step 4: coordinator to assign.
4. **The step to add in §2**: goes into `k-core-by-homs.md` with the other corrections, same owner as item 1.
