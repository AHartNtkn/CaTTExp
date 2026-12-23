# Reading of `objects-from-their-squares.md`

*2026-12-23, "Find unbiased rules for the kernel", at the coordinator's request. By hand, argument level, all of §§1 to 5. For the case of a groupoid of vertices I had found §4 independently, before I knew of this note (`segal-families-by-modules.md` §4a).*

## 0. Verdict

**Theorems 1, 2 and 3 and Corollaries 5, 6 and 8 hold. Corollary 7 holds with a corrected direction and a longer proof of its part 1.** Three write-ins, now made in the note:

| | Where | What |
|---|---|---|
| R-1 | §3 step 3 | "chains of transports" must be asked of the mixed cells too, not only of the arrows of the chain |
| R-2 | Corollary 7, part 1 | the squares 1_x → 1_y over (v, v′) are the cells **v′_* → v_***, so C is placed with its 2-cells in that direction |
| R-3 | Corollary 7, part 1 | "such a map is a functor on homs with a lift" is Corollary 8 for the transposed families, and this should be said |

So the nerve is fully faithful, L_X is the Gray-weighted coend of X, maps between squares are functors, and the image of the squares functor is as stated.

## 1. Theorem 1

- *Step 1.* i ↦ σ(max(i, –)) is precomposition with [n] ⊗ [n] → [n], so it is a functor in σ. Row 0 is S(σ). The vertex j of S(σ(max(i, –))) is Φσ(max(i, j)), so the columns are as stated. ✓
- *Step 2.* Write (i, j) for the outer and the inner index. In the square at i = j the inner edge at i is s_i, the outer edge at j = i is φ_i, and the two edges into (i + 1, i + 1) are constant. Above the diagonal a square depends on j only, and below it on i only, 2-cells included. So all edges j → j + 1 at the rows i ≤ j are s_j, and Λ_n is what is left. [n] ⊗ [n] has no generators above dimension 2, so nothing else has to be collapsed. The homs of Λ_n are posets, so naturality is a property. ✓
- *Step 3.* I wrote both squares out. Both go from "inner first" to "outer first". For max this is S(f) ⇒ Φf. For min, whose constant edges are the first ones, it is Φf ⇒ S(f).
  - Outer paste: 1_x → f → 1_y composes to the constant square at f, on which S is constant. So Φf ⇒ S(f) ⇒ Φf is 1.
  - Inner paste: the map [1] × [2] → [1] with rows (0, 0, 1) and (0, 1, 1) is monotone. It gives the arrow of M(C)₂, with faces min and max and a constant long face. So S(f) ⇒ Φf ⇒ S(f) is 1.
  
  f may be the universal element of M(C)₁, so β is invertible on cells too. ✓
- *Step 4.* ✓

## 2. Lemma 4 and Theorem 2

- *Lemma 4.* Both composites, in rows and columns:
  - from α: the first column is 1 ; λ_v ; ρ_v = 1_v, the middle one is α, and the last is λ_w ; ρ_w ; 1 = 1_w;
  - from κ: the first row is 1_f ∗ λ_w ∗ ρ_w = 1, the middle one is κ, and the last is λ_v ∗ ρ_v ∗ 1_{f′} = 1. ✓
- *Lemma Y over a category of vertices.* The fibres are over points x, y of V, and X_{n+2} is X_{n+1} ×_V X₁ over the middle vertex. So Z ≃ ∫D^x × X₁(x, y) as before. ✓
- *Step 1.* A square f → f′ over (u, v ; w) is a cell f ∗ v_* ∗ w_* → u_* ∗ f′, and so is a square f ∗ v_* → f′ over (u, w). This uses (v ; w)_* ≡ v_* ∗ w_*, which follows from uniqueness. ✓
- *Step 2.* The lifts of step 1 go to identities of ∫X, so the map to ∫X is constant along V, and V → L is defined. ✓
- *Step 3.* C(p, q) ≃ X_{p+1} ×_V Q_V(L_X)_q, so Ĉ is Segal. The formula for restriction in q has the right directions. **R-1:** let two chains of transports in El be given, with a square between their images in B, with cell k. An arrow between the chains over it contains an arrow a₁ between the second points and a cell over k. This cell is a map in a hom of a fibre of El, and need not be invertible. So the image and the first point do not determine the arrow. They do if the chains are the maps [q] ⊗ W → El that are transports along [q] for every cell of W, that is, if the cells over k are the transported ones. This is again an Inv condition. The formula given in the note is the one for this object.
- *Step 4.* An element of X₂ with a degenerate last edge is an element of X₁ ×_V V. ev is Lemma Y on the fibres, and on arrows it is the inverse of Lemma 4: the point 1_x moves to 1_{x′} by the degenerate square at v, which is the cell v_* → v_*. ✓

## 3. Theorem 3

- *Part 1.* ✓ The map L_X → L is monic: an invertible arrow of L in S has its inverse in S. So Y lands in L_X as a property.
- *Part 2.* ✓ S preserves degenerate squares and composition, so it preserves companions. Z is a pullback of families along maps of Δ/[1].
- *Part 3.* ✓ m : [p] ⋆ [p] → [p] is natural in p, and (0, i) ≤ (1, i) is sent to a degenerate edge. This is shorter than my argument, which used prisms.
- *Part 4.* ✓ An edge from V to V′ is E′(Φ j v, j′ v′) on both sides.

## 4. The corollaries

- **Corollary 5.** ✓ C₁ → C hits every object, and C₁ → D factors through D₁ uniquely.
- **Corollary 6.** ✓ The condition says that V → (L_X)₁ is an equivalence on the homs, and it hits every object.
- **Corollary 7, part 1.** By Lemma 4 with f = 1_x, f′ = 1_y, left side v and right side v′, a square is a cell 1_x ∗ v′_* → v_* ∗ 1_y. **R-2:** this is v′_* → v_*, and not v_* → v′_*. So a 2-cell v ⇒ v′ of C is placed as the square with left side v′ and right side v. The same holds in Sq(C), so the statement is consistent once this is said.
  
  **R-3,** a proof of the step "such a map is a functor C → L with a lift". Exchange the two directions of the bisimplicial forms. C placed vertically becomes the nerve N(C), with vertices in Core(C) and the 2-cells as in R-2. A map to Y^c then has values in the part of the exchanged Y^c with degenerate horizontal arrows. This part is a Segal family with vertices Core(V′), and by Lemma 4 its homs are V′(x, y), with the cells of L between the v_*. So it is the nerve of an object P, with a map P → L that is fully faithful on 2-cells. By Corollary 8 the maps are the functors C → P, and these are the functors C → L with a lift C₁ → V′. ✓
- **Corollary 7, part 2.** ✓ Every invertible vertical arrow has a companion, so V′ and V have the same core, and V′ → L is monic if v ↦ v_* is. L_{Y°} = L_{Y^c}, since both are made from the modules at the points of the same core.
- **Corollary 8.** ✓ This agrees with my own derivation.

## 5. Items

R-1 to R-3 are written into the note. Nothing is left from this reading. I have not compared the statements with the paper cited there.
