# Reading of `joined-cells-and-orientals.md` §§1 to 4b

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. Read against today's sheet, `directed-classifier.md`, `literature-rows-written-out.md` §3 (Theorem 5, Proposition 5a) and `objects-from-homs.md` (Lemma G). The cited papers were not reopened.*

## Verdict

| Part | Verdict |
|---|---|
| §1, Lemma 2 | **holds** |
| §1, Lemma 3 | **holds**. Both places the author named hold (J-1 is a citation) |
| §1, Theorem 1 and its Corollary | **hold** |
| §2, Theorem 4 | **holds** (J-2 on the comparison with Street) |
| §3, Theorem 5, steps 1 and 2 | **hold**, with one lemma to cite (J-3) |
| §3, Theorem 5, step 3 | existence **holds**. Uniqueness is **shown only for chains c of length ≤ 1**. For longer c it is not shown (**J-4**) |
| §4, Theorem 6 | **holds, given Theorem 5** |
| §4 against 5a and Bénabou | **yes**, for each n and in dimension 2 (§4 below) |
| §4a, Theorem 7 | **holds** |
| §4b, Theorem 8 | **holds** |

So part one stands. Part two stands except for the uniqueness half of step 3 of Theorem 5, which is the step the author expected trouble at. Theorem 6 for all n at once, and with it the Δ-family, waits on it. Theorems 7 and 8 do not use it in dimension 2.

## 1. Part one

**Lemma 2** ✓.
- *Step 2.* A map F(E⁽ᵈ⁾) → Y into a d-category is a, b, d, g, h with two maps E⁽ᵈ⁾ → Hom_Y(a, a) and E⁽ᵈ⁾ → Hom_Y(b, b) with fixed ends. The homs are (d−1)-categories and L_{d−1}E⁽ᵈ⁾ ≃ ⊤, so both maps are constant: two paths (d then g) ≡ 1 and (h then d) ≡ 1. By (eqv), (b, d, g, h, the two paths) is contractible over a. ✓
- *Step 3.* For d ≥ n, maps E⁽ᵈ⁺¹⁾ → Y are points, compatibly in d, because the inclusions send the source of ⟦D¹⟧ to a. ✓

**Lemma 3** ✓.
- *Step 1, the pushouts.* They collapse D_{k+1} → D_k, which is not the same as inverting. Into targets where those cells are invertible, (eqv) makes it the same: precomposition with D_{k+1} → D_k is an equivalence onto the maps with invertible top cell. So T has the stated universal property. ✓
- *One localisation is enough* ✓. Lemma G applies to any monic H → M through which every cell of the source lifts. So the fibre map into L factors through L′. The pushout property then gives L → L′. Both composites with L′ → L agree with the identity on x ↓ X, so L′ → L has a section and is invertible.
- *Constancy through the classifier* ✓.
  - The homs Fun(T(y), T(y′)) are (n−1)-categories, and every point of B is merely a T(y). So B is an n-category.
  - The classifying map X → B therefore factors through L_n X ≃ ⊤, and T is pulled back from a point.
  - In step 3 both composites are maps of fibrations whose fibres are (n−1)-categories, by step 1, so step 1 applies to them.
- **J-1.** The "n-core" is (k-core) at k = n. That rule is stated for k ≥ 2. At n = 1, which Theorem 1 uses (Lemma 3 at n + 1 = 1), it is Core(L), by (core-grpd). The §5 table should list (core-grpd) for this case.

**Theorem 1** ✓.
- The induction on m uses Lemma 3 at n + 1 for every n, which is the hypothesis at m.
- The step from |H_σ| ≃ ⊤ to "merely inhabited" holds: H_σ → ‖H_σ‖ factors through |H_σ| ≃ ⊤.

## 2. Theorem 4

✓.
- The two cases of arrows into 1 + n are exhaustive and unique.
- The laws of o and t give exactly the compatibility with transport along 1 + f, and (1 + f) ∘ δ = δ ∘ f gives the compatibility along δ.
- Uniqueness of the map out of P is by recursion on n.

**J-2.** ⊤ ⋆ X is defined here as the Gray cylinder with one end collapsed. Street's orientals are iterated *joins*. In augmented directed complexes the two have the same basis (1 + X_k + X_{k−1}). Their differentials agree up to the signs that pick the lax or the oplax side: d(cone x) = cone(dx) ± x for dim x ≥ 1, and d(cone v) = v − o for points v. So the identification holds. Cite it as this computation, or as the join of Ara and Maltsiniotis (*Joint et tranches pour les ∞-catégories strictes*), rather than only as the free-algebra paper.

## 3. Theorem 5

**Steps 1 and 2** ✓.
- The cone preserves colimits over the simplices of N(P). Their index category has the empty chain, the word "0", as a first object.

**J-3.** Step 2 inverts the top cell x at a degenerate c, and then claims that the top cell x ⊗ ι at 0c is inverted too. That needs the lemma "in X ⊗ I, the cell x ⊗ ι is invertible when x is". It is true:
- x ⊗ ι is the naturality cell of the universal transformation at x.
- Naturality cells paste along composites, and they are identities at identities.
- So the cells at x and at x⁻¹ are mutually inverse, up to the cells at the witnesses.
- (cells) finishes this coinductively.

Cite it, or prove it in one paragraph.

**Step 3, existence** ✓.
- μ is a map: ∧ sends both paths of the square I ⊗ I to ι, and the 2-cell to an identity. Its unit laws hold, and it respects both collapsed ends.
- The canonical map out of Q factors through ⊤ ⋆ Rⁿ⁻¹, by the earlier pairs.

**Step 3, uniqueness: J-4.** The argument says that around the 2i + 1 copies of φ in the boundary of ψ, "all cells are identities up to ≡, by the earlier pairs". So a ψ is a path z^{i+1} ≡ z^i.
- *Checked by hand for c empty* (the n = 0 example): ψ is m ; m ≡ m.
- *Checked by hand for c of length 1.* Take ψ = 0001 and φ = 001 : a ⇒ a. The four 2-faces are d₀ = d₁ = d₂ = φ and d₃ = 000, which is an identity. The 3-cell is
  ```
  023 ∘ (012 * 23)   ⇛   013 ∘ (01 * 123)        that is        φ  ⇛  φ ∘ (1 * φ)
  ```
  Every whisker (01, 012) lies in the block of zeros and is an identity. So z ≡ z², and z ≡ 1. ✓
- *Not shown for c of length ≥ 2.* ψ = cone(x) with x = 0²ⁱc.
  - One copy of φ is the base x. Its whisker is the cone on the first vertex, 00, an identity. ✓
  - The other 2i copies are cylinder cells (d_{m−1}x) ⊗ ι. In the Gray cylinder these are pasted along, and whiskered by, base cells z ⊗ 1 for lower faces z of x.
  - Such a z can be a word c″ or 0c″, which has at most one zero, so no earlier pair makes it an identity.
- *Why this matters.* If a copy is whiskered by a cell w that is not invertible, the relation is among the whiskerings w * z. Then it does not reduce to z^{i+1} ≡ z^i.
  - What has to be shown is that z ↦ W⁻(z) · W⁺(z)⁻¹ is monic. Here W^± are the composites of the whiskered copies on the two sides.
  - With identity whiskers it is z ↦ z, and it is monic.
- *The first case to compute* is ψ = 000c₁c₂ (dimension 4, i = 1).
  - If its whiskers are identities, or the same on both sides, the general pattern should follow from the cone description: whiskers of (d_{m−1}x) ⊗ ι come from ∂x ⊗ 1.
  - If they are not, uniqueness needs another route. One is Harpaz's: show that the inclusion ⊤ ⋆ Rⁿ⁻¹ → Rⁿ has the canonical retraction as an inverse, by a transformation built from the connection, and check that its components are invertible.
- *The statement itself is likely true.* Harpaz's quasi-unital theorem is the (∞,1) case. What is missing is the proof for higher cells.

## 4. Theorem 6, and the comparisons

**Theorem 6** ✓ given Theorem 5. R keeps colimits, and C_k is the colimit of the Δ([k], [n]) over ∫C.

**Against 5a, for each fixed n** ✓.
- Let B carry ⋆^{≤n}.
- A map R(A, K) → B is a map O(k+1) → B for each chain, compatible with faces and degeneracies.
- *Compatibility with one degeneracy* is a path to the degenerate cell. That is x_{k,{i}}.
- *Composites of degeneracies.* In a colimit over ∫C, compatibility with a composite of degeneracies is one more path for each way of factoring it, coherently. Its data are indexed by the set S of places, and that is x_{k,S}.
- *Dimensions above n + 1* are contractible in B.
- So maps R(A, K) → B are exactly the structures of 5a's signature at that n. 5a is the bounded finite presentation of R(A, K), as the note says.

**Bénabou in dimension 2** ✓.
- At n = 2 with K a set, the above and Theorem 5 of `literature-rows-written-out.md` give the normalised lax functors of Bénabou, with e invertible.
- Theorem 7 gives all of them:
  - *N_u is a simplicial set.* Downward closure is kept, and the new U of φψ is that of ψ after φ.
  - *It is the Duskin nerve of A_u.* In A_u the only 2-cells into a new identity are identities, so a new edge forces its sub-edges to be new.
  - *The 3-simplex (1_x, 1_x, g) with U = {[0,1], [1,2]}.* Its faces are d₃ = e, d₁ = c(1_x, g), and d₀, d₂, which are degenerate. So it gives the left unit law, as stated.
  - So maps out of R_u are Bénabou's lax functors, e included. ✓
- This uses Theorem 5 only in dimension 2, where J-4 does not arise: the words there have length ≤ 4 and c has length ≤ 1.

**The bullet on chapter 9** (degenerate chains add nothing). This also needs that a face of a non-degenerate chain is non-degenerate. It holds when there are finitely many chains: gf = 1 with f, g not identities would give the chains (f, g, f, g, …) of every length. Say so.

**Theorem 8** ✓.
- Ch(x, y) has sets as homs when K is 1-truncated, so the laws on B are equalities.
- κ is independent of how it is built, by the usual coherence for lax functors. Lists use only c, and empty lists use e.
- The splitting w = (w₁, w₂) along the last arrow of w′ is unique, and Φ(φ) has the right type.
- Existence of the map of fibrations from its values on u, m, c and e is the first-structure property, applied to the classifier of maps between the two families.
- *For A = K = ⊤:* end-preserving maps of [k], reversed, are the finite ordinals with all maps. So the hom is Δ₊, the hom of the walking monad. ✓

## Items

| Item | Owner |
|---|---|
| J-4: uniqueness in step 3 of Theorem 5 for chains c of length ≥ 2. Compute ψ = 000c₁c₂, or prove it another way | "List wanted results from the literature" (author) |
| J-3: the lemma that x ⊗ ι is invertible when x is | the same |
| J-1, J-2, and the bullet on chapter 9: citations and one sentence each | the same |
