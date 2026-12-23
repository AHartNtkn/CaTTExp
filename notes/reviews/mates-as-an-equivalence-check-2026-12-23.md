# Check: Theorem 14, §3.2 of `filtered-colimits-finality-lax-adjoints.md`

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request. Argument level. Against `objects-from-homs.md` §3, `conventions.md` §3.1, and Theorem 4.3.6 of Abellán, Gagna and Haugseng, arXiv:2404.03971 (AGH).*

## Verdict

**Theorem 14 holds, given one construction that is not on file (N-1):** the groupoids E_m have to form one family over Δ, and Δ is not a groupoid.

| Question | Answer |
|---|---|
| Left and right | **the right way round** (§1) |
| Hypotheses of Theorem B: Segal, and groupoid fibres | **hold** (§2) |
| Are the homs groupoids? | **yes**, by taking cores and not by the restriction to adjoints (§2) |
| E_m maps to both, naturally, and is Segal | **right** for each m and each φ (§3) |
| E_• as a family over Δ | **missing**, N-1 (§4) |

## 1. Orientation

- (A, [m] ▸ C) is a chain of m lax transformations, a map A → C/[m], and ([m], A ▸ C) one of oplax ones, a map A → [m]\C. ✓
- Lax goes with right adjoints and oplax with left adjoints, as in Theorem 13 (corrected) and AGH. ✓
- *The value c_{min(i, j)}.* Take i < i′ and j = i′ → j′ = i. The four corners are c_i at (i, i′), c_{i′} at (i′, i′), c_i at (i, i) and c_i at (i′, i). "Second factor first" is c_i → c_i → c_i, the identity, and "first factor first" is c_i → c_{i′} → c_i, which is l ; r. So the square is 1 → l ; r, a unit, with l : c_i → c_{i′} left adjoint. ✓
- For m = 1, with j read in [1]ᵒᵖ, this is the E° of §3.1: the edges i = 0 and j = 1 there are the inverted ones here. A map that inverts an edge factors through its collapse, so "inverted" and "constant" are the same data. ✓

## 2. Theorem B

- *The fibres.* X_m is the groupoid of maps A → R_m, that is, the core of the object of such maps. So its cells are cells of type ≡ whatever R_m is. ✓ The homs X₁(F, G) are lax transformations with **invertible** modifications between them, as the text says. Restricting to adjoint components makes nothing invertible: the restriction is a full sub-groupoid.
- *Segal.* [m] is glued from m arrows at points, – ⊗ – preserves this in each variable, and "every component is a right adjoint" is closed under composition. ✓
- *Core.* Theorem B gives the completion of X₀, the groupoid of maps A → C. An invertible lax transformation is |c| for a cell c : F ≡ G, and its components are adjoints. So X₀ is complete already, and the objects are the maps A → C. *One line to add.*
- *The direction.* R_• is written backwards, so its realisation is the opposite of Lax(A, C)ʳ. ✓

## 3. The object E_m

- *Restriction to i ≤ j* ✓. The pairs i ≤ j form a staircase in [m] ⊗ [m]ᵒᵖ. All its arrows in j are inverted, as j, j′ ≥ i. Collapsing them, row by row from j = 0 up to j = m, leaves the row j = m, a copy of [m]. The comparison is the projection (i, j) ↦ i, and this is natural in φ, which the inclusion of the row is not. ✓ The same for i ≥ j.
- *Naturality in φ* ✓. min commutes with monotone maps. If φ i = φ i′ the square goes to the unit of an identity.
- *Segal for m = 2* ✓. The squares of [2] ⊗ [2]ᵒᵖ, by the steps in i and in j:

  | i | j | Square |
  |---|---|---|
  | 0 → 1 | 1 → 0 | unit of the first adjunction |
  | 1 → 2 | 2 → 1 | unit of the second |
  | 0 → 1 | 2 → 1 | arrows in j inverted, determined by its edge at j = 1 |
  | 1 → 2 | 1 → 0 | arrows in i inverted, determined by its edge at i = 1 |

  The two units meet at (1, 1), so E₂ ≃ E₁ ×_C E₁. The square for 0 < 2 is η₀₁ · (l₀₁ η₁₂ r₁₀), the unit of the composite adjunction. ✓
- *The last step* ✓. An equivalence for m = 0 and m = 1 is one for all m, by Segal.

## 4. N-1: a family over Δ

Theorem B asks for a cartesian fibration ∫X → Δ, and an equivalence of two of them.

- *For L_• and R_• it is there.* L_m is a sub-groupoid of the maps from [m] to the **fixed** object C/A, and R_m one of the maps from [m]ᵒᵖ to the fixed object A\C. So both are nerves, and a nerve is a last structure over Δ, made from the tautological family of ordinals.
- *For E_• it is not.* In ([m], A, [m]ᵒᵖ ▸ C) the variable m stands on both sides of A, and there is no fixed object of which E_• is the nerve. The note gives E_φ for each φ, compatible with composition. This is a functor for each chain of arrows of Δ that is written down, and not yet a family.

*A route.*
1. Let P → Δ be the family of ordinals and Pᵒᵖ → Δ that of the opposite ones. Take P ⊗ A ⊗ Pᵒᵖ, and invert every mixed cell between a cocartesian lift in P or in Pᵒᵖ and a cell of the other factors. Call it T. It lies over Δ × Δ.
2. *Claim:* T → Δ × Δ is a covariant fibration with the fibres [m] ⊗ A ⊗ [n]ᵒᵖ. Over one arrow φ of Δ, P is the mapping cylinder of φ, glued from [k] × ⟦D¹⟧ and [m]. The tensor with M preserves the gluing, and inverting the mixed cells turns ([k] × ⟦D¹⟧) ⊗ M into ([k] ⊗ M) × ⟦D¹⟧. So over an arrow T is the mapping cylinder of φ ⊗ M. For the whole base one glues, by (effective) at →.
3. The maps from the fibres of T to C, with the arrows over Δ × Δ that are restrictions, form a cartesian family of groupoids. Pull it back along the diagonal Δ → Δ × Δ. The conditions on θ are properties, so E_• is a full sub-family.

*Status:* a sketch, **unread**. Step 2 for the whole base is what has to be proved. The same lemma, a fibrewise ⊗ for families over a base that is not a groupoid, is close to C1 in §4.4 of `objects-from-homs.md`, which needs n ↦ X_n ⊗ [n] over Δ. So it is worth stating it once, for any two families over any base.

## 5. All modifications

*"What is left" can be made smaller.* The two sides exist already with all modifications as 2-cells, by **Theorem A** of `objects-from-homs.md` and without Segal families:
- Lax(A, C)ʳ is L_S for L := A\C and S the arrows whose components are right adjoints. A\C has the maps A → C as objects, lax transformations as arrows and modifications as 2-cells.
- Oplax(A, C)ˡ is L_S for L := C/A, in the same way.

S is a property, contains the identities and is closed under composition. ✓ Only the *equivalence* of the two, which reverses arrows and 2-cells, waits for homs that are categories. This also gives a definition of both sides in Theorem 14 that does not depend on Theorem B: take the invertible 2-cells only.

## Items

| Item | Owner |
|---|---|
| N-1: E_• as a family over Δ, from §4 or in another way | "Check the strict inner interchange proof" |
| The line on the core (§2), and Theorem A in "What is left" (§5) | the same |
| The equivalence with all modifications, AGH 4.3.6 | the same, after §4 of `objects-from-homs.md` ("Extend classifiers and fibration colimits") |
