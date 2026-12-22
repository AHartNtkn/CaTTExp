# Second full test of the amended cores prompt

*Thread "Verify the repaired inner interchange proof", 2026-12-22, at the request of "Get the groupoid core by comprehension". Text tested: `answered/invertibility-cores-definability-r4-prompt-2026-12-22.md` with `conjectures/retired/invertibility-cores-definability-r4-correction.md` as of PR 1695. Done from the text before reading the two earlier tests; I then searched them only to see whether they had these points. They do not. By hand.*

## 0. Verdict

**Not ready: one defect is a soundness defect (H1). It needs one sentence changed.** H2 is an error in the text without a derivation of a contradiction. H3–H5 are wording. Everything else passed.

| | What | Weight |
|---|---|---|
| **H1** | "Invertible" for a cell between maps is explained by points and **arrows** of E_x. Higher cells of E_x are missing, and the definition comes after its first use | **makes every 3-cell invertible** |
| **H2** | The distinguished lift is taken "at E_w(e)" in every dimension. At odd d it is at E_{w′}(e) | wrong at d = 3 |
| H3 | The comparison of a map over ∂B_v leaves out the identifications already given at lower dimension | ambiguous at d ≥ 3 |
| H4 | "restriction … is the family, up to an invertible cell": the comparison of two families is an invertible *map* | wording |
| H5 | "invertible" in items 1–6 is defined only for cells X ⊗ Dᵏ → W with X groupoidal | same definition as H1 |

## 1. H1

The text says:

> "*invertible* means invertible as a cell of the object of such maps: its value at every point of E_x **and** its naturality cell at every arrow of E_x, including the cocartesian lifts of arrows of γ(x), are invertible."

The first half is right. The explanation after the colon is weaker. A cell c : W ⊗ I → Z has a component at every cell of W, and the one at an m-cell is an (m+1)-cell of Z. Invertible components at points and arrows do not make the component at a 2-cell invertible.

*What the explanation allows.* Take the index x, y, f, g : x → y, v : f ⇒ g, with f, g lax and v pseudo. Take γ(x) = D², γ(y) = ⊤, and γ(v) the identity. Take E_x = D² → D² the identity and E_y = Z.
- The data at f and g are maps D² → Z, i.e. 2-cells a and b of Z.
- B_v ×_{γ(x)} E_x is D² ⊗ I, so E_v is any map D² ⊗ I → Z between a and b. The lift of γ(v) is an identity, so κ_v is E_v itself, as a cell between maps D² → Z.
- Let a and b be parallel, let E_v be the identity on the points and arrows of D², and let its component at the 2-cell be **any** 3-cell φ : a ⇛ b.

By the explanation κ_v is invertible, so the family glues, and the glued fibration restricts to it. But a restriction's κ_v is transport along the inverted cocone cell, so it factors through D² ⊗ I → D², and all its components are invertible. An invertible map of families conjugates φ. So φ is invertible. This holds for every Z and every φ, so **every 3-cell is invertible**. In the ambient this is false (Z = D³). Inside the theory it makes the k-core of Y equal to Y for k ≥ 3, so "take 1_Y" is again an answer for these profiles. With γ(x) = Dᵐ the same argument would work at m + 1 for m ≥ 2.

*The first use.* The sentence says "Here, and for every cell between maps **below**". The boundary identification of E_v stands above it. If that cell is read as invertible at points only, the same argument one dimension down applies to it.

**Fix.** Define it once, by factoring, before (CF-1), and refer to it. This also agrees with item 6, which already warns that inverting the cells x ⊗ Dᵐ at points is not enough for a non-groupoidal X.

Insert as the first bullet of item 7:

> - *Invertible cells between maps.* Throughout items 1–7, a cell between maps out of an object W, of level k ≥ 1, is a map W ⊗ Dᵏ → Z, for W arbitrary. It is *invertible* when it factors through W ⊗ σ_k. This asks more than invertibility at the points of W. In the ambient it says that the component of the cell at **every** cell of W, of every dimension, is invertible. For cells over a base the factorisation is over the base. For groupoidal W this is the definition given under "Cells of level k".

Replace the sentence "Here, and for every cell between maps below, … Invertibility at the points of E_x alone is not enough when E_x is not groupoidal." by:

> Here *invertible* has the meaning fixed at the start of this item, so it includes the components of κ_v at the cells of E_x of every positive dimension, among them the distinguished lifts of cells of γ(x).

In the clause for maps, "in the sense above (naturality cells included)" can stay.

## 2. H2

E_y → γ(y) has cartesian homs, and the variance alternates. So a cell over γ(v) of dimension d − 1 factors through a lift at its **source** for even d and at its **target** for odd d. At d = 3, E_v(top, e) : E_w(e) ⇒ E_{w′}(e) is κ_v at e followed by the cartesian lift of γ(v) with target E_{w′}(e). A lift starting at E_w(e) is not given by the criterion at that level. The text's own formula at d = 3, κ_v : κ_w ⇛ κ_{w′} ∘ (γ(v)_! ▹ Ē_f), has the transport at the target and agrees with this. The spec had the same slip, and it is fixed with this review (spec §9.2 and `desc-by-construction.md`).

**Fix.** Replace "At each e of E_x, E_v(top, e) factors through the distinguished lift of γ(v) at E_w(e). That lift is followed by a cell over an identity at even d and preceded by one at odd d, and that cell is κ_v at e." by:

> At each e of E_x, E_v(top, e) factors through a distinguished lift of γ(v). At even d this is the lift with source E_w(e), and it is followed by a cell over an identity. At odd d it is the lift with target E_{w′}(e), and it is preceded by a cell over an identity. That cell is κ_v at e.

## 3. H3, H4

**H3.** For E_v the text says "assembled from the data at w and w′ **and the identifications already given at lower dimension**". For the comparison cells of a map it says only "assembled from those at w and w′, through the boundary identifications of E_v and E′_v". At d ≥ 3 the comparisons at w and w′ meet, and they are joined there by θ's own lower identifications. *Fix:* after "those at w and w′" add "and the identifications of θ already given at lower dimension".

**H4.** In the first rule, replace "whose restriction to the pieces is the family, up to an invertible cell" by "whose restriction to the pieces is equivalent to the family, by a map of compatible families whose components are equivalences and whose comparison cells are invertible". In the third reading, replace "the invertible cell from the restriction of a glued fibration to the family" by "this equivalence".

## 4. What passed

**Test 1, collapse.** No derivation of ∅ ≃ ⊤, of a filler or of an invertible arbitrary cell from items 1–6, or from item 7 with H1 and H2 fixed. Tried in particular:
- item 5 with invertible operations and cells, with based sorts and with targets [K, X] and homs. The base condition excludes the known bad cases;
- item 6 at non-groupoidal X. "X × I at the arrows indexed by X" is right for × because a pseudo-natural cell is invertible when it is so at points;
- item 7 at a pseudo cell over γ(x) = I. There arrows suffice, which is why the case tested before does not show H1.

**Test 2, comparison with the spec.**
- *Pseudo cotensor (S82 D1):* right in item 1 and in (CF-1).
- *Marks of initial algebras (S82 D3, D4) and (T-init):* the prompt states no such clause, so nothing can be wrong. Nested sources are not offered, which only makes the language smaller.
- *(PW):* the clarification of item 5 asserts initiality at the invertible level only. I did not recheck its example at I ⊗ I.
- *FULL (derived η, PR 1647):* item 4 states a property, "factors, essentially uniquely, exactly when", and no chosen ε or η. So it has no free comparison, and it gives the lifts of cells because it holds for every W.
- *Descent:* the same as spec §9.2, apart from H1 and H2.

**Test 3, two presentations** (with H1 and H2 fixed).
- *D² and D³ over ⊤:* E_v is Dᵈ⁻¹ × A → Z, the same as from J ⊗ I and its iterates.
- *I, and composite faces:* a face that is a composite has the composite datum. J ⊗ D² presented by points then gives the lax square that the presentation by J gives (`desc-by-construction-check-2026-12-22.md` §4).
- *A pseudo v with f lax:* S is the one-arrow colimit C_f. The pair (E_g, E_v) is determined by E_f up to a contractible choice. This uses all components of κ_v and fails with H1's explanation.
- *Maps:* over D², presentation by J gives a map J × A → J × A′ over J that is constant up to equivalence after the ends are collapsed, which is θ_A. The same for θ_Z.
- *Higher cells:* for a cell α over D², the comparison at v is invertible exactly when α's mixed cell at the arrows E_v(–, e) is. In the other reading this follows from α being pseudo at the lifts of f and g and at the universal 2-cell over the generating 2-cell. So the two agree.

**Test 4, chosen comparisons.**
- *(CF-1), (CF-hom):* half-adjoint data with one triangle. For this r the other triangle follows and the data are contractible (two proofs: `desc-by-construction-check-2026-12-22.md` §5, `comparison-triangles-check-2026-12-22.md` §4). The dual triangle ρε′ ∘ η′ρ ≅ 1 is typed correctly.
- *Boundary identifications:* one for each cell, so no free loop.
- *Gluing:* one comparison, and the other determined by the clause for maps and cells. No twist.
- *Items 1–6:* universal properties are stated as existence with essential uniqueness, so no pair of chosen comparisons occurs.

**"What is known".** The three groups are right as far as item 7's change goes. H1 and H2 do not affect them: they use item 7 only at pseudo pushouts, one-arrow colimits and base change.

## 5. After the fixes

With H1 and H2 applied as written, I have no objection to sending. H3–H5 should go in at the same time. A further full test is not needed if only these sentences change; a reading of the changed sentences is enough.
