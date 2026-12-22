# Check of the cores r4 correction note (collapse test)

*2026-12-22. Subject: `conjectures/retired/invertibility-cores-definability-r4-correction.md` ("the note"), read as an amendment of `conjectures/answered/invertibility-cores-definability-r4-prompt-2026-12-22.md` ("the prompt"). Compared with spec §9.2 as merged in PR 1639 (and PR 1644), `desc-by-construction.md`, the response `conjectures/answered/invertibility-cores-definability-r4-analysis-2026-12-22.md` and its check `reviews/invertibility-cores-r4-response-2026-12-22.md`, and the heads r5 correction (c3e137b5) with `reviews/heads-r5-correction-check-2026-12-22.md` and the post-send list in `conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md`. By hand, at argument level. This is the collapse test of `conjectures/README.md`.*

## 0. Verdict: READY WITH FIXES

| Test | Result |
|---|---|
| 1. Collapse from the amended text | **Collapses as worded**, by a new route at a *pseudo* index 2-cell over a non-constant diagram (§1.1). The cause: the note replaces the whole d ≥ 2 bullet, which also held the definition of κ_v, and its "naturality cell of E_v at the top cell" reads most naturally as E_v's value there, not its vertical part. Fix 1 closes it. With Fix 1, no collapse found in any of the presentations tried (§1.2–§1.6). |
| 1a. Two presentations | D² (two ways), D³ (two ways), I (three ways), the lax square with composite boundaries (two ways), J ⊗ D² over a non-point base, a pseudo 2-cell: **all agree** under the corrected clause (with Fix 1 where κ_v matters). |
| 2. Against spec §9.2 | The datum E_v and the d = 1 comparison match. **Dropped:** the definition of κ_v (Fix 1); "up to invertible cells" on the faces (Fix 2). The maps clause is consistent (§2.3); one reading the response uses is not stated (Fix 4). |
| 3. "Known" claim | **Inaccurate in its reason**, though the conclusion holds. Two Known items are claims that a structure satisfies all of item 7, not derivations from it at dimension ≤ 1 (§3). Fix 3. |
| 4. Self-containment | **Passes.** The grep returns nothing; no project history (§4). |

Fix 1 is required. Fixes 2–4 should be applied. Fixes 5–6 are optional.

## 1. Collapse attempts

Throughout, "the clause" is the note's corrected clause: for an index cell v of dimension d ≥ 1 from x to y, B_v := γ(x) ⊗ Dᵈ⁻¹, and E_v : B_v ×_{γ(x)} E_x → E_y over γ(v), with faces the data at the boundary. The note's readings (R-a) and (R-b) are taken as part of the amended text.

### 1.1 A collapse of the note as worded (pseudo 2-cell, γ not constant)

Take the index (x, y, f, g : x → y, v : f ⇒ g), with f and g lax and v pseudo. Put γ(x) = ⊤, γ(y) = I, γ(f) = 0, γ(g) = 1, and γ(v) = the arrow u : 0 → 1 of I (a 2-cell between maps ⊤ → I is a map ⊤ ⊗ D¹ → I). The colimit S is the triangle with invertible filler. Take the identity fibration of S, or the product fibration S × A → S.

Restriction (the note's reading (R-a)) gives E_x = A, E_y = I × A, E_f and E_g the inclusions at 0 and 1, and E_v : D¹ × A → I × A over u, the map (t, a) ↦ (t, a). Its value at the top cell of D¹ and at a is (u, 1_a), which lies over u and is not invertible.

The note says: "at d ≥ 2 the naturality cell κ_v of E_v at the top cell of Dᵈ⁻¹ is invertible". E_v is a map, not a transformation, so the only cell of E_v "at the top cell of Dᵈ⁻¹" that the amended text names is E_v(top, e). The definition of κ_v as a vertical part was in the bullet that the note replaces ("It is the vertical cell obtained by factoring E_v through the cocartesian (distinguished) lift of γ(v) … target at odd d"), so it is gone. On this reading (R-a) makes (u, 1_a) invertible. At A = ⊤, u itself is invertible, so 1_I factors through σ₁ (item 6), σ₁ has a face section, and I ≃ ⊤. Gluing ∅ → ⊤ over I by the unchanged d = 1 clause then gives ∅ ≃ ⊤, as in the note's own argument.

With the spec's definition, κ_v is the vertical part: (u, 1_a) is the cocartesian lift of u at (0, a), followed by the identity of (1, a), so κ_v = 1 and the mark holds. Over a point the two readings agree, because γ(v) is an identity there. That is why the D² tests miss this. **Fix 1** restores the definition.

A reader could guess the intended meaning from "compares" language elsewhere, but the note uses none. The prompt says that structures must interpret the items as written, so this has to be closed in the text.

### 1.2 D²

- *Walking 2-cell, all lax, γ = ⊤.* Data: A, Z, a, b : A → Z (d = 1: E_x → ⊤ ×_⊤ Z), and E_v : D¹ × A → Z with faces a, b. So the data are maps A × D¹ → Z.
- *Suspension pushout* (J ⊗ I) ⊔_{J ⊔ J} (⊤ ⊔ ⊤), *with J ⊗ I the lax colimit of 1 : J → J.* Only d ≤ 1 cells, pseudo at the pushout. The pushout identifies the restrictions over J ⊗ {0}, J ⊗ {1} with J × A, J × Z. The arrow datum is any map J × A → J × Z over J, that is a map A × J → Z.
- **Agree.** Same ends at the two vertices of J. This is the note's own check; I confirm it.
- *Maps of families* (S has lax cells, so maps are cocartesian and all comparisons invertible). First way: θ_A, θ_Z, invertible comparisons along f and g, and an invertible comparison along v between E′_v ∘ (D¹ × θ_A) and θ_Z ∘ E_v, compatible with those at f, g. Second way: cocartesian maps J × A → J × A′ and J × Z → J × Z′ over J (so a map J → Fun(A, A′) sending the arrow to an invertible one, and likewise for Z), and an invertible comparison of maps J × A → Z′. Both are an invertible square in the cartesian Z′^A with sides E_v and E′_v. **Agree.**

### 1.3 D³

- *From the 3-cell index* (x, y, f, g, α, β : f ⇒ g, Ξ : α ⇛ β), all lax, γ = ⊤. Data: a, b : A → Z; E_α, E_β : D¹ × A → Z with faces a, b; E_Ξ : D² × A → Z whose restrictions to the two 1-faces of D² are E_α, E_β. So the data are maps A × D² → Z.
- *As a quotient of D² ⊗ I*, D³ = (D² ⊗ I) ⊔_{D² ⊔ D²} (⊤ ⊔ ⊤), with D² ⊗ I the lax colimit of 1 : D² → D². The ends are D² × A and D² × Z, and the arrow datum is any map D² × A → D² × Z over D², that is A × D² → Z.
- **Agree.** The old clause would have given A ⊗ D² → Z from the first.
- At d = 3 over a point κ_Ξ is E_Ξ at the top cell, by either reading, so this test does not see §1.1 either.

### 1.4 The arrow I

- *Lax colimit over one arrow*, γ = ⊤: A, Z and any map A → Z.
- *As Σ⊤* = (⊤ ⊗ I) ⊔_{⊤ ⊔ ⊤} (⊤ ⊔ ⊤): the same, since the pushout is trivial.
- *As the walking 2-cell with v pseudo* (f, g lax, γ = ⊤). Its colimit is D² localised at the top cell, which is I by collapse. Data: a, b, E_v : D¹ × A → Z with κ_v = E_v invertible, i.e. a, b and an invertible pseudo cell a ≅ b. This is equivalent to one map A → Z. **Agree.**
- *As a quotient of J ⊗ I.* Collapsing J in J ⊗ I is the localisation σ₁ ⊗ I (item 6), not a finite colimit, so item 7 does not compute it. The colimit quotients of J ⊗ I that item 7 sees give D² (both ends collapsed) or a lax cone (one end), not I. Not relevant.

### 1.5 Presentations that might disagree

- *Lax square with composite boundaries.* Index (x, m₁, m₂, y; f₁ : x → m₁, g₁ : m₁ → y, f₂ : x → m₂, g₂ : m₂ → y; v : g₁f₁ ⇒ g₂f₂), all lax, γ = ⊤. Its colimit is the lax square I ⊗ I. Data: A, M₁, M₂, Z, four maps, and E_v : D¹ × A → Z between the composites. The second way, as the lax colimit of 1 : J → J: E_x over J is a map t_x : A → M₁, E_y over J is t_y : M₂ → Z, and any map E_x → E_y over J has ends f₂-like and g₁-like maps and a vertical natural transformation between t_y ∘ (end at 0) and (end at 1) ∘ t_x, i.e. a map A × D¹ → Z. **Agree**, up to the orientation of v. The note does not say what "the data at the source and target of v" is when the source is a composite. The natural reading (composite of the pulled-back data) works. **Fix 5** (optional) states it.
- *Base that is not a point* (the case that broke part (b) of the first heads wording). γ constant at J, v an unmarked 2-cell, fibre ⊤ (E_x = J). The clause gives E_v : (J ⊗ D¹) ×_J J = J ⊗ D¹ → E_y over the projection. Second way: J ⊗ D² = J ⊗ ΣD¹ = (J ⊗ D¹ ⊗ I) ⊔_{J⊗D¹ ⊔ J⊗D¹} (J ⊔ J), since ⊗ preserves colimits in each variable, and the arrow datum over the lax colimit of 1 on J ⊗ D¹ is any map J ⊗ D¹ → E_t over the projection to J. **Agree**, lax in the base. A cartesian J × D¹ would not.
- *Pseudo 2-cell over a point.* §1.4: agrees. *Pseudo 2-cell over a non-point diagram:* §1.1: agrees with Fix 1, collapses without it.
- *Pseudo colimits (base change).* Unchanged by the note. The note's reading (R-b) is what makes the D² comparison legitimate, and it is stated.

### 1.6 Fillers and marks

I tried to get a filler between arbitrary parallel cells, or an inv mark on an arbitrary cell, from the maps-and-cells clause with the new data. All comparison cells of glued maps are invertible: along every cell when S has a lax cell, and along pseudo cells, which are then all the cells, otherwise. So the shape of the comparison along v (Gray or cartesian) cannot add or remove data: an invertible lax transformation has invertible naturality cells. No route found. With Fix 1 the only inv marks the clause imposes are on vertical parts at pseudo v, which restrictions satisfy (§1.1).

## 2. Comparison with spec §9.2 (PR 1639)

### 2.1 The datum

The note's E_v : B_v ×_{γ(x)} E_x → E_y over γ(v), "any map", and "Over a point, E_v is a map Dᵈ⁻¹ × E_x → E_y" match the spec's definition and step 3 word for word in substance. The note's sentence "So E_v is lax along the base γ(x) and pseudo-natural along the fibres" matches step 3. The note does not say that the vertical naturality cells are invertible *because* they lie over degenerate cells of the pullback, but that follows from the domain and need not be stated.

### 2.2 Face restriction

Spec: E_v "comes with invertible cells identifying its restrictions along B_w, B_{w′} → B_v with E_w and E_{w′}". The note: "whose restrictions to the two faces of Dᵈ⁻¹ are the data at the source and target of v". Two differences:
- "are" is a strict equation. The prompt's language says universal properties are "witnessed by maps and invertible higher cells, never by strict equations". This should be up to given invertible cells, as in the spec and in the prompt's own d = 1 bullet ("commuting up to invertible cells").
- At d = 1, D⁰ has no faces. The sentence should be limited to d ≥ 2 (at d = 1 the boundary data are E_x and E_y, already in the domain and codomain).

**Fix 2.**

### 2.3 The pseudo comparison, d = 1 against d ≥ 2

- d = 1: spec "the pullback comparison is inv"; note "the map itself is an equivalence". Same.
- d ≥ 2: spec defines κ_v as the vertical part of E_v on the top cell, through the distinguished lift, followed (even d) or preceded (odd d) by a cell over an identity; at d = 2 κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g; at d ≥ 3 by the boundary comparisons and the CF-hom lifts, at the target for odd d. The original prompt had the same definition in the bullet the note deletes. The note keeps only the spec's first sentence ("the naturality cell of E_v at the top cell of Dᵈ⁻¹"), whose meaning in the spec is fixed by the sentences after it. **Dropped side condition; Fix 1.**

### 2.4 The maps-and-cells clause

- The prompt's clause (cocartesian maps and cells when S has a lax cell; all comparisons invertible; mixed cells of higher cells invertible at every universal cell; comparisons along pseudo cells invertible) matches DESC_{k+1}'s side condition and the spec's componentwise reading of Fib(S)'s cells. Unchanged by the note, and nothing in it depends on the old E_v.
- "Compatible with the family's own κ's" now points to the corrected comparisons. That is right once κ_v is defined (Fix 1). Without Fix 1 it points to an undefined or wrong object.
- The spec states the comparison of a map θ along v as a cell between E_v and E′_v over B_v with sides π_v*θ_x and γ(v)*θ_y. The note leaves this implicit. Since all such comparisons are invertible (§1.6) this cannot cause a collapse. **Fix 6** (optional) states it.
- The response uses one reading of the maps clause that the note does not list: restriction of a cocartesian map over S is a cocartesian map of families (with invertible comparisons), and gluing and restriction are inverse on cocartesian maps (response §1, second bullet; §2). The note says "the argument above uses both" readings, but the argument also uses this one, in (3). This is the spec's DESC_{k+1} with DESC-cc. **Fix 4.**

### 2.5 Other spec conditions

- CF-1's half-adjoint triangle τ_ℓ (PR 1644) is a datum in the kernel because the kernel's ℓ is data. The prompt says "has a left adjoint", which is a property, so no free-data hole of the FULL kind arises. Nothing to fix.
- The note's sentence on the marked cotensor repeats item 1's definition of the pseudo cotensor. Harmless and consistent with the spec's "defined by its maps".
- The deleted bullet also said "In particular, the maps at lax arrows need not preserve cocartesian arrows." The new clause's "any map" covers this. It may be kept for clarity (in Fix 1's text).

## 3. The "Known" claim

The note: "Every result listed under "Known" in the question either does not use item 7 or uses it only at index cells of dimension at most 1".

| Known item | Use of item 7 |
|---|---|
| Groupoid core; image terms; (A1), (A2); (DET_d) sufficiency; candidate terms T_p, B_k and their rules in M_{≥1}; relative necessity; limit-type obstruction | none |
| Gluing lemma | gluing over a pseudo pushout W ⊔_V K (index cells of dimension 1, pseudo) |
| Low-cut reduction | the gluing lemma only |
| Lattice-weight theorem | base change over the pseudo pushout BʳN ⊔_* BʳN |
| **"Density is not provable … from items 1–7 provided M_{≥1} interprets item 7"** | **a claim that a structure satisfies all of item 7**, including the d ≥ 2 clause |
| **Separation from the fibre-part reading** (one-sided tensor structures "satisfy the fibre-part variant of item 7", a sketched transfer) | **the same**: all of the variant, including d ≥ 2 |

So the note's reason is wrong for the last two rows. These are model claims, and a model of the old item 7 is trivial, so the old wording could not have had a non-trivial model. They survive the correction for a different reason: both sketches read the gluing data through the ordinary classifier of cocartesian fibrations (the r2 descent sketch says "I use the classifier interpretation of item 7"; the r3 detection note says "The gluing data are classifier-valued and the maps are strong"). The classifier's data are what the corrected clause states. So they concern the corrected item 7 and remain sketches. **Fix 3.**

## 4. Self-containment

`grep -nE '\]\(|notes/|src/|answered/'` on the note returns nothing. I also searched for PR, spec, kernel, thread, ledger, round, GitHub and §: no hits. The note refers only to the question's own items and to "the question". It contains no project history. The fixes below keep it that way.

## 5. Fixes (exact text)

**Fix 1 (required).** In the corrected clause, replace

> If v is pseudo, its comparison is invertible: at d = 1 the map itself is an equivalence, and at d ≥ 2 the naturality cell κ_v of E_v at the top cell of Dᵈ⁻¹ is invertible.

with

> Its *comparison* κ_v is defined as follows. At d = 1 it is the map E_x → γ(x) ×_{γ(y)} E_y itself. At d ≥ 2, for each point e of E_x, the value of E_v at the top cell of Dᵈ⁻¹ and e is a cell of E_y over the corresponding cell of γ(v). It factors through the cocartesian (distinguished) lift of that cell, followed (even d) or preceded (odd d) by a cell over an identity, and κ_v is this vertical cell, natural in e. At d = 2, for v = α : f ⇒ g, it is κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g over γ(x), where Ē_f : E_x → γ(x) ×_{γ(y)} E_y is the datum at f and γ(α)_! is transport along γ(α). At d ≥ 3 the comparisons of the boundary of v take the place of Ē_f and Ē_g, and the transport is by the lifts of (CF-hom) at that level, at the target for odd d and at the source for even d. If v is pseudo, κ_v is invertible; at d = 1 this says that the map is an equivalence. κ_v is not the value of E_v on the top cell, which lies over γ(v) and is not invertible when γ(v) is not. When v is lax, E_v is any map as above; in particular the maps at lax arrows need not preserve cocartesian arrows.

**Fix 2.** In the corrected clause, replace

> The datum over v is any map E_v : B_v ×_{γ(x)} E_x → E_y over γ(v), whose restrictions to the two faces of Dᵈ⁻¹ are the data at the source and target of v.

with

> The datum over v is any map E_v : B_v ×_{γ(x)} E_x → E_y over γ(v), up to an invertible cell. For d ≥ 2 it comes with invertible cells identifying its restrictions along the two face inclusions γ(x) ⊗ Dᵈ⁻² ⇉ B_v with the data at the source and target of v.

**Fix 3.** Replace the paragraph under "What is known for the corrected item 7" by

> The results listed under "Known" in the question that are derived from item 7 use it only through gluing over pseudo pushouts and base change at pseudo colimits, whose index cells have dimension at most 1. The correction changes nothing there. These are the gluing lemma, the low-cut reduction and the lattice-weight theorem. (A1), (A2), the sufficiency of (DET_d), the relative necessity and the limit-type obstruction do not use item 7. Two items are claims that a structure satisfies all of item 7: that M_{≥1} interprets item 7, and that the one-sided tensor structures satisfy its fibre-part variant. Both sketches read the gluing data through the ordinary classifier of cocartesian fibrations, which is what the corrected clause states, so the correction does not affect them. They remain sketches. So all of these stand.

**Fix 4.** In the list of readings, replace "Two readings of item 7 are meant throughout, and the argument above uses both:" by "Three readings of item 7 are meant throughout, and the argument above uses all three:", and add a third bullet:

> - on cocartesian maps and cells, restriction and gluing are inverse: restricting a cocartesian map over S gives a cocartesian map of families, with invertible comparisons, and the map glued from a cocartesian map of families is cocartesian.

**Fix 5 (optional).** After Fix 2's text add:

> When the source or target of v is a composite of index cells, its datum is the corresponding composite of their data.

**Fix 6 (optional).** In the paragraph on the clause for maps and cells, after "refers to the comparisons of the corrected clause." add:

> The comparison of a map of families θ along a cell v of dimension d ≥ 1 is a cell between the maps E′_v ∘ (B_v ×_{γ(x)} θ_x) and θ_y ∘ E_v out of B_v ×_{γ(x)} E_x, over γ(v).

## 6. Open

- No proof that the amended item 7 is consistent beyond the trivial model. The tests in §1 only show agreement between presentations. As in the heads check, consistency with non-trivial models rests on the citations behind spec §9.2 (step 2 of `desc-by-construction.md`).
- The parity in Fix 1 follows the original prompt and the spec. `desc-by-construction.md` §1 asks for a check that it agrees with the orientation of the top cell of Dᵈ⁻¹ ⊗ D¹ in every dimension. That check is not done here.
