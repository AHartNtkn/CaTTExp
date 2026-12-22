# Full collapse test of the cores r4 prompt as amended by its correction note

*2026-12-22. Subject: the prompt `conjectures/answered/invertibility-cores-definability-r4-prompt-2026-12-22.md` ("the prompt") read with item 7 replaced by the corrected item 7 of `conjectures/retired/invertibility-cores-definability-r4-correction.md` ("the note"), as the external researcher will receive them. Tests 1–4 of `conjectures/README.md` ("Collapse test before a prompt is called ready"), run on the whole amended text: items 1–7, Known and Question. Compared with spec §9.2 (Definition of Desc^μ, κ_v, Cells of Desc^μ, steps 1–4, CF-1's half-adjoint data), its check `reviews/desc-by-construction-check-2026-12-22.md`, `comparison-triangles.md` (PR 1647), and ledger S81/S82. By hand, at argument level. The earlier check of a previous draft is `reviews/invertibility-cores-r4-correction-check-2026-12-22.md` ("the first check").*

## 0. Verdict: READY WITH FIXES

| Test | Result |
|---|---|
| 1. Collapse | **Two routes remain, both in the corrected item 7, both closed by a sentence.** (a) κ_v is defined "at each e of E_x", and nothing says that "invertible" covers its naturality cells at arrows of E_x. Read pointwise, a pseudo 2-cell over a base I makes an arbitrary 2-cell invertible (§1.1; Fix 1). (b) The comparison cell of a map of families at v is not required to agree over ∂B_v with the comparisons at w and w′. Read literally, DESC for maps makes every automorphism trivial (§1.2; Fix 2). No other route found, in items 1–6, Known or the Question (§1.3–§1.5). |
| 2. Against the spec | Item 7 with Fixes 1–2 matches §9.2. CF-hom's "one invertible triangle cell" does not say which triangle (Fix 3). Items 4 and 5 pass against FULL's derived η, (O-init)/D3, D1 and (T-init); item 5 does not say that initiality is at the invertible level, which S81 shows matters (Fix 4). |
| 3. Two presentations | D² (two ways), D³ (two ways), I (four ways), composite source, J ⊗ D², pseudo cells over a point and over I, pseudo-with-lax-boundary: **all agree with Fixes 1–2**, on objects, maps and 2-cells. Without Fix 1 the pseudo 2-cell over I disagrees with the one-arrow presentation (§3.6). |
| 4. Chosen comparisons | CF-1, item 4, item 5, item 6, gluing and the boundary identification: contractible. CF-hom: contractible once Fix 3 names the triangle. The third reading's "inverse to each other" can be read as quasi-inverse data (optional Fix 5). |
| First check's fixes 1–6 | **All met**, except that Fix 1's "natural in e" was dropped, which is what opens §1.1 (§5). |
| grep | `grep -nE '\]\(|notes/|src/|answered/'` on the note returns nothing (exit 1). Also no hits for PR, spec, ledger, kernel, thread, round, mark, §. The prompt also returns nothing. |

Fixes 1 and 2 are required. Fixes 3 and 4 should be applied. Fixes 5 and 6 are optional.

## 1. Test 1: collapse attempts

### 1.1 A pseudo 2-cell over I, with κ read pointwise

Index Γ = (x, y, f, g : x → y, α : f ⇒ g), f and g lax, α pseudo. γ(x) = I, γ(y) = ⊤, γ(f) = γ(g) = I → ⊤, γ(α) its identity. So B_α = I ⊗ D¹, and transport along γ(α) is trivial (E_y lies over ⊤), so κ_α is E_α itself, read as a cell between E_f and E_g.

Family: E_x = I → I (the identity), E_y = D² → ⊤ with β : r ⇒ s. E_f, E_g are maps E_x → I × D² over I, that is maps I → D²: take r and s (in the order the Gray orientation of I ⊗ D¹ needs). E_α : (I ⊗ D¹) ×_I I = I ⊗ D¹ → D² is the lax square with sides 1₀, 1₁ filled by β, with the evident boundary cell.

The note: "At each e of E_x, E_v(top, e) factors through the distinguished lift … and that cell is κ_v", and the requirement is that κ_v "be invertible". At e = 0 and e = 1 the cells are 1₀ and 1₁, invertible. So on the pointwise reading this is a compatible family.

A restriction of a fibration over S has κ_α invertible as a cell of maps out of E_x: the cocone cell at α is inverted as a cell of maps out of γ(x), including its mixed cells at the arrow of I, and the arrow of E_x = I is the cocartesian lift of that arrow (spec §9.2; `desc-by-construction-check` §1, "Marked v"). So its naturality cell there is invertible. An invertible cell of families conjugates naturality cells. Gluing then forces β invertible in D². By collapse (item 6) 1_{D²} factors through σ₂, so D² ≃ D¹, and every 2-cell of every object, being the image of β, is invertible. That is an invertibility on an arbitrary cell.

The d = 2 bullet does call κ_α "a vertical 2-cell over γ(x)", which suggests the other reading, but the Background defines invertibility only for cells X ⊗ Dᵏ → W with X groupoidal, and "at each e" is the only definition of κ_v given at general d. The first check's Fix 1 had "natural in e"; the rewrite dropped it. **Fix 1** says what invertible means here. Over a point, or with E_x groupoidal, the two readings agree, which is why the D² and D³ tests miss this.

### 1.2 A map of families whose comparison disagrees on the boundary

Γ the walking 2-cell, all lax, γ = ⊤, so S = D² and only cocartesian maps are glued (here every map over a point is cocartesian). Family e = (A = ⊤, Z = BG, a = b = the point, E_v constant at the identity), G = ℤ/2 with generator g. Map θ : e → e: θ_A = 1, θ_Z = 1, comparisons c_f = c_g = 1 at f and g, and at v a cell c_v between E_v and E_v (maps D¹ → BG) with sides 1. Such a cell is a commuting square in BG, with both ends equal to some u ∈ G. Take u = g.

The note's clause ("At each cell v of Γ it has a cell between E_v and E′_v over B_v whose sides are π_v*θ_x and γ(v)*θ_y. These comparison cells are invertible …") accepts θ. Nothing ties the restriction of c_v to ∂B_v = two points to c_f and c_g.

For the restriction RΦ of a map Φ over S, c_v restricts to c_f and c_g. An invertible 2-cell ψ : RΦ ⇒ θ of families has ψ_Z = h ∈ G (G abelian) and gives c_f(RΦ) = h, c_g(RΦ) = h, and at v, g·h = h. So g = 1. The maps clause ("glued essentially uniquely from maps and cells of their restricted families") therefore makes every automorphism of every point of every BG trivial, which is a filler between arbitrary parallel invertible cells. This is F2 of `desc-by-construction-check` one level up, for maps instead of objects. The spec avoids it by saying that θ is "a k-cell of the limit". **Fix 2** states the boundary condition, in the same form as the one for E_v.

### 1.3 Routes tried that fail (with Fixes 1–2)

- *The note's own route.* E_v over a point is D¹ × A → Z in both presentations of D² (§3.1). No A × I ≃ A ⊗ I.
- *The first check's §1.1* (pseudo 2-cell, γ(y) = I, γ(v) = u). κ_v is the vertical part: (u, 1_a) is the cocartesian lift followed by 1. Invertible; no mark on u.
- *F2 of the desc check* (d = 3, E_y = BG, two independent face cells). The note asks for one cell over ∂B_v. Excluded.
- *Two free triangles in CF-1* (F3 of the desc check). The note gives τ_ℓ only and says the other is derived. Excluded. CF-hom: see Fix 3.
- *Gluing ∅ → ⊤ over I* (d = 1, lax). Gives {1} → I, a fibration. No collapse.
- *Fillers from maps.* All comparisons are invertible where maps are glued, so the Gray or cartesian shape of a comparison adds no data. No filler.
- *Lax v with pseudo boundary* over a point (f, g pseudo, v lax). S is one object with an invertible loop h and a lax 2-cell h ⇒ 1. Data agree with that presentation (§3.5). No collapse.
- *The cocartesian restriction across presentations.* S = ⊤ as a lax colimit (γ(x) = ∅, γ(y) = ⊤) and as a pseudo one: over ⊤ every map and cell is cocartesian, so both glue all maps. I as a lax colimit and as one piece: the lax one glues only cocartesian maps, the other all; they agree on the cocartesian ones and the rule claims nothing else. Consistent.

### 1.4 Items 1–6

No route found. Item 4 states a property ("factors … essentially uniquely"), so there is no free η. Item 5's base condition rules out invertible constructors over non-invertible cells of the base, which is S82 D3's case (§2.3). Item 6's collapse is stated only for groupoidal X. Item 1 defines the pseudo cotensor by its maps X × K → Z, so S82 D1 (CF-1 true for every map) does not arise. That is restated in the note's CF-1.

### 1.5 Known and Question

The Known items are claims about the theory, not rules. They add no axiom, so they cannot collapse it. The note's three-group sorting is right after Fixes 1–2, which change only d ≥ 2 data and the maps clause at d ≥ 2. The gluing lemma, the low-cut reduction and the lattice-weight theorem use pseudo pushouts, the d = 1 clause and base change. The two model sketches read data through the classifier, which is what the corrected item 7 with Fixes 1–2 states.

## 2. Test 2: comparison with the spec

### 2.1 Item 7 against §9.2

| Spec | Note | |
|---|---|---|
| E_v : B_v ×_{γ(x)} E_x → E_y over γ(v), any map, no condition on cocartesian edges | same | match |
| one invertible cell E_v\|_{∂B_v} ≅ E_{∂v}, assembled from E_w, E_{w′} and lower cells | same, with "not two independent identifications" | match (F2) |
| composites and pastings in w, w′ | same | match (F1) |
| κ_v: vertical part, distinguished lift, followed at even d, preceded at odd d | same | match |
| d = 2: κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g; d ≥ 3: CF-hom lifts, target at odd d; d = 3 formula | same | match |
| "the mark `inv` on κ_v", a cell term of maps out of E_x, so including mixed cells at cocartesian lifts (desc check §1) | "invertible", with κ_v defined at each e | **dropped: Fix 1** |
| cells of Desc^μ: "a k-cell of the limit", sides π_v*θ_x, γ(v)*θ_y | sides stated, "of the limit" not | **dropped: Fix 2** |
| comparisons along marked variables invertible at every dimension; partial μ: cocartesian θ, invertible comparisons along unmarked variables, mixed test at every distinguished cell | same | match |
| CF-1: half-adjoint, τ_ℓ given, τ_r derived; [⟦D¹⟧, E]^♮ by maps W × ⟦D¹⟧ → E | same | match (D1) |
| "and so does each level of CF-hom": τ_ℓ, the triangle on the adjoint's side | "one invertible triangle cell" | **unspecified: Fix 3** |
| DESC-univ, DESC-tr | unchanged bullets | match |

### 2.2 Item 4 against FULL with derived η (PR 1647)

FULL's defect was η chosen independently of ε. Item 4 states that a map factors "essentially uniquely, exactly when" the predicate holds at every groupoid-parametrised point, which is a property. For a cell W ⊗ D¹ → L between maps that factor, every groupoidal X → W ⊗ D¹ lies over the ends of D¹, so the cell factors too. That is the general fully faithful form that the repaired FULL asks for. "Tested fibrewise over X" settles absolute against relative truncation. Over a groupoidal X, k-groupoidality of an object over X is fibrewise anyway, since every map into a groupoid is cocartesian. **Pass.**

### 2.3 Item 5 against INIT, (O-init) and S82

- *D3 ((O-init) gives an absolute mark to a sort over a base).* Item 5 has no object marks. The analogous route is an invertible constructor over a non-invertible base cell, for example "every arrow of X has an inverse" for X over I. The base condition forbids it ("an invertible cell cannot be required over a non-invertible cell of B"). **Pass.**
- *D1.* §1.4. **Pass.**
- *(T-init) with several invertible operations, unproved.* Item 5 allows them, for example X × X ≃ X with X³ ≃ X, but neither the prompt nor the note asserts a truncation level for any initial algebra. The only truncation claim, Im_B(v), has one invertible cell constructor r and no invertible operations of arity ≥ 2, so it is outside the gap. **Pass**, with nothing to fix.
- *S81, the lax-level clause.* The prompt does not say at which level μ is initial. The spec's INIT-J1/J2 (strong morphisms, invertible cells) hold for every positive signature. The directed clause, which gives algebra maps into lax cotensors, needs (PW), and it fails in the ambient for Δ = (X, x : ⊤ → X, f, g : X → X, α : f ⇒ g) at the algebra I ⊗ I (`init-lax-level-second-reading` §1). "Universal properties are witnessed by maps and invertible higher cells" points to the invertible level, but a reader who takes "initial" in the (∞,ω)-enriched sense (all algebra cells, including lax ones, out of μ are invertible and unique) gets an item that the ambient does not satisfy. **Fix 4.**

## 3. Test 3: two presentations

Throughout, Fixes 1 and 2 are assumed.

### 3.1 D²
- *Walking 2-cell, all lax, γ = ⊤:* A, Z, a, b and E_v : (⊤ ⊗ D¹) ×_⊤ A = D¹ × A → Z with one boundary cell to (a, b).
- *(J ⊗ I) ⊔_{J⊔J} (⊤ ⊔ ⊤), J ⊗ I the lax colimit of 1 : J → J:* the restrictions are J × A and J × Z, and the arrow datum is a map J × A → J × Z over J, that is A × J → Z.
- **Objects agree:** both give [A × I, Z]₀, as the note's consistency check says.
- **Maps** (lax cells present, so cocartesian, all comparisons invertible). First way: θ_A, θ_Z, c_f, c_g, and c_v : θ_Z E_v ≅ E′_v (D¹ × θ_A) whose ends are c_f and c_g (Fix 2). Second way: cocartesian maps J × A → J × A′ and J × Z → J × Z′ over J, and one invertible comparison of maps J × A → Z′. Both are an invertible square in Z′^A between E_v and E′_v. **Agree.** Without Fix 2 the first way has the extra boundary discrepancy of §1.2 and they **disagree**.
- **2-cells:** components and invertible comparisons, with mixed cells over a point automatic. Both are invertible modifications. **Agree.**

### 3.2 D³
Walking 3-cell, all lax, γ = ⊤: E_Ξ : D² × A → Z with one cell over ∂D². As a quotient of D² ⊗ I: D² × A → Z. **Agree.** With the old face-wise cells the first is larger (F2's BG example).

### 3.3 I
- Lax colimit of ⊤ over one arrow: A, Z, a map A → Z.
- Σ⊤: the same.
- One piece γ(x) = I: all fibrations over I, all maps. Equal objects; on maps it agrees with the lax presentation on cocartesian maps, the only ones the lax presentation glues (§1.3).
- Walking 2-cell with v pseudo, f and g lax, γ = ⊤: a, b and E_v : D¹ × A → Z with κ_v = E_v invertible, i.e. an invertible pseudo cell a ≅ b. Equivalent to one map. **Agree**, on maps too (c_g is determined by c_f and the invertible κ's).

### 3.4 Composite source
Lax square (x, m₁, m₂, y; f₁, g₁, f₂, g₂; v : g₁f₁ ⇒ g₂f₂), γ = ⊤. E_v : D¹ × A → Z between the composites, which the note's composite clause supplies. Second way, as the lax colimit of 1 : J → J with the pieces' data over J: a pseudo-natural transformation between the two composites, i.e. A × D¹ → Z. **Agree**, as in the first check §1.5.

### 3.5 Lax cell with pseudo boundary
(x, y, f, g, v : f ⇒ g), f and g pseudo, v lax, γ = ⊤. Data: equivalences a, b : A ≃ Z and E_v : D¹ × A → Z. Second way: one object, an invertible loop h, a lax v : h ⇒ 1: an auto-equivalence a′ of A and a map D¹ × A → A from a′ to 1. Contracting (Z, b) to (A, 1) identifies them. **Agree.**

### 3.6 Non-point base
- *J ⊗ D², v lax, fibre ⊤:* E_v : J ⊗ D¹ → E_y over J, lax in the base. As J ⊗ ΣD¹, by the d = 1 clause: the same. **Agree** (first check §1.5; desc check §4 by points).
- *Pseudo 2-cell over I (§1.1's index).* S is the cone (I ⊗ I) ⊔_{I ⊗ {1}} ⊤, since inverting α as a cell of maps out of I identifies the two cocone cells. As a one-arrow lax colimit of I → ⊤: E_x, Z and one map E_x → Z. As Γ: E_x, Z, E_f, E_g and κ_α invertible. With Fix 1, κ_α is an invertible cell in the object of maps E_x → Z, and the data reduce to one map. **Agree.** Without Fix 1, at E_x = I and Z = D² the data include (r, s, β), which is no single map I → D², so they **disagree**.

### 3.7 Pseudo cells at d = 3
Ξ pseudo, α and β lax, γ = ⊤: S = D² (top cell collapsed). Data: E_α and an invertible cell to E_β, which is equivalent to E_α : D¹ × A → Z. Agrees with §3.1.

## 4. Test 4: chosen comparisons

| Universal property | Chosen data | Contractible? |
|---|---|---|
| CF-1 | ℓ, η invertible, ε pseudo, τ_ℓ; τ_r derived | **yes** (spec §9.2; two independent proofs: desc check §5, comparison-triangles check §4) |
| CF-hom | ρ, counit invertible, pseudo unit, "one invertible triangle cell" | **only if the triangle is the dual of τ_ℓ**, ρε′ ∘ η′ρ ≅ 1. The mirror triangle alone does not imply the other for a general comparison (desc check §5: "the mirror statement also fails"), so such data need not be an adjunction. **Fix 3** |
| Item 4 | "factors essentially uniquely" | yes; no separate η, and cells lift between arbitrary maps (§2.2) |
| Item 5 | initiality | yes at the invertible level; Fix 4 says that this is the level meant |
| Item 6 | localisation; collapse X ⊗ σ_m | yes: maps out of a localisation are a full sub-object, and σ_m is the localisation, so its comparison is unique |
| Gluing | R glue(e) ≅ e, plus maps glued essentially uniquely | yes: fully faithful plus one comparison, the DESC pattern with no primitive η (comparison-triangles §3) |
| Third reading | "restriction and gluing are inverse to each other, up to invertible cells" | a property if read as "restriction is an equivalence", but it can be read as two chosen comparisons, which is quasi-inverse data. **Fix 5** (optional) |
| Boundary identifications | one cell E_v\|_{∂B_v} ≅ E_{∂v}; with Fix 2, one for each map comparison | these are entries of the descent data, not comparisons of a universal property. Restriction produces them canonically, and an invertible cell of families acts on them. No twist: §1.2's twist is exactly the case Fix 2 removes |

## 5. The first check's fixes 1–6

| Fix | Status |
|---|---|
| 1 (κ_v defined; d = 2, d ≥ 3; not E_v's top value; lax arrows need not preserve cocartesian arrows) | **Met**, except "natural in e", which the rewrite dropped. With "invertible" left undefined for cells out of a non-groupoidal E_x, this opens §1.1. Fix 1 below restores it |
| 2 (faces up to invertible cells; d ≥ 2 only) | **Met**, and stronger: one cell over ∂B_v (desc check F2) |
| 3 ("What is known" in three groups) | **Met** |
| 4 (third reading: restriction and gluing inverse on cocartesian maps) | **Met** (see optional Fix 5 for wording) |
| 5 (composite sources and targets) | **Met** |
| 6 (comparison of a map along v, with its sides) | **Met**, but without the boundary condition: Fix 2 |

## 6. Fixes (exact text)

**Fix 1 (required).** In the corrected item 7, under *Descent data*, replace

> - for each pseudo cell v, the requirement that its *comparison* κ_v be invertible. At d = 1, κ_v is the map E_x → γ(x) ×_{γ(y)} E_y itself. At d ≥ 2, κ_v is the vertical part of E_v on the top cell of Dᵈ⁻¹. It is **not** E_v's value on that cell, which lies over γ(v) and need not be invertible. At each e of E_x, E_v(top, e) factors through the distinguished lift of γ(v) at E_w(e). That lift is followed by a cell over an identity at even d and preceded by one at odd d, and that cell is κ_v.

with

> - for each pseudo cell v, the requirement that its *comparison* κ_v be invertible. At d = 1, κ_v is the map E_x → γ(x) ×_{γ(y)} E_y itself, and invertible means an equivalence. At d ≥ 2, κ_v is the vertical part of E_v on the top cell of Dᵈ⁻¹. It is **not** E_v's value on that cell, which lies over γ(v) and need not be invertible. At each e of E_x, E_v(top, e) factors through the distinguished lift of γ(v) at E_w(e). That lift is followed by a cell over an identity at even d and preceded by one at odd d, and that cell is κ_v at e. These cells are natural in e, so κ_v is a cell between maps out of E_x over γ(x). Here, and for every cell between maps below, *invertible* means invertible as a cell of the object of such maps: its value at every point of E_x **and** its naturality cell at every arrow of E_x, including the cocartesian lifts of arrows of γ(x), are invertible. Invertibility at the points of E_x alone is not enough when E_x is not groupoidal.

**Fix 2 (required).** In the corrected item 7, replace

> A *map* (or higher cell) θ of compatible families has components θ_x in the fibrations over γ(x). At each cell v of Γ it has a cell between E_v and E′_v over B_v whose sides are π_v*θ_x and γ(v)*θ_y. These comparison cells are invertible along the pseudo cells of Γ, at every dimension.

with

> A *map* (or higher cell) θ of compatible families has components θ_x in the fibrations over γ(x). At each cell v of Γ it has a cell between E_v and E′_v over B_v whose sides are π_v*θ_x and γ(v)*θ_y. At d ≥ 2 this comparison cell comes with **one** invertible cell identifying its restriction over ∂B_v with the comparison assembled from those at w and w′, through the boundary identifications of E_v and E′_v. These comparison cells are invertible, in the sense above (naturality cells included), along the pseudo cells of Γ, at every dimension.

**Fix 3 (should).** In (CF-hom), replace

> That is, the comparison from its pseudo cotensor to its pseudo comma has a right adjoint with invertible counit, a pseudo unit, pseudo-square components and one invertible triangle cell.

with

> That is, the comparison r′ from its pseudo cotensor to its pseudo comma has a right adjoint ρ with invertible counit ε′ : r′ρ ⇒ 1, a pseudo unit η′ : 1 ⇒ ρr′ and pseudo-square components, given as half-adjoint data dual to (CF-1)'s: one invertible triangle cell ρε′ ∘ η′ρ ≅ 1. The other triangle follows and is not a datum.

**Fix 4 (should).** In the note, replace "Everything else in the question is unchanged." with "Everything else in the question is unchanged, apart from the clarification of item 5 at the end of this note." Add at the end of the section "The corrected item 7" (after the consistency check):

> *Clarification of item 5.* Initiality is meant at the invertible level: for every algebra Z there is an algebra map μ → Z, and the algebra maps μ → Z, with the invertible cells between them at every level, form a contractible object. Item 5 asserts nothing about non-invertible cells between algebra maps. A clause giving them (algebra structures on lax cotensors of algebras, computed pointwise) fails in the ambient for some signatures, for example X with a point x, operations f, g : X → X and a cell constructor α : f ⇒ g, at the algebra I ⊗ I.

**Fix 5 (optional).** In the list of three readings, replace

> - on cocartesian maps and cells, restriction and gluing are inverse to each other, up to invertible cells.

with

> - on cocartesian maps and cells, restriction is an equivalence onto compatible families with their cocartesian maps and cells, and gluing is its inverse. The only comparison chosen is the invertible cell from the restriction of a glued fibration to the family. The comparison the other way is determined by the clause for maps and cells, not chosen separately.

**Fix 6 (optional).** So that a reader comparing the two texts is not surprised, after "Please decide the main question, and the low-cut fallback, with item 7 replaced by the corrected item 7 below." add:

> The corrected item 7 also states the adjunctions of (CF-1) and (CF-hom) as half-adjoint data and spells out the pseudo cotensor in (CF-1). This changes no fibration, since every such adjunction has these data and they are unique up to a contractible choice, but it fixes what the data are.

None of these fixes adds a path, a link or project history. The grep stays empty.

## 7. Open

- As in the first check, nothing here shows that the amended item 7 has a non-trivial model. Consistency rests on the citations behind spec §9.2.
- §1.2 also bears on spec §9.2's *Cells of Desc^μ*. There "a k-cell of the limit" covers the boundary condition, but the next sentence lists only the sides. The spec's owner may want the boundary condition stated there too. Nothing in the spec is unsound.
- Fix 3's derivation of the second triangle from the first, for CF-hom's comparison, is the dual of the CF-1 proof (desc check §5, "CF-hom has the same form, dualised"). It has not been written out separately.
