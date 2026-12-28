# What the derived results rest on

*2026-12-23, ledger S125. "List wanted results from the literature", at the coordinator's request. For the 167 derived rows of [`wanted-results-literature-compared.md`](wanted-results-literature-compared.md): the rules and shared lemmas each proof uses (§4), the lemmas by number of rows (§1), what the machine check of the twelve most used ones needs (§2), and the assumptions by number of rows (§3). The tables are computed by `tools/row_dependencies.py` from data that I read off the proofs by hand. **Read** (`reviews/what-the-rows-rest-on-check-2026-12-23.md`): the ten rows drawn at random agree, and the changes asked for there are made (R-1 to R-6, the rows E21, G9, G12, G13, and the wording).*

## 0. Outcome

1. **No assumption is without a use.** Each of the eleven is used by at least 96 of the 167 rows (§3). The same holds for the separate cases of (arrow), (prod) and (effective).
2. **A few lemmas carry most of the list.** Eighteen of the 59 shared lemmas are under 79 rows or more each. The first twelve are under 96 or more. All twelve are read.
3. **Encode first:** the gap in the types of cells, then (arrow) for cells of dimension ≥ 1, then the extended carrier X.N (§2.3).
4. **A correction to `wanted-results.md` §3.** Its column "Rules" left out (tensor) in ten rows of that table and D→ in one (§3.3). It is corrected there. No assumption is added to the list as a whole.

**What "uses" means.** A row uses a rule or lemma if the proof we have uses it, directly or through a lemma. It does not mean that the row *needs* it. That a rule cannot be left out is shown by a model, and §3.2 names the model for each. A count says how many of our proofs use the rule. A better proof can lower it, and a use that I missed would raise it.

**How far to trust the data.** Each entry is one line in the script, with the place of the proof, and can be checked by itself. The likely mistake is a lemma that a proof uses without saying so. The reading found several of that kind, and they are corrected. The script checks that the rows are exactly the derived ones, that no lemma uses itself through others, and that the tables here are up to date. The size of a "shared lemma" is a choice: a finer cut gives other ranks, but the same table of assumptions.

## 1. The shared lemmas by use

"In all" counts the rows whose proof uses the lemma directly or through others. A lemma of a note that serves one row only is part of that row.

<!-- table: lemmas -->

| | Lemma | Proof | Rows, in all | Rows, directly | Lemmas it uses directly |
|---|---|---|---|---|---|
| L1 | Induction along ≡ | `invertible-cells-by-coherence.md` §4 | 139 | 1 | – |
| L2 | Arrows into a limit, (lift→), and (tensor) | sheet §11 | 136 | 4 | L1 |
| L3 | Commas, free families, base changes and composites are fibrations | `fibrations-from-cells.md` §3 | 133 | 6 | L2 |
| L4 | A family over a pushout is the pushout of its restrictions | `universality-from-last-structures.md` | 116 | 7 | L2, L3 |
| L5 | Yoneda for families | `fibrations-from-cells.md` §5 | 114 | 23 | L2, L3 |
| L6 | Gluing families and their maps at ≡, over a groupoid or a coproduct | `wanted-rows-by-the-single-rule.md` §§1, 2 | 113 | 7 | L4 |
| L7 | Inverse data are a property | `invertible-cells-by-coherence.md` §§3, 4, Lemmas E, E⁺ | 112 | 6 | L1 |
| L8 | Core(Y) is a groupoid | `signature-places.md` §3; sheet §11, (core-grpd) | 100 | 4 | L3, L7, L9 |
| L9 | A groupoid on the left has invertible mixed cells | `groupoid-on-the-left.md`, Theorem C′, first part | 100 | 0 | L1 |
| L10 | Fully faithful, and every object lifts: an equivalence | `wanted-results.md` §2, Proposition 1; `cubes-in-place-of-disks.md` §3, Proposition 2 | 99 | 3 | L6, L8, L11 |
| L11 | For a groupoid K, K ⊗ W is K × W | `groupoid-on-the-left.md`, Theorem C′, second part | 99 | 0 | L9 |
| L12 | Equivalences of families, and full faithfulness, are tested on objects | `equivalences-without-directed-descent.md` §§1, 2; `wanted-rows-derivations.md` §2 | 96 | 3 | L2, L3, L6, L10, L11 |
| L13 | Induction on a first structure | `standard-results-written-out.md` §6, Theorem 9 | 93 | 15 | – |
| L14 | Gluing families and their maps at →, and at ≡ over any base | sheet §11, (DESC), (DESC-maps), (universal), (C2) | 86 | 3 | L2, L3, L6, L12, L16 |
| L15 | A first structure in stages over ℕ | `descent-and-what-it-gives.md` §3.1, Lemma S; `recursive-families-and-sequential-colimits.md` §1 | 86 | 2 | L6, L13 |
| L16 | Left Kan extension and colimits of families | `yoneda-kan-and-quotients.md` §3; `lost-results-still-wanted.md` §2.2 | 86 | 2 | L3, L4, L5 |
| L17 | Encode and decode | `descent-and-what-it-gives.md` §2, Lemma 1 | 82 | 0 | L5 |
| L18 | Full subcategories | `full-by-image.md` §§3, 4 | 79 | 13 | L10 |
| L19 | The category of the fibres of a given family | `directed-classifier.md`, Theorems 1, 2 | 62 | 17 | L5, L6, L12, L14, L15, L17, L18 |
| L20 | Localisation of a family, fibre by fibre | `localisation-of-families.md` §1; `lost-results-still-wanted.md` §2.3 | 41 | 11 | L14, L16 |
| L21 | Homs of an object glued along arrows | `descent-and-what-it-gives.md` §§3, 4.3 to 4.5, 4.8 | 25 | 5 | L6, L14, L15, L17 |
| L22 | An object over the arrow is a collage, (COLL′) | `descent-and-what-it-gives.md` §6 | 22 | 0 | L10, L18, L21 |
| L23 | An adjunction is an equivalence of commas; uniqueness, composition | `standard-results-written-out.md` §§1 to 3 | 20 | 15 | L3, L5, L7 |
| L24 | A sub-object with chosen arrows; the realisation of a Segal family of groupoids | `objects-from-homs.md`, Theorems A, A′, A_k, B | 20 | 11 | L6, L14, L15, L17, L18, L19, L20 |
| L25 | The (∞,k)-core, k ≥ 2 | `k-core-by-classifier.md` | 20 | 2 | L2, L8, L9, L10, L18, L19 |
| L26 | An adjoint from a universal arrow at each object | `wanted-rows-derivations.md` §3 | 19 | 11 | L12, L18 |
| L27 | The category Δ | `directed-classifier.md` §0 | 19 | 4 | L19, L25 |
| L28 | Colimits of groupoids at ≡, and ℕ, are groupoids | `groupoids-without-directed-descent.md` §§1 to 4 | 19 | 1 | L3, L6 |
| L29 | Paths in a glued groupoid, and in a quotient | `descent-and-what-it-gives.md` §§4.1, 4.2, 4.6, 4.10 | 18 | 9 | L4, L6, L15, L17, L28 |
| L30 | Connected and truncated maps | `wanted-rows-second-batch.md` §3 | 16 | 8 | L2, L4 |
| L31 | An object from a Segal family, and the nerve | `segal-families-by-modules.md`, Theorems C to F | 15 | 13 | L5, L12, L18, L19, L22, L24, L27 |
| L32 | The opposite category | `wanted-rows-second-batch.md` §4 | 15 | 13 | L5, L18, L19 |
| L33 | Initial and final functors; Quillen's Theorem A | `literature-rows-written-out.md` §5, Theorem 7 to Corollary 9 | 12 | 10 | L5, L12, L20 |
| L34 | A family representable at each object is represented by a functor | `pointwise-kan-extension.md` §2, Theorem A | 12 | 6 | L5, L10, L12, L14 |
| L35 | Limits of n-categories, and functors into one | `wanted-results.md` §3.1, Lemmas 1, 2 | 12 | 1 | L2 |
| L36 | A category from a groupoid of objects and sets of arrows | `literature-rows-written-out.md` §4, Theorems 6, 6a | 11 | 11 | L5, L10, L14, L18, L19 |
| L37 | The classifier of lax functors | `literature-rows-written-out.md` §3, Theorem 5 | 10 | 6 | L35 |
| L38 | The free ω-equivalence | `literature-rows-written-out.md` §1, Theorems 1 to 3d | 9 | 3 | L2, L13, L15 |
| L39 | The classifier of a family of groupoids | `wanted-rows-derivations.md` §5, Theorem 4 | 9 | 1 | L15, L29 |
| L40 | Mates | `standard-results-written-out.md` §4 | 8 | 8 | L7 |
| L41 | Families over a truncation; paths in a truncation | `wanted-rows-second-batch.md` §§5.1, 5.1a | 8 | 4 | L29, L30, L39 |
| L42 | Limits and colimits as functors, and that they commute | `standard-results-written-out.md` §5 | 6 | 6 | L23, L26 |
| L43 | Orientals as one family; lax functors for all n | `joined-cells-and-orientals.md` §§2 to 4b | 6 | 6 | L15, L17, L19, L20, L37, L38 |
| L44 | Pointwise Kan extension | `pointwise-kan-extension.md` §§3, 4 | 6 | 6 | L34 |
| L45 | The wedge lemma, Freudenthal, πₙ(Sⁿ) | `wanted-rows-second-batch.md` §§5.2 to 5.4 | 6 | 5 | L4, L6, L29, L30, L41 |
| L46 | A groupoid on the right does; lax cells into an n-category | `groupoid-on-the-right.md`, Theorem C, Propositions D, D1 | 6 | 4 | L6, L11, L22 |
| L47 | Coherent monads, their algebras, monadicity | `monads-and-fractions.md` §§1 to 4 | 5 | 5 | L5, L12, L18, L19, L26 |
| L48 | Grouplike E_n-monoids are connected groupoids | `filtered-colimits-finality-lax-adjoints.md` §4, Theorem 10 | 5 | 5 | L7, L30 |
| L49 | A category with reflected homs | `remaining-literature-rows.md` §5, Propositions 5, 5a | 3 | 3 | L5, L18, L19, L32 |
| L50 | An object from its squares | `objects-from-their-squares.md`, Theorems 1 to 3 | 3 | 3 | L5, L12, L19, L20, L24, L31 |
| L51 | An object is an n-category if its homs are | `wanted-rows-derivations.md` §4, Theorem 3 | 3 | 3 | L12 |
| L52 | Filtered colimits commute with finite limits | `filtered-colimits-finality-lax-adjoints.md` §1, Theorem 1 | 3 | 3 | L6, L20, L33 |
| L53 | Homs of a localisation; fractions | `standard-results-written-out.md` §7; `monads-and-fractions.md` §5 | 3 | 3 | L5, L6, L14, L20 |
| L54 | Eilenberg–Mac Lane objects | `blakers-massey-and-pi4.md` §3, Lemma 2a | 2 | 2 | L6, L45, L57 |
| L55 | Into an (∞,1)-category, lax is pseudo | `literature-rows-written-out.md` §6, Theorem 11 | 2 | 2 | L2, L12, L35, L46 |
| L56 | The total object of a family is a lax colimit | `universality-new-kernel.md` §5 | 2 | 2 | L4, L14, L22 |
| L57 | A monoid as a category with one object | `wanted-rows-second-batch.md` §1 | 2 | 0 | L10, L18, L19 |
| L58 | A transformation is invertible if its components are | `wanted-results.md` §2, Proposition 2 | 1 | 1 | L10 |
| L59 | Colimits of (∞,k)-categories are (∞,k)-categories | `lost-results-still-wanted.md` §1, Proposition A | 0 | 0 | L11, L25, L28 |

<!-- end: lemmas -->

## 2. The twelve most used, for the Rocq and checker threads

The state of Rocq is that of `rocq-kernel-against-sheet.md`. The native checker has none of these lemmas in its present form: its rule for limits is an earlier one, and it has no (effective), (img) or (cubes) (sheet §10). "Needs" lists what Rocq lacks. I = ⟦D¹⟧. All proofs are read by someone who did not write them. The reviews are in `reviews/`, each with the ending `-2026-12-23.md`.

### 2.1 Statements

**L1. Induction along ≡.** Let c : a ≡_B y with y : B and c variables, and A a type of cells, or a multimap type, over them. Each d : A[a, refl_a] gives ind(A; d; b, c) : A[b, c] with comp(A; d) : ind(A; d; a, refl_a) ≡ d.
- *Proof:* `invertible-cells-by-coherence.md` §4. One instance of (coh′), and (coh-β). (eqv) is not used. *Read:* `invertible-cells-by-coherence-s2-s4-check`.
- *Rocq:* **done for cells,** in the kernel's table (`InductionEvery.v`). *Needs:* A a multimap type.

**L2. Arrows into a limit.** Let Δ = (Δ₀, r) be a cone whose last entry r is a cell of dimension ≥ 1 between multimaps with source X, p : U → U₀ the map ∀Δ → ∀Δ₀, and f, f′ : W → U. An arrow φ : f ; p → f′ ; p with a cell m : ∂(φ, r) gives [φ, m] : f → f′ with [φ, m] ; p ≡ φ, whose value at r is m, and every arrow is of this form. *It comes from* (tensor): the map ⟦Ξ⟧ → ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θₙ⟧ from the diagram of the cells a₁ ⊗ … ⊗ aₙ is invertible.
- *Proof:* sheet §11; `arrows-into-limits-as-shapes.md` §3; for (tensor) `conjectures/answered/free-arrow-proof-2026-12-23.md` and `tensor-as-lift.md`. *Read:* `free-arrow-check`, `cells-of-structures-check`, `cells-of-structures-second-reading`.
- *Rocq:* (shape) is in the table. (arrow) is in `Arrow.v`, an own table, for j = 1 and for the square of one gap. *Needs:* gaps in the types; [p, q, r][i] ≡ r, with cells at two vertices of a planar tree; (unit) and (unit-β) at j ≥ 1; all j; then (tensor), by gluing disks.

**L3. The basic fibrations.** For q : Y → X, the limit T Y of the (y, f : q y → x) with (y, f) ↦ x is a cocartesian fibration, with α((y, f), g) := (y, f ; g) and the lift with components 1_y, g and 1. Fibrations are closed under base change and composition. So commas s ↓ t → B are fibrations.
- *Proof:* `fibrations-from-cells.md` §3, Propositions 1 to 3. *Read:* `fibrations-from-cells-check` and, independently, `fibrations-from-cells-second-check`.
- *Rocq:* Fib(X) is there (`FibData.v`). *Needs:* L2 for the limit T Y, for arrows and for 2-cells; (unit) by contraction (N25). No descent. **This is the first example worth a full check after L2:** a closed statement with one variable map q.

**L4. A family over a pushout is the pushout of its restrictions.** Let S := B ⊔_A C be the pseudo pushout and E → S a fibration of either variance, with transport t : j\*E_B → k\*E_C. Then the canonical map from the pushout of E_B and E_C along t to E is invertible. The same for every first structure whose entries have targets S and sources over the context.
- *Proof:* `universality-from-last-structures.md` §1. It uses a last structure with an entry from E ×_S X. For a general S this source is derived, (ext), with L2. For a groupoid S it is on the sheet, but that a glued S is a groupoid uses L3. *Read:* `universality-from-last-structures-check`, `extension-by-comma-check`.
- *Rocq:* the canonical map is there and typed (`Desc.v`, `DescUniversalExamples.v`). That it is invertible is not. *Needs:* extended carriers X.N (S126), then (ext) from L2 and L3. No descent.

**L5. Yoneda for families.** Let q : Y → X, and E a cocartesian fibration over X. Restriction along y ↦ (y, 1) is an equivalence from the maps of fibrations T Y → E over X to the maps Y → E over X. It is one of objects: it holds with a parameter W on the left.
- *Proof:* `fibrations-from-cells.md` §5. *Read:* the two reviews of L3; `yoneda-kan-check` for its other form.
- *Rocq: needs* L3, and multimap sources (W, T Y). Nothing else.

**L6. Gluing families and their maps at ≡, over a groupoid or a coproduct.** (DESC): for F_B : Fib(B), F_C : Fib(C) and an equivalence e : j\*E_B → k\*E_C over A there is glue : Fib(S) with equivalences ι_B\*glue → F_B and ι_C\*glue → F_C under which the transport is e. (DESC-maps): for F, F′ : Fib(S), the map Fib(F, F′) → Fib(F_B, F′_B) ×_P Fib(F_C, F′_C) is invertible, where P := Map_A(j\*E_B, k\*E′_C).
- *Which bases:* the first part holds for every base and is (effective) itself. The second also holds for every base, but its general proof uses (effective) at → and Proposition B of `lost-results-still-wanted.md` §2. That is counted under L14. If S is a groupoid or a coproduct, it uses neither. The rows with D≡ and without D→ need only this case.
- *Proof:* `wanted-rows-by-the-single-rule.md` §§1, 2; for every base `what-could-still-go.md` §2. *Read:* `descent-comparison-form-check`, `descent-is-effectivity-check`, `descent-is-effectivity-second-check`.
- *Rocq:* (effective) is in the table, on one side of ⊗. *Needs:* L4; the map objects Fib(F, F′), which are limits with an entry from the list (W, E); (prod) with no factors, which discards W (`Products.v`, to be joined to the table).

**L7. Inverse data are a property.** |c| ≡ |c′| gives c ≡ c′ (Lemma E). Any two sets of inverse data for t, each with its comparison to t, are joined (Lemma E⁺).
- *Proof:* `invertible-cells-by-coherence.md` §4, from L1 and (eqv). *Read:* `invertible-cells-by-coherence-s2-s4-check`, and Lemma E⁺ in `pushout-homs-s6-and-lemma0-check`.
- *Rocq:* **done for cells** (`SameArrow.v`, `ArrowProperty.v`, `PropertyEvery.v`). *Needs:* multimap types, with (eqv) in any gap.

**L8. Core(Y) is a groupoid.** can : X ⊗ I → X × I is invertible iff every arrow of X is |c| for a cell c of type ≡. So Core(Y), the last X over Y with an inverse of can, is a groupoid, and every map from a groupoid to Y factors through it, uniquely up to ≡.
- *Proof:* `signature-places.md` §3, Theorem 1. One direction uses (effective) at → once, for the diagonal X → X × X. The other, which gives the maps from groupoids, is L9. *Read:* `signature-places-check`.
- *Rocq:* the new Core(Y), with can, both cells and its own entries, in `CoreCan.v`; the earlier core with groupoid data on a last carrier is refused (`StructuresGrpd.v`, `no_last_data`). *Needs:* last entries from the lists (X, I) and from X × I (N19); (effective) at → (`Desc.v`), with its clause that the ends keep lifts; L2 for a cell into a product.

**L9. A groupoid on the left has invertible mixed cells.** If K is a groupoid, every t : (K, W ▸ Z) has invertible mixed cells. So K ⊗ ⟦Dʲ⟧ ≃ K × ⟦Dʲ⟧.
- *Proof:* `groupoid-on-the-left.md` §1, steps 1 to 3. No descent and no (prod) for two factors. *Read:* `groupoid-on-the-left-check`.
- *Rocq: needs* gaps in the types, since the claim is about one square in a given direction; `Mix.v` for general blocks. The groupoid datum is there (`CarrierData.v`). **A good early test:** it uses L1 and coherences only.

**L10. Fully faithful, and every object lifts.** If m : M → B is fully faithful and there is s : Core(B) → M with s ; m ≡ ι_B, then m is an equivalence.
- *Proof:* `cubes-in-place-of-disks.md` §3, Proposition 2, from (cubes) by induction on the dimension; its use in `wanted-results.md` §2, Proposition 1. A family of (k+1)-cubes over a groupoid W is read as a map (Q ×_ℕ W) ⊗ I → X. This uses (Q ⊗ I) ×_ℕ W ≃ (Q ×_ℕ W) ⊗ I, by L11. *Read:* `cubes-in-place-of-disks-check`, `wanted-results-and-core-2c-check`, `full-faithfulness-on-objects-check`.
- *Rocq:* the row (img) is in the kernel's table (`ImgRows.v`), at the kernel's own Img. (cubes) is derived from (fill) in `FillCubes.v`, with a stand-in for Im only. *Needs:* L6 for ℕ ≃ ⊤ ⊔ ℕ, which is the induction step; L8; L11.

**L11. K ⊗ W is K × W for a groupoid K.**
- *Proof:* L9 and (prod) for two factors (`groupoid-on-the-left.md` §1, step 4). *Read:* as L9.
- *Rocq: needs* L9, and (prod) for two factors, which waits for cells of dimension 4 in signatures (N23).

**L12. Equivalences are tested on objects.** Let M, N be fibrations over P of the same variance and m : M → N a map of fibrations. If m is an equivalence over Core(P), it is one. *So:* if f : P → B is fully faithful over Core(P)², it is fully faithful.
- *Proof:* `equivalences-without-directed-descent.md` §§1, 2. *Read:* `equivalences-without-directed-descent-check`, `full-faithfulness-on-objects-check`; the older proof `wanted-rows-derivations-check`.
- *Rocq: needs* L3, L6, L10 and L11. This is the lemma with the longest chain under it.

### 2.2 What each missing feature opens

| Feature | Owner | Opens |
|---|---|---|
| Gaps in the types of cells (S127) | "Settle chapter 8's multimap judgment" | L1 and L7 for multimaps, L2, L9. Without it the table proves a false interchange, so a check of a lemma about multimaps would mean nothing |
| (arrow) at every j, with (unit) (N24) | "Encode limits as last structures in Rocq" | L2, then L3 and L5 |
| (unit) and (nat) by contraction (N25) | "Prove SUB's binder laws" | uniqueness in L2 to L5 |
| Extended carriers X.N (S126) | "Prove SUB's binder laws" | L4, and with it L6 |
| (prod) with no factors in the table (N23) | "Encode BREP at general diagrams and its inverse laws" | L6 |
| Last entries from (X, I); the present Core (N19) | "Derive groupoid marks from the core" | L8 |
| (prod) for two factors: cells of dimension 4 in signatures (N23) | "Encode BREP at general diagrams and its inverse laws" | L11 |
| Img as a former (N16), and Im as a former (N17; Q and Cube are done) | "Derive groupoid marks from the core" (Img), "Move the formalization to Rocq" (Im) | L10, then L12 |

### 2.3 The order I recommend

1. Gaps. 2. (arrow) with (unit) at every j, and L2. 3. X.N. 4. L3, L5 and L9 as first checks. 5. L4, and L6 over a groupoid or a coproduct. 6. The present Core and L8. 7. (prod) for two factors and L11. 8. Img, then L10 and L12. *Step 7 comes before step 8 only for the proofs of L10 and L12.* Q and Cube are written (N17). The former Img can be written and checked without (prod) for two factors, so its encoding need not wait for it. The maps of families at ≡ over any base come after these, with L14.

The next table counts the rows for which every rule is there after each step. It counts rules only. The proofs still have to be written.

<!-- table: steps -->

| Step | Rules added | Rows whose rules are all there | New rows |
|---|---|---|---|
| 1 | §§2 to 4: (coh′), (coh-β), (eqv) | 5 | 5: B1, C2, C3, D27, F2 |
| 2 | First and last structures, (nat), (nat-β), and (arrow) at j = 0 | 31 | 26: A3, B7, D4, D10, D11, D28, E3, E7, E10, E13, E21, G1, G2, G3, G5, G6, G7, G8, G11, G13, G14, G15, G16, H5, H6, H9 |
| 3 | (arrow) at j ≥ 1 | 47 | 16: A1, A2, A22, B2, B4, B9, B10, C1, C5, C7, C13, C16, D7, D15, E2, F3 |
| 4 | (effective) at ≡, with (prod) for no factors | 58 | 11: D22, D23, E1, F1, F4, F7, F15, G9, G10, G12, H4 |
| 5 | (prod) for two factors | 63 | 5: A4, C12, D1, F6, F8 |
| 6 | (effective) at →, (img) and (fill) | 167 | 104 |

<!-- end: steps -->

So about a third of the list, 58 rows, uses neither (img), (fill), (effective) at → nor (prod) for two factors. Among these are Yoneda, adjunctions, mates, induction, ΩS¹ and van Kampen.

**A trap in L2, L4 and L6.** These are schemes over all signatures, not single terms. A checker verifies instances. A proof for every signature is a theorem about the table, like `contraction_unique`. For a first check of L3 to L12, five instances of L2 are enough: T Y, the pullback, the map objects, the comma s ↓ t, and Π(E, Z) of the proof of L4.

## 3. The assumptions

### 3.1 Which rows use each

The numbers are those of the sheet's list. Where the last column would name more than 60 rows, it has the number only.

<!-- table: assumptions -->

| | Assumption | Rows whose proof uses it | Rows whose proof does not |
|---|---|---|---|
| 1 | (coh′) | 167 | – |
| 2 | (coh-β) | 163 | 4: B1, C3, D27, F2 |
| 3 | (eqv) | 138 | 29: A3, B1, B7, C3, D4, D10, D11, D27, D28, E3, E7, E10, E13, F2, G1, G2, G3, G5, G6, G7, G8, G11, G13, G14, G15, G16, H5, H6, H9 |
| 4 | First structures, with (arrow) | 156 | 11: B1, C2, C3, D10, D27, F2, G5, G16, H5, H6, H9 |
| 5 | Last structures | 155 | 12: B1, C2, C3, D27, E10, E13, F2, G7, G8, G11, G14, G15 |
| 6 | (nat) | 162 | 5: B1, C2, C3, D27, F2 |
| 7 | (nat-β) | 162 | 5: B1, C2, C3, D27, F2 |
| 8 | (prod) | 117 | 50: A1, A2, A3, A22, B1, B2, B4, B7, B9, B10, C1, C2, C3, C5, C7, C13, C16, D4, D7, D8, D10, D11, D15, D27, D28, E2, E3, E7, E10, E13, E15, E21, F2, F3, F11, G1, G2, G3, G5, G6, G7, G8, G11, G13, G14, G15, G16, H5, H6, H9 |
| 9 | (img) | 96 | 71 |
| 10 | (fill) | 103 | 64 |
| 11 | (effective) | 114 | 53: A1, A2, A3, A4, A22, B1, B2, B4, B7, B9, B10, C1, C2, C3, C5, C7, C12, C13, C16, D1, D4, D7, D8, D10, D11, D15, D27, D28, E2, E3, E7, E10, E13, E15, E21, F2, F3, F11, G1, G2, G3, G5, G6, G7, G8, G11, G13, G14, G15, G16, H5, H6, H9 |

<!-- end: assumptions -->

A row that states an object with a rule counts as using it. The type of (effective) needs first and last structures, (eqv), and (prod) with no factors for its map objects.

The cases that are independent of each other:

<!-- table: cases -->

| Case | Rows | Of these, only through "Core(Y) is a groupoid" |
|---|---|---|
| (arrow) at j = 0 | 140 | 1: G4 |
| (arrow) at j ≥ 1 | 136 | 1: G4 |
| (prod), no factors | 114 | 1: G4 |
| (prod), two factors | 104 | – |
| (effective) at ≡ | 113 | – |
| (effective) at → | 100 | 14: A5, A15, A16, B3, B6, B11, B17, B19, B20, C4, C11, F5, F16, G4 |

<!-- end: cases -->

### 3.2 Is each one needed?

Use is not yet need. The third column names a model where the other rules hold and this one fails (`what-could-still-go.md` §§3, 3a, unless another place is given), and the fourth a row that is lost without it, or that cannot be stated. For (coh′), first and last structures no model is named: there the rule is part of the statement of the row.

| | Assumption | Model without it | A row that is lost, or cannot be stated |
|---|---|---|---|
| 1 | (coh′) | – (it is the composition of cells) | B1, composition: stated with the rule |
| 2 | (coh-β) | M2, which changes the cells that say what a term is and no equation between maps or objects | none is shown to be lost. Our proof of F1, ΩS¹ ≃ ℤ, follows points through inductions and uses it |
| 3 | (eqv) | ω-categories that are not complete | E21, a monoidal equivalence gives a cell of type ≡ |
| 4 | First structures | – | G1, ℕ: stated with the rule |
| | (arrow) at j ≥ 1 | the models 𝒦ₙ, where one j fails (`reviews/free-arrow-check-2026-12-23.md`) | B9, commas as fibrations |
| 5 | Last structures | – | A3, limits; G5, streams: stated with the rule |
| 6 | (nat) | a model with one opaque term (`naturality-independence.md` §1). M1 was for an earlier form: with the present (unit) it is no model of the other rules | D28, terms are natural, for a term whose body is hidden. The types in (unit) are written with (nat) too |
| 7 | (nat-β) | M2 | part of the statement of (unit) and (nat), so all rows with a structure (`wanted-results.md` §3.2, finding 3). It is also needed to compute |
| 8 | (prod), no factors | 𝒢 | B27 cannot be stated: the type of (effective) has map objects, which discard a parameter |
| | (prod), two factors | 𝒬 | functions of two arguments are functions on pairs, a row of the first list (`wanted-results.md` §3.2, finding 2). For the 99 rows here it is a short way, and no model shows that one of them needs it |
| 9 | (img) | idempotents split (`img-is-independent.md`) | full subcategories have only the given objects: A13, B6 |
| 10 | (fill) | 𝒩 (`cells-and-ghost-disks.md` §2.7), and parametrised spectra (`whitehead-and-cells.md`) | C4, fully faithful and surjective gives an equivalence; F11, Whitehead's theorem |
| 11 | (effective) at ≡ | M3, gaunt ω-categories | F1, ΩS¹ ≃ ℤ |
| | (effective) at → | M5, spaces | B27, homs of a glued category |

**The weakest cases** by the project's test are two. *(prod) for two factors* is used by 99 rows, and shown to be needed for one. Most of the 99 have it through L10, for one step about families of cubes. That step has a second proof, by (C2) for a map to ℕ (`reviews/cubes-in-place-of-disks-check-2026-12-23.md` §2), which uses (effective) at → in its place. L12 has an older proof of that kind too. *(coh-β) and (nat-β)* add no equation between maps or objects that a user sees. They stay because (unit) is stated with them and values are computed with them.

**Opaque definitions** (sheet §10) are used by no row. They are not among the eleven assumptions, since they prove nothing new (`definitions_conservative` in Rocq).

**(cells) and (cubes)** are equivalent, and derived from assumption 10, (fill). The rows use whichever is shorter. Only F11 uses (fill) itself.

### 3.3 Where this differs from the table in `wanted-results.md`

49 of the rows are on the first list, whose table names the rules. I compared the two, and the reader found four more differences. In the table of the first list:
- **(tensor) was missing in ten rows.** Paths in groupoids (van Kampen), ΩS¹, effective quotients, Freudenthal and coverings use that a glued object is a groupoid. The proof of that from (effective) at ≡ uses a free fibration, so L2 (`groupoids-without-directed-descent.md` §5 says so). The sets ℕ, ℤ and Bool, and the classifiers BAut(F), use it for the same reason. Disjoint coproducts use L5, and recursion into families on ℕ uses disjoint coproducts. Adjunctions use that a comma is a fibration.
- **D→ was missing in one row,** pointwise Kan extension (B14, D17) in its general form: Theorem A of `pointwise-kan-extension.md` glues along arrows. If the homs of B are groupoids, as the first list says, it is not used.

## 4. The rows

"Rules" lists the separate ones: arrow₊ is (arrow) at j ≥ 1, prod₂ is (prod) for two factors, D≡ and D→ are (effective) at the two types. A † marks a rule that comes only through "Core(Y) is a groupoid" (L8). A row with none of these lists its basic rules instead. (coh′) is in every row. For a row of the first list the place is `wanted-results.md` §3, whose table names the proof.

<!-- table: rows -->

| Row | Proof | Rules | Lemmas used directly |
|---|---|---|---|
| A1 | `wanted-results.md` §3 | arrow₊ | L5 |
| A2 | `monads-and-fractions.md` §2 | arrow₊ | L5 |
| A3 | `wanted-results.md` §3 | first, last | – |
| A4 | `wanted-results-additions.md` §A | arrow₊, prod₂ | L23 |
| A5 | `wanted-results.md` §3 | arrow₊, prod₂, (cubes), D≡, D→† | L10 |
| A6 | `remaining-literature-rows.md` §1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L18, L26, L33 |
| A7 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L47 |
| A8 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L47 |
| A9 | `sketched-rows-written-out.md` §1.5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L23, L44 |
| A10 | `standard-results-written-out.md` §8 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L20 |
| A11 | `sketched-rows-written-out.md` §1.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L32, L34 |
| A12 | `sketched-rows-written-out.md` §1.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L20, L33 |
| A13 | `wanted-results-literature-compared.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L18, L19 |
| A14 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L53 |
| A15 | `sketched-rows-written-out.md` §2.2 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L26 |
| A16 | `sketched-rows-written-out.md` §10.1 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L13, L26 |
| A17 | `literature-rows-written-out.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L33 |
| A18 | `literature-rows-written-out.md` §5, Theorem 10 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L4, L6, L12, L20, L23, L28, L46 |
| A19 | `wanted-results-literature-compared.md` §3, §2.5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L36 |
| A20 | `remaining-literature-rows.md` §2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L13, L36 |
| A21 | `wanted-results-literature-compared.md` §3, §3.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L36 |
| A22 | `wanted-results.md` §3 | arrow₊ | L3 |
| A23 | `directed-classifier.md` §0 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L27, L32 |
| A24 | `sketched-rows-written-out.md` §19 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L13, L27, L32, L36 |
| B1 | `wanted-results.md` §3 | coherence only | – |
| B2 | sheet §11 | arrow₊ | L5 |
| B3 | `wanted-results.md` §3 | arrow₊, prod₂, (cubes), D≡, D→† | L7, L58 |
| B4 | `wanted-results.md` §3 | arrow₊ | L23 |
| B5 | `last-literature-rows.md` §1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L18, L19, L23, L25, L31, L43 |
| B6 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L26 |
| B7 | `wanted-results.md` §3 | last, arrow₀ | – |
| B8 | `sketched-rows-written-out.md` §11.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L21, L55 |
| B9 | `wanted-results.md` §3 | arrow₊ | L3 |
| B10 | `wanted-results.md` §3 | arrow₊ | L5 |
| B11 | `wanted-rows-derivations.md` §2 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L12 |
| B12 | `sketched-rows-written-out.md` §1.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L32 |
| B13 | `sketched-rows-written-out.md` §1.4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L20, L32, L33 |
| B14 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L44 |
| B15 | `literature-rows-written-out.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L33 |
| B16 | `sketched-rows-written-out.md` §11.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L3, L33, L44 |
| B17 | `sketched-rows-written-out.md` §3.1 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L42 |
| B18 | `sketched-rows-written-out.md` §12.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L42, L49 |
| B19 | `sketched-rows-written-out.md` §12.1 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L13, L23, L26, L42 |
| B20 | `sketched-rows-written-out.md` §3.2 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L26 |
| B21 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L47 |
| B22 | `sketched-rows-written-out.md` §2.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L18, L23, L26, L47 |
| B26 | `filtered-colimits-finality-lax-adjoints.md` §1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L52 |
| B27 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L14 |
| B28 | `sketched-rows-written-out.md` §11.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L3, L32 |
| B29 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L8, L32 |
| B30 | `extension-by-comma.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L18, L19, L32, L33 |
| B31 | `wanted-results-literature-compared.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L14 |
| B32 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L53 |
| B33 | `k-theory-additivity.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L4, L6, L18, L19, L20, L24, L26, L33, L52, L53 |
| C1 | `sketched-rows-written-out.md` §6.1 | arrow₊ | L23, L40 |
| C2 | `wanted-results.md` §3 | (eqv) | L7 |
| C3 | `wanted-results.md` §3 | coherence only | – |
| C4 | `wanted-results.md` §3 | arrow₊, prod₂, (cubes), D≡, D→† | L10 |
| C5 | `wanted-results.md` §3 | arrow₊ | L5 |
| C6 | `strictification-without-a-universe.md` §2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L21, L36 |
| C7 | `cocart-as-comma-algebras.md` | arrow₊ | L3, L5 |
| C8 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L56 |
| C10 | `sketched-rows-written-out.md` §17.4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L19, L34 |
| C11 | `sketched-rows-written-out.md` §6.3 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L26, L37 |
| C12 | `sketched-rows-written-out.md` §14.2 | arrow₊, prod₂ | L2, L37 |
| C13 | `sketched-rows-written-out.md` §14.1 | arrow₊ | L23, L40 |
| C14 | `sketched-rows-written-out.md` §6.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L16, L31 |
| C16 | `sketched-rows-written-out.md` §16.2 | arrow₊ | L7, L23 |
| C17 | `strictification-without-a-universe.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L21, L36 |
| C20 | `sketched-rows-written-out.md` §17.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L23, L24, L50, L51 |
| C21 | `objects-from-homs.md` §2.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L24 |
| C22 | `objects-from-homs.md` §2.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L24 |
| C23 | `sketched-rows-written-out.md` §16.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L34, L36 |
| D1 | `literature-rows-written-out.md` §3 | arrow₊, prod₂ | L37 |
| D2 | `literature-rows-written-out.md` §3; `remaining-literature-rows.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L37, L43 |
| D3 | `literature-rows-written-out.md` §3; `joined-cells-and-orientals.md` §§4, 4a | arrow₊, prod₂, (img), (cubes), D≡, D→ | L37, L43 |
| D4 | `wanted-results.md` §3 | first, last, arrow₀ | – |
| D5 | `filtered-colimits-finality-lax-adjoints.md` §2; `remaining-literature-rows.md` §4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L12, L19, L20 |
| D6 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L20, L56 |
| D7 | `descent-four-variances.md` | arrow₊ | L3 |
| D8 | `filtered-colimits-finality-lax-adjoints.md` §3 | arrow₊, (cubes) | L2, L13, L40 |
| D9 | `filtered-colimits-finality-lax-adjoints.md` §3.1 to 3.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L20, L24, L31, L40, L46 |
| D10 | `wanted-results.md` §3 | last | – |
| D11 | `wanted-results.md` §3 | first, last | – |
| D12 | `last-literature-rows.md` §4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L2, L43 |
| D13 | `sketched-rows-written-out.md` §17.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L19, L34 |
| D15 | `wanted-results.md` §3 | arrow₊ | L5 |
| D16 | `sketched-rows-written-out.md` §17.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L2, L32, L55 |
| D17 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L26, L44 |
| D18 | `wanted-results-literature-compared.md` §3, §2.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L35, L37, L46 |
| D20 | `wanted-results-literature-compared.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L21 |
| D21 | `joined-cells-and-orientals.md` §§2, 3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L27, L43 |
| D22 | `literature-rows-written-out.md` §1 | arrow₊, D≡ | L38 |
| D23 | `sketched-rows-written-out.md` §16.3 | arrow₊, D≡ | L38 |
| D24 | `literature-rows-written-out.md` §1; `joined-cells-and-orientals.md` §1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L19, L20, L24, L38 |
| D26 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L8, L25 |
| D27 | `wanted-results.md` §3 | coherence only | – |
| D28 | sheet §11, (nat-c) | first, last | – |
| D29 | `opposites-and-stabilisation.md` §2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L21, L31, L32 |
| D31 | `remaining-literature-rows.md` §5; `last-literature-rows.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L13, L18, L19, L32, L49 |
| D32 | `iterated-spans-and-morita.md` §§1 to 3, 5.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L8, L31, L44, L51 |
| D33 | `iterated-spans-and-morita.md` §§1, 2, 4, 5.2, 5.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L20, L31, L33, L40, L42, L44, L51 |
| D34 | `objects-from-their-squares.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L50 |
| E1 | `sketched-rows-written-out.md` §7 | arrow₊, D≡ | L13, L29 |
| E2 | `sketched-rows-written-out.md` §14.3 | arrow₊ | L23, L40 |
| E3 | `wanted-results-literature-compared.md` §3 | first, last | – |
| E4 | `sketched-rows-written-out.md` §18.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L31 |
| E5 | `opposites-and-stabilisation.md` §§3, 4; `blakers-massey-and-pi4.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L24, L31, L45, L48 |
| E6 | `remaining-literature-rows.md` §6 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L19, L24, L48 |
| E7 | `wanted-results-literature-compared.md` §3 | first, last | – |
| E8 | `sketched-rows-written-out.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L18, L23, L32, L34 |
| E9 | `sketched-rows-written-out.md` §18.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L36, L40 |
| E10 | `wanted-results-literature-compared.md` §3 | first | – |
| E11 | `filtered-colimits-finality-lax-adjoints.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L23, L40, L46 |
| E12 | `wanted-results-literature-compared.md` §3; `remaining-literature-rows.md` §7 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L18, L19 |
| E13 | `wanted-results-literature-compared.md` §3 | first | – |
| E14 | `en-algebras-and-additivity.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L19, L24, L31, L48, L50 |
| E15 | `filtered-colimits-finality-lax-adjoints.md` §4 | arrow₊, (cubes) | L48 |
| E16 | `remaining-literature-rows.md` §7; `last-literature-rows.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L20, L24, L31 |
| E17 | `sketched-rows-written-out.md` §18.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L16, L18, L19 |
| E18 | `remaining-literature-rows.md` §7; `last-literature-rows.md` §2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L18, L19, L27, L43 |
| E20 | `sketched-rows-written-out.md` §18.4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L19, L26, L31, L36, L47 |
| E21 | `sketched-rows-written-out.md` §14.4 | (eqv), first, last, arrow₀ | L7 |
| E22 | `tannaka-reconstruction.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L10, L29, L36 |
| F1 | `wanted-results.md` §3 | arrow₊, D≡ | L29 |
| F2 | `wanted-results.md` §3 | coherence only | – |
| F3 | `wanted-results.md` §3 | arrow₊ | L30 |
| F4 | `sketched-rows-written-out.md` §4 | arrow₊, D≡ | L41 |
| F5 | `sketched-rows-written-out.md` §13.2 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L4, L6, L41, L42, L45 |
| F6 | `wanted-results.md` §3 | arrow₊, prod₂, D≡ | L45 |
| F7 | `wanted-results.md` §3 | arrow₊, D≡ | L29 |
| F8 | `blakers-massey-and-pi4.md` §2 | arrow₊, prod₂, D≡ | L4, L6, L30, L45 |
| F9 | `blakers-massey-and-pi4.md` §4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L4, L6, L45, L54 |
| F10 | `sketched-rows-written-out.md` §13.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L30, L41, L54 |
| F11 | `reviews/whitehead-by-coinduction-reading-2026-12-23.md` §3 | arrow₊, (fill) | L7, L13, L30 |
| F12 | `sketched-rows-written-out.md` §13.4 | arrow₊, (cubes), D≡ | L4, L30, L39, L48 |
| F13 | `wanted-results-literature-compared.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L4, L6, L14, L15 |
| F14 | `sketched-rows-written-out.md` §10.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L13, L49 |
| F15 | `wanted-results.md` §3 | arrow₊, D≡ | L29, L30 |
| F16 | `sketched-rows-written-out.md` §13.1 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L42 |
| F19 | `literature-rows-written-out.md` §5, after Corollary 9 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L23, L33 |
| F20 | `sketched-rows-written-out.md` §12.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L30, L41, L52 |
| G1 | `wanted-results.md` §3 | first, last | L13 |
| G2 | `wanted-results.md` §3 | first, last | L13 |
| G3 | `wanted-results.md` §3 | first, last | L13 |
| G4 | `sketched-rows-written-out.md` §8 | arrow₊†, D→† | L8 |
| G5 | `wanted-results.md` §3 | last | – |
| G6 | `sketched-rows-written-out.md` §15.3 | first, last | – |
| G7 | `wanted-results-literature-compared.md` §3 | first | – |
| G8 | `wanted-results-literature-compared.md` §3 | first | – |
| G9 | `sketched-rows-written-out.md` §15.2 | arrow₊, D≡ | L13, L29 |
| G10 | `wanted-results.md` §3 | arrow₊, D≡ | L29 |
| G11 | `wanted-results.md` §3 | first | – |
| G12 | `sketched-rows-written-out.md` §15.6, 15.7 | arrow₊, D≡ | L13, L29 |
| G13 | `sketched-rows-written-out.md` §15.1 | first, last | L1 |
| G14 | `wanted-results.md` §3 | first, arrow₀ | – |
| G15 | `wanted-results-literature-compared.md` §3 | first | – |
| G16 | `wanted-results-literature-compared.md` §3 | last | – |
| H1 | `sketched-rows-written-out.md` §9 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L7, L19 |
| H2 | `segal-families-by-modules.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L31 |
| H3 | `opetopic-types-in-the-kernel.md`; `free-operads-and-slices.md`; `opetopic-types-without-truncation.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L13, L18, L24, L30, L31, L32, L34 |
| H4 | `wanted-results-literature-compared.md` §3 | arrow₊, D≡ | L15 |
| H5 | `wanted-results-literature-compared.md` §3 | last | – |
| H6 | `wanted-results-literature-compared.md` §3 | last | – |
| H7 | `sketched-rows-written-out.md` §15.5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L18, L19 |
| H9 | `sketched-rows-written-out.md` §15.4 | last | – |
| H10 | `sketched-rows-written-out.md` §15.6 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L29, L36 |

<!-- end: rows -->

## 5. Items

| Item | Owner |
|---|---|
| A reading of the data | done (`reviews/what-the-rows-rest-on-check-2026-12-23.md`), changes made |
| The order of §2.3 | the Rocq threads named in §2.2 |
| Row D33 is derived, and its operadic Kan extension and adjoints are unread or sketched. Add it to the script when its proof is counted as read | whoever counts it as read |
| When a proof changes: change its line in `tools/row_dependencies.py`, run it with `--write` | whoever changes it |
