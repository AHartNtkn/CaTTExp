# What the derived results rest on

*2026-12-23, ledger S125. "List wanted results from the literature", at the coordinator's request. For the 161 derived rows of [`wanted-results-literature-compared.md`](wanted-results-literature-compared.md): the rules and shared lemmas each proof uses (§4), the lemmas by number of rows (§1), what the machine check of the ten most used ones needs (§2), and the assumptions by number of rows (§3). The tables are computed by `tools/row_dependencies.py` from data that I read off the proofs by hand. **Unread.***

## 0. Outcome

1. **No assumption is without a use.** Each of the eleven is used by at least 91 of the 161 rows (§3). The same holds for the separate cases of (arrow), (prod) and (effective).
2. **A few lemmas carry most of the list.** Fifteen of the 57 shared lemmas are under 74 rows or more each. The first ten are under 91 or more. All ten are read.
3. **Encode first:** the gap in the types of cells, then (arrow) for cells of dimension ≥ 1, then the extended carrier X.N. The first six lemmas wait for these three (§2.3).
4. **A correction to `wanted-results.md` §3.** Its column "Rules" left out (tensor) in seven rows and D→ in two (§3.3). It is corrected there. No assumption is added to the list as a whole.

**What "uses" means.** A row uses a rule or lemma if the proof we have uses it, directly or through a lemma. It does not mean that the row *needs* it. That a rule cannot be left out is shown by a model, and §3.2 names the model for each. So the counts are upper bounds, and a better proof can lower them.

**How far to trust the data.** Each entry is one line in the script, with the place of the proof, and can be checked by itself. The likely mistake is a lemma that a proof uses without saying so. Then a count is too low. The script checks that the rows are exactly the derived ones, that no lemma uses itself through others, and that the tables here are up to date. The size of a "shared lemma" is a choice: a finer cut gives other ranks, but the same table of assumptions.

## 1. The shared lemmas by use

"In all" counts the rows whose proof uses the lemma directly or through others. A lemma of a note that serves one row only is part of that row.

<!-- table: lemmas -->

| | Lemma | Proof | Rows, in all | Rows, directly | Lemmas it uses directly |
|---|---|---|---|---|---|
| L1 | Induction along ≡; inverse data are a property | `invertible-cells-by-coherence.md` §§3, 4 | 130 | 6 | – |
| L2 | Arrows into a limit, (lift→), and (tensor) | sheet §11 | 127 | 4 | L1 |
| L3 | Commas, free families, base changes and composites are fibrations | `fibrations-from-cells.md` §3 | 120 | 6 | L2 |
| L4 | A family over a pushout is the pushout of its restrictions | `universality-from-last-structures.md` | 108 | 7 | – |
| L5 | Gluing families and their maps at ≡ | sheet §11, (DESC), (DESC-maps) at ≡ | 106 | 7 | L4 |
| L6 | Yoneda for families | `fibrations-from-cells.md` §5 | 104 | 23 | L2, L3 |
| L7 | Core(Y) is a groupoid | `signature-places.md` §3; sheet §11, (core-grpd) | 95 | 3 | L1, L3 |
| L8 | Fully faithful, and every object lifts: an equivalence | `wanted-results.md` §2, Proposition 1; `gen-from-cells.md` §0 | 94 | 3 | L5, L7 |
| L9 | Equivalences of families, and full faithfulness, are tested on objects | `equivalences-without-directed-descent.md` §§1, 2; `wanted-rows-derivations.md` §2 | 91 | 3 | L2, L3, L5, L8, L10 |
| L10 | A groupoid on the left commutes with ⊗ | `groupoid-on-the-left.md`, Theorem C′ | 91 | 0 | L1 |
| L11 | Induction on a first structure | `standard-results-written-out.md` §6, Theorem 9 | 87 | 13 | – |
| L12 | Gluing families and their maps at → | sheet §11, (DESC), (DESC-maps), (universal), (C2) at → | 81 | 3 | L2, L3, L5, L9 |
| L13 | A first structure in stages over ℕ | `descent-and-what-it-gives.md` §3.1, Lemma S; `recursive-families-and-sequential-colimits.md` §1 | 79 | 2 | L5, L11 |
| L14 | Encode and decode | `descent-and-what-it-gives.md` §2, Lemma 1 | 75 | 0 | L6 |
| L15 | Full subcategories | `full-by-image.md` §§3, 4 | 74 | 12 | L8 |
| L16 | The category of the fibres of a given family | `directed-classifier.md`, Theorems 1, 2 | 57 | 17 | L5, L6, L9, L12, L13, L14, L15 |
| L17 | Left Kan extension and colimits of families | `yoneda-kan-and-quotients.md` §3; `lost-results-still-wanted.md` §2.2 | 39 | 2 | L3, L4, L6 |
| L18 | Localisation of a family, fibre by fibre | `localisation-of-families.md` §1; `lost-results-still-wanted.md` §2.3 | 38 | 10 | L12, L17 |
| L19 | Homs of an object glued along arrows | `descent-and-what-it-gives.md` §§3, 4.3 to 4.5, 4.8 | 20 | 3 | L5, L12, L13, L14 |
| L20 | An object over the arrow is a collage, (COLL′) | `descent-and-what-it-gives.md` §6 | 19 | 0 | L8, L15, L19 |
| L21 | An adjunction is an equivalence of commas; uniqueness, composition | `standard-results-written-out.md` §§1 to 3 | 18 | 14 | L1, L3, L6 |
| L22 | An adjoint from a universal arrow at each object | `wanted-rows-derivations.md` §3 | 18 | 11 | L9, L15 |
| L23 | A sub-object with chosen arrows; the realisation of a Segal family of groupoids | `objects-from-homs.md`, Theorems A, A′, A_k, B | 17 | 10 | L5, L12, L13, L14, L15, L16, L18 |
| L24 | The (∞,k)-core, k ≥ 2 | `k-core-by-classifier.md` | 17 | 2 | L2, L7, L8, L10, L15, L16 |
| L25 | Paths in a glued groupoid, and in a quotient | `descent-and-what-it-gives.md` §§4.1, 4.2, 4.6, 4.10 | 16 | 7 | L4, L5, L13, L14, L27 |
| L26 | The category Δ | `directed-classifier.md` §0 | 16 | 4 | L16, L24 |
| L27 | Colimits of groupoids at ≡, and ℕ, are groupoids | `groupoids-without-directed-descent.md` §§1 to 4 | 16 | 0 | L3, L5 |
| L28 | The opposite category | `wanted-rows-second-batch.md` §4 | 14 | 12 | L6, L15, L16 |
| L29 | Connected and truncated maps | `wanted-rows-second-batch.md` §3 | 14 | 6 | L2, L4 |
| L30 | An object from a Segal family, and the nerve | `segal-families-by-modules.md`, Theorems C to F | 12 | 10 | L6, L9, L15, L16, L20, L23, L26 |
| L31 | Limits of n-categories, and functors into one | `wanted-results.md` §3.1, Lemmas 1, 2 | 12 | 1 | L2 |
| L32 | Initial and final functors; Quillen's Theorem A | `literature-rows-written-out.md` §5, Theorem 7 to Corollary 9 | 11 | 9 | L6, L9, L18 |
| L33 | The classifier of lax functors | `literature-rows-written-out.md` §3, Theorem 5 | 10 | 6 | L31 |
| L34 | A category from a groupoid of objects and sets of arrows | `literature-rows-written-out.md` §4, Theorems 6, 6a | 9 | 9 | L6, L8, L12, L15, L16 |
| L35 | A family representable at each object is represented by a functor | `pointwise-kan-extension.md` §2, Theorem A | 9 | 5 | L6, L8, L9, L12 |
| L36 | The free ω-equivalence | `literature-rows-written-out.md` §1, Theorems 1 to 3d | 9 | 3 | L2, L11, L13 |
| L37 | The classifier of a family of groupoids | `wanted-rows-derivations.md` §5, Theorem 4 | 9 | 1 | L13, L25 |
| L38 | Families over a truncation; paths in a truncation | `wanted-rows-second-batch.md` §§5.1, 5.1a | 8 | 4 | L25, L29, L37 |
| L39 | Mates | `standard-results-written-out.md` §4 | 7 | 7 | L1 |
| L40 | Orientals as one family; lax functors for all n | `joined-cells-and-orientals.md` §§2 to 4b | 6 | 6 | L13, L14, L16, L18, L33, L36 |
| L41 | The wedge lemma, Freudenthal, πₙ(Sⁿ) | `wanted-rows-second-batch.md` §§5.2 to 5.4 | 6 | 5 | L4, L5, L25, L29, L38 |
| L42 | A groupoid on the right does; lax cells into an n-category | `groupoid-on-the-right.md`, Theorem C, Propositions D, D1 | 6 | 4 | L5, L10, L20 |
| L43 | Coherent monads, their algebras, monadicity | `monads-and-fractions.md` §§1 to 4 | 5 | 5 | L6, L9, L15, L16, L22 |
| L44 | Grouplike E_n-monoids are connected groupoids | `filtered-colimits-finality-lax-adjoints.md` §4, Theorem 10 | 5 | 5 | L1, L29 |
| L45 | Limits and colimits as functors, and that they commute | `standard-results-written-out.md` §5 | 5 | 5 | L21, L22 |
| L46 | Pointwise Kan extension | `pointwise-kan-extension.md` §§3, 4 | 4 | 4 | L35 |
| L47 | A category with reflected homs | `remaining-literature-rows.md` §5, Propositions 5, 5a | 3 | 3 | L6, L15, L16, L28 |
| L48 | An object from its squares | `objects-from-their-squares.md`, Theorems 1 to 3 | 3 | 3 | L6, L9, L16, L18, L23, L30 |
| L49 | Filtered colimits commute with finite limits | `filtered-colimits-finality-lax-adjoints.md` §1, Theorem 1 | 3 | 3 | L5, L18, L32 |
| L50 | Homs of a localisation; fractions | `standard-results-written-out.md` §7; `monads-and-fractions.md` §5 | 3 | 3 | L5, L6, L12, L18 |
| L51 | Eilenberg–Mac Lane objects | `blakers-massey-and-pi4.md` §3, Lemma 2a | 2 | 2 | L5, L41, L54 |
| L52 | Into an (∞,1)-category, lax is pseudo | `literature-rows-written-out.md` §6, Theorem 11 | 2 | 2 | L2, L9, L31, L42 |
| L53 | The total object of a family is a lax colimit | `universality-new-kernel.md` §5 | 2 | 2 | L4, L12, L20 |
| L54 | A monoid as a category with one object | `wanted-rows-second-batch.md` §1 | 2 | 0 | L8, L15, L16 |
| L55 | A transformation is invertible if its components are | `wanted-results.md` §2, Proposition 2 | 1 | 1 | L8 |
| L56 | An object is an n-category if its homs are | `wanted-rows-derivations.md` §4, Theorem 3 | 1 | 1 | L9 |
| L57 | Colimits of (∞,k)-categories are (∞,k)-categories | `lost-results-still-wanted.md` §1, Proposition A | 0 | 0 | L10, L24, L27 |

<!-- end: lemmas -->

## 2. The ten most used, for the Rocq and checker threads

The state of Rocq is that of `rocq-kernel-against-sheet.md`. The native checker has none of these lemmas in its present form: its rule for limits is an earlier one, and it has no (effective), (img) or (cubes) (sheet §10). "Needs" lists what is missing. I = ⟦D¹⟧. All proofs are read by someone who did not write them. The reviews are in `reviews/`, each with the ending `-2026-12-23.md`.

### 2.1 Statements

**L1. Induction along ≡.** Let c : a ≡_B y with y : B and c variables, and A a type of cells, or a multimap type, over them. Each d : A[a, refl_a] gives ind(A; d; b, c) : A[b, c] with comp(A; d) : ind(A; d; a, refl_a) ≡ d. *With it:* |c| ≡ |c′| gives c ≡ c′ (Lemma E), and any two sets of inverse data for t, each with its comparison to t, are joined (Lemma E⁺). So Inv(t) is a property.
- *Proof:* `invertible-cells-by-coherence.md` §4. One instance of (coh′), and (coh-β). *Read:* `invertible-cells-by-coherence-s2-s4-check`, and Lemma E⁺ in `pushout-homs-s6-and-lemma0-check`.
- *Rocq:* **done for cells,** in the kernel's table: `InductionEvery.v`, `SameArrow.v`, `ArrowProperty.v`, `PropertyEvery.v`. *Needs:* A and B multimap types. For these, (eqv) in any gap.

**L2. Arrows into a limit.** Let Δ = (Δ₀, r) be a cone whose last entry r is a cell of dimension ≥ 1 between multimaps with source X, p : U → U₀ the map ∀Δ → ∀Δ₀, and f, f′ : W → U. An arrow φ : f ; p → f′ ; p with a cell m : ∂(φ, r) gives [φ, m] : f → f′ with [φ, m] ; p ≡ φ, whose value at r is m, and every arrow is of this form. *It comes from* (tensor): the map ⟦Ξ⟧ → ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θₙ⟧ from the diagram of the cells a₁ ⊗ … ⊗ aₙ is invertible.
- *Proof:* sheet §11; `arrows-into-limits-as-shapes.md` §3; for (tensor) `conjectures/answered/free-arrow-proof-2026-12-23.md` and `tensor-as-lift.md`. *Read:* `free-arrow-check`, `cells-of-structures-check`, `cells-of-structures-second-reading`.
- *Rocq:* (shape) is in the table. (arrow) is in `Arrow.v`, an own table, for j = 1 and for the square of one gap. *Needs:* gaps in the types; [p, q, r][i] ≡ r, with cells at two vertices of a planar tree; (unit) and (unit-β) at j ≥ 1; all j; then (tensor), by gluing disks.

**L3. The basic fibrations.** For q : Y → X, the limit T Y of the (y, f : q y → x) with (y, f) ↦ x is a cocartesian fibration, with α((y, f), g) := (y, f ; g) and the lift with components 1_y, g and 1. Fibrations are closed under base change and composition. So commas s ↓ t → B are fibrations.
- *Proof:* `fibrations-from-cells.md` §3, Propositions 1 to 3. *Read:* `fibrations-from-cells-check` and, independently, `fibrations-from-cells-second-check`.
- *Rocq:* Fib(X) is there (`FibData.v`). *Needs:* L2 for the limit T Y, for arrows and for 2-cells; (unit) by contraction (N25). No descent. **This is the first example worth a full check after L2:** a closed statement with one variable map q.

**L4. A family over a pushout is the pushout of its restrictions.** Let S := B ⊔_A C be the pseudo pushout and E → S a fibration of either variance, with transport t : j\*E_B → k\*E_C. Then the canonical map from the pushout of E_B and E_C along t to E is invertible. The same for every first structure whose entries have targets S and sources over the context.
- *Proof:* `universality-from-last-structures.md` §1. *Read:* `universality-from-last-structures-check`.
- *Rocq:* the canonical map is there and typed (`Desc.v`, `DescUniversalExamples.v`). That it is invertible is not. *Needs:* a last structure with an entry from E ×_S X, so extended carriers X.N (S126) and (ext), which uses L2 and L3; `trunc` and groupoid data are not needed. No descent.

**L5. Gluing families and their maps at ≡.** (DESC): for F_B : Fib(B), F_C : Fib(C) and an equivalence e : j\*E_B → k\*E_C over A there is glue : Fib(S) with equivalences ι_B\*glue → F_B and ι_C\*glue → F_C under which the transport is e. (DESC-maps): for F, F′ : Fib(S), the map Fib(F, F′) → Fib(F_B, F′_B) ×_P Fib(F_C, F′_C) is invertible, where P := Map_A(j\*E_B, k\*E′_C).
- *Proof:* the first is (effective) itself. The second is the Theorem of `what-could-still-go.md` §2, from L4. *Read:* `descent-comparison-form-check`, `descent-is-effectivity-check`, `descent-is-effectivity-second-check`.
- *Rocq:* (effective) is in the table, on one side of ⊗. *Needs:* L4; the map objects Fib(F, F′), which are limits with an entry from the list (W, E); (prod) with no factors, which discards W (`Products.v`, to be joined to the table).

**L6. Yoneda for families.** Let q : Y → X, and E a cocartesian fibration over X. Restriction along y ↦ (y, 1) is an equivalence from the maps of fibrations T Y → E over X to the maps Y → E over X. It is one of objects: it holds with a parameter W on the left.
- *Proof:* `fibrations-from-cells.md` §5. *Read:* the two reviews of L3; `yoneda-kan-check` for its other form.
- *Rocq: needs* L3, and multimap sources (W, T Y). Nothing else.

**L7. Core(Y) is a groupoid.** can : X ⊗ I → X × I is invertible iff every arrow of X is |c| for a cell c of type ≡. So Core(Y), the last X over Y with an inverse of can, is a groupoid, and every map from a groupoid to Y factors through it, uniquely up to ≡.
- *Proof:* `signature-places.md` §3, Theorem 1. One use of (effective) at →, for the diagonal X → X × X. *Read:* `signature-places-check`.
- *Rocq:* only the earlier definition of the core, with groupoid data on a last carrier (`StructuresGrpd.v`). *Needs:* last entries from the lists (X, I) and from X × I (N19); (effective) at → (`Desc.v`), with its clause that the ends keep lifts; L2 for a cell into a product.

**L8. Fully faithful, and every object lifts.** If m : M → B is fully faithful and there is s : Core(B) → M with s ; m ≡ ι_B, then m is an equivalence.
- *Proof:* `wanted-results.md` §2, Proposition 1, and `gen-from-cells.md` §0, from (cubes) by induction on the dimension of the cubes. *Read:* `wanted-results-and-core-2c-check`, `gen-from-cells-check`.
- *Rocq:* the rows (img) and (cubes) are in `ImgCells.v` over stand-ins. *Needs:* Q, [Q, X], Cube(X) and Core as formers (N16, N17, N19); L5 for ℕ ≃ ⊤ ⊔ ℕ, which is the induction step; L7.

**L9. Equivalences are tested on objects.** Let M, N be fibrations over P of the same variance and m : M → N a map of fibrations. If m is an equivalence over Core(P), it is one. *So:* if f : P → B is fully faithful over Core(P)², it is fully faithful.
- *Proof:* `equivalences-without-directed-descent.md` §§1, 2. *Read:* `equivalences-without-directed-descent-check`, `full-faithfulness-on-objects-check`; the older proof `wanted-rows-derivations-check`.
- *Rocq: needs* L3, L5, L8, L10, and (prod) for two factors. This is the lemma with the longest chain under it. (prod) for two factors waits for cells of dimension 4 in signatures (N23).

**L10. A groupoid on the left commutes with ⊗.** If K is a groupoid, every t : (K, W ▸ Z) has invertible mixed cells. So K ⊗ W → K × W is an equivalence. For W = ⟦Dʲ⟧ this needs no (prod) with two factors.
- *Proof:* `groupoid-on-the-left.md` §1, four steps, no descent. *Read:* `groupoid-on-the-left-check`.
- *Rocq: needs* gaps in the types, since the claim is about one square in a given direction; `Mix.v` for general blocks; for the last sentence (prod) for two factors. The groupoid datum is there (`CarrierData.v`). **The first part is a good early test:** it uses L1 and coherences only.

### 2.2 What each missing feature opens

| Feature | Owner | Opens |
|---|---|---|
| Gaps in the types of cells (S127) | "Settle chapter 8's multimap judgment" | L1 for multimaps, L2, L10. Without it the table proves a false interchange, so a check of a lemma about multimaps would mean nothing |
| (arrow) at every j, with (unit) (N24) | "Encode limits as last structures in Rocq" | L2, then L3 and L6 |
| (unit) and (nat) by contraction (N25) | "Prove SUB's binder laws" | uniqueness in L2, L3, L4, L6 |
| Extended carriers X.N (S126) | "Prove SUB's binder laws" | L4, and with it L5 |
| (prod) with no factors in the table (N23) | "Encode BREP at general diagrams and its inverse laws" | L5 |
| Last entries from (X, I); the present Core (N19) | "Derive groupoid marks from the core" | L7 |
| Img, Q and Cube as formers (N16, N17) | the same | L8 |
| (prod) for two factors: cells of dimension 4 in signatures (N23) | "Encode BREP at general diagrams and its inverse laws" | L9, and the last part of L10 |

### 2.3 The order I recommend

1. Gaps. 2. (arrow) with (unit) at every j, and L2. 3. X.N. 4. L3, L6 and L10 as first checks. 5. L4 and L5. 6. The present Core and L7. 7. Img, Q, Cube and L8. 8. (prod) for two factors and L9.

The next table counts the rows for which every rule is there after each step. It counts rules only. The proofs still have to be written.

<!-- table: steps -->

| Step | Rules added | Rows whose rules are all there | New rows |
|---|---|---|---|
| 1 | §§2 to 4: (coh′), (coh-β), (eqv) | 7 | 7: B1, C2, C3, D27, E21, F2, G13 |
| 2 | First and last structures, (nat), (nat-β), and (arrow) at j = 0 | 33 | 26: A3, B7, D4, D10, D11, D28, E3, E7, E10, E13, G1, G2, G3, G5, G6, G7, G8, G9, G11, G12, G14, G15, G16, H5, H6, H9 |
| 3 | (arrow) at j ≥ 1 | 49 | 16: A1, A2, A22, B2, B4, B9, B10, C1, C5, C7, C13, C16, D7, D15, E2, F3 |
| 4 | (effective) at ≡, with (prod) for no factors | 58 | 9: D22, D23, E1, F1, F4, F7, F15, G10, H4 |
| 5 | (prod) for two factors | 63 | 5: A4, C12, D1, F6, F8 |
| 6 | (effective) at →, (img) and (cubes) | 161 | 98 |

<!-- end: steps -->

So about a third of the list, 58 rows, uses neither (img), (cubes), (effective) at → nor (prod) for two factors. Among these are Yoneda, adjunctions, mates, induction, ΩS¹ and van Kampen.

**A trap in L2, L4 and L5.** These are schemes over all signatures, not single terms. A checker verifies instances. A proof for every signature is a theorem about the table, like `contraction_unique`. For a first check of L3 to L10, five instances of L2 are enough: T Y, the pullback, the map objects, the comma s ↓ t, and Π(E, Z) of the proof of L4.

## 3. The assumptions

### 3.1 Which rows use each

The numbers are those of the sheet's list. Where the last column would name more than 60 rows, it has the number only.

<!-- table: assumptions -->

| | Assumption | Rows whose proof uses it | Rows whose proof does not |
|---|---|---|---|
| 1 | (coh′) | 161 | – |
| 2 | (coh-β) | 157 | 4: B1, C3, D27, F2 |
| 3 | (eqv) | 131 | 30: A3, B1, B7, C3, D4, D10, D11, D27, D28, E3, E7, E10, E13, F2, G1, G2, G3, G5, G6, G7, G8, G9, G11, G12, G14, G15, G16, H5, H6, H9 |
| 4 | First structures, with (arrow) | 148 | 13: B1, C2, C3, D10, D27, E21, F2, G5, G13, G16, H5, H6, H9 |
| 5 | Last structures | 147 | 14: B1, C2, C3, D27, E10, E13, E21, F2, G7, G8, G11, G13, G14, G15 |
| 6 | (nat) | 154 | 7: B1, C2, C3, D27, E21, F2, G13 |
| 7 | (nat-β) | 154 | 7: B1, C2, C3, D27, E21, F2, G13 |
| 8 | (prod) | 110 | 51: A1, A2, A3, A22, B1, B2, B4, B7, B9, B10, C1, C2, C3, C5, C7, C13, C16, D4, D7, D8, D10, D11, D15, D27, D28, E2, E3, E7, E10, E13, E15, E21, F2, F3, G1, G2, G3, G5, G6, G7, G8, G9, G11, G12, G13, G14, G15, G16, H5, H6, H9 |
| 9 | (img) | 91 | 70 |
| 10 | (cubes) | 97 | 64 |
| 11 | (effective) | 107 | 54: A1, A2, A3, A4, A22, B1, B2, B4, B7, B9, B10, C1, C2, C3, C5, C7, C12, C13, C16, D1, D4, D7, D8, D10, D11, D15, D27, D28, E2, E3, E7, E10, E13, E15, E21, F2, F3, G1, G2, G3, G5, G6, G7, G8, G9, G11, G12, G13, G14, G15, G16, H5, H6, H9 |

<!-- end: assumptions -->

A row that states an object with a rule counts as using it. The type of (effective) needs first and last structures, (eqv), and (prod) with no factors for its map objects.

The cases that are independent of each other:

<!-- table: cases -->

| Case | Rows | Of these, only through "Core(Y) is a groupoid" |
|---|---|---|
| (arrow) at j = 0 | 131 | 1: G4 |
| (arrow) at j ≥ 1 | 127 | 4: A5, B3, C4, G4 |
| (prod), no factors | 107 | 1: G4 |
| (prod), two factors | 96 | – |
| (effective) at ≡ | 106 | – |
| (effective) at → | 95 | 14: A5, A15, A16, B3, B6, B11, B17, B19, B20, C4, C11, F5, F16, G4 |

<!-- end: cases -->

### 3.2 Is each one needed?

Use is not yet need. The third column names a model where the other rules hold and this one fails (`what-could-still-go.md` §§3, 3a, unless another place is given), and the fourth a row that is lost without it.

| | Assumption | Model without it | A row that goes |
|---|---|---|---|
| 1 | (coh′) | – (it is the composition of cells) | B1, all of them |
| 2 | (coh-β) | M2 | F1, ΩS¹ ≃ ℤ: every proof that follows a point through an induction computes with it. M2 changes the cells that say what a term is, and no equation between maps or objects |
| 3 | (eqv) | ω-categories that are not complete | B3, a transformation with invertible components comes from a cell ≡ |
| 4 | First structures | – | G1, ℕ |
| | (arrow) at j ≥ 1 | the models 𝒦ₙ, where one j fails (`reviews/free-arrow-check-2026-12-23.md`) | B9, commas as fibrations |
| 5 | Last structures | – | A3, limits; G5, streams |
| 6 | (nat) | a model with one opaque term (`naturality-independence.md` §1). M1 was for an earlier form: with the present (unit) it is no model of the other rules | D28, terms are natural, for a term whose body is hidden. The types in (unit) are written with (nat) too |
| 7 | (nat-β) | M2 | part of the statement of (unit) and (nat), so all rows with a structure (`wanted-results.md` §3.2, finding 3). It is also needed to compute |
| 8 | (prod), no factors | 𝒢 | map objects, so B27 |
| | (prod), two factors | 𝒬 | functions of two arguments are functions on pairs, a row of the first list (`wanted-results.md` §3.2, finding 2). For the 96 rows here it is a short way, and no model shows that one of them needs it |
| 9 | (img) | idempotents split (`img-is-independent.md`) | full subcategories have only the given objects: A13, B6 |
| 10 | (cubes) | 𝒩 (`cells-and-ghost-disks.md` §2.7) | C4, fully faithful and surjective gives an equivalence |
| 11 | (effective) at ≡ | M3, gaunt ω-categories | F1, ΩS¹ ≃ ℤ |
| | (effective) at → | M5, spaces | B27, homs of a glued category |

**The weakest cases** by the project's test are two. *(prod) for two factors* is used by 96 rows, and shown to be needed for one. Most of the 96 have it through L9, whose older proof uses (effective) at → in its place. *(coh-β) and (nat-β)* add no equation between maps or objects that a user sees. They stay because (unit) is stated with them and values are computed with them.

**Opaque definitions** (sheet §10) are used by no row. They are not among the eleven assumptions, since they prove nothing new (`definitions_conservative` in Rocq).

**(cells) and (cubes)** are equivalent, so one is an assumption. The rows use whichever is shorter.

### 3.3 Where this differs from the table in `wanted-results.md`

49 of the rows are on the first list, whose table names the rules. I compared the two. They agree for 39, and A2 has no row of its own there.
- **(tensor) was missing** for van Kampen and paths in groupoids, ΩS¹, effective quotients, Freudenthal and coverings (F1, F6, F7, F15, G10). These proofs use that the glued object is a groupoid. The proof of that from (effective) at ≡ uses a free fibration, so L2 (`groupoids-without-directed-descent.md` §5 says so). It was missing for adjunctions too (A4, B4): a comma is a fibration by L2.
- **D→ was missing** for pointwise Kan extension (B14, D17) in its general form: Theorem A of `pointwise-kan-extension.md` glues along arrows. If the homs of B are groupoids, as the first list says, it is not used.

## 4. The rows

"Rules" lists the separate ones: arrow₊ is (arrow) at j ≥ 1, prod₂ is (prod) for two factors, D≡ and D→ are (effective) at the two types. A † marks a rule that comes only through "Core(Y) is a groupoid" (L7). A row with none of these lists its basic rules instead. (coh′) is in every row. For a row of the first list the place is `wanted-results.md` §3, whose table names the proof.

<!-- table: rows -->

| Row | Proof | Rules | Lemmas used directly |
|---|---|---|---|
| A1 | `wanted-results.md` §3 | arrow₊ | L6 |
| A2 | `monads-and-fractions.md` §2 | arrow₊ | L6 |
| A3 | `wanted-results.md` §3 | first, last | – |
| A4 | `wanted-results-additions.md` §A | arrow₊, prod₂ | L21 |
| A5 | `wanted-results.md` §3 | arrow₊†, (cubes), D≡, D→† | L8 |
| A6 | `remaining-literature-rows.md` §1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L15, L22, L32 |
| A7 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L43 |
| A8 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L43 |
| A9 | `sketched-rows-written-out.md` §1.5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L21, L46 |
| A10 | `standard-results-written-out.md` §8 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L18 |
| A11 | `sketched-rows-written-out.md` §1.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L28, L35 |
| A12 | `sketched-rows-written-out.md` §1.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L18, L32 |
| A13 | `wanted-results-literature-compared.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L15, L16 |
| A14 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L50 |
| A15 | `sketched-rows-written-out.md` §2.2 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L22 |
| A16 | `sketched-rows-written-out.md` §10.1 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L11, L22 |
| A17 | `literature-rows-written-out.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L32 |
| A18 | `literature-rows-written-out.md` §5, Theorem 10 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L4, L5, L9, L18, L42 |
| A19 | `wanted-results-literature-compared.md` §3, §2.5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L34 |
| A20 | `remaining-literature-rows.md` §2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L11, L34 |
| A21 | `wanted-results-literature-compared.md` §3, §3.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L34 |
| A22 | `wanted-results.md` §3 | arrow₊ | L3 |
| A23 | `directed-classifier.md` §0 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L26, L28 |
| A24 | `sketched-rows-written-out.md` §19 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L11, L26, L28, L34 |
| B1 | `wanted-results.md` §3 | coherence only | – |
| B2 | sheet §11 | arrow₊ | L6 |
| B3 | `wanted-results.md` §3 | arrow₊†, (cubes), D≡, D→† | L1, L55 |
| B4 | `wanted-results.md` §3 | arrow₊ | L21 |
| B5 | `last-literature-rows.md` §1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L15, L16, L21, L24, L30, L40 |
| B6 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L22 |
| B7 | `wanted-results.md` §3 | last, arrow₀ | – |
| B8 | `sketched-rows-written-out.md` §11.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L19, L52 |
| B9 | `wanted-results.md` §3 | arrow₊ | L3 |
| B10 | `wanted-results.md` §3 | arrow₊ | L6 |
| B11 | `wanted-rows-derivations.md` §2 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L9 |
| B12 | `sketched-rows-written-out.md` §1.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L28 |
| B13 | `sketched-rows-written-out.md` §1.4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L18, L28, L32 |
| B14 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L46 |
| B15 | `literature-rows-written-out.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L32 |
| B16 | `sketched-rows-written-out.md` §11.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L3, L32, L46 |
| B17 | `sketched-rows-written-out.md` §3.1 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L45 |
| B18 | `sketched-rows-written-out.md` §12.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L45, L47 |
| B19 | `sketched-rows-written-out.md` §12.1 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L11, L21, L22, L45 |
| B20 | `sketched-rows-written-out.md` §3.2 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L22 |
| B21 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L43 |
| B22 | `sketched-rows-written-out.md` §2.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L15, L21, L22, L43 |
| B26 | `filtered-colimits-finality-lax-adjoints.md` §1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L49 |
| B27 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L5, L12 |
| B28 | `sketched-rows-written-out.md` §11.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L3, L28 |
| B29 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L7, L28 |
| B30 | `extension-by-comma.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L15, L16, L28, L32 |
| B31 | `wanted-results-literature-compared.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L12 |
| B32 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L50 |
| B33 | `k-theory-additivity.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L4, L5, L15, L16, L18, L22, L23, L32, L49, L50 |
| C1 | `sketched-rows-written-out.md` §6.1 | arrow₊ | L21, L39 |
| C2 | `wanted-results.md` §3 | (eqv) | L1 |
| C3 | `wanted-results.md` §3 | coherence only | – |
| C4 | `wanted-results.md` §3 | arrow₊†, (cubes), D≡, D→† | L8 |
| C5 | `wanted-results.md` §3 | arrow₊ | L6 |
| C7 | `cocart-as-comma-algebras.md` | arrow₊ | L3, L6 |
| C8 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L53 |
| C10 | `sketched-rows-written-out.md` §17.4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L16, L35 |
| C11 | `sketched-rows-written-out.md` §6.3 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L22, L33 |
| C12 | `sketched-rows-written-out.md` §14.2 | arrow₊, prod₂ | L2, L33 |
| C13 | `sketched-rows-written-out.md` §14.1 | arrow₊ | L21, L39 |
| C14 | `sketched-rows-written-out.md` §6.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L17, L30 |
| C16 | `sketched-rows-written-out.md` §16.2 | arrow₊ | L1, L21 |
| C20 | `sketched-rows-written-out.md` §17.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L21, L23, L48, L56 |
| C21 | `objects-from-homs.md` §2.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L23 |
| C22 | `objects-from-homs.md` §2.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L23 |
| C23 | `sketched-rows-written-out.md` §16.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L34, L35 |
| D1 | `literature-rows-written-out.md` §3 | arrow₊, prod₂ | L33 |
| D2 | `literature-rows-written-out.md` §3; `remaining-literature-rows.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L33, L40 |
| D3 | `literature-rows-written-out.md` §3; `joined-cells-and-orientals.md` §§4, 4a | arrow₊, prod₂, (img), (cubes), D≡, D→ | L33, L40 |
| D4 | `wanted-results.md` §3 | first, last, arrow₀ | – |
| D5 | `filtered-colimits-finality-lax-adjoints.md` §2; `remaining-literature-rows.md` §4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L9, L16, L18 |
| D6 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L18, L53 |
| D7 | `descent-four-variances.md` | arrow₊ | L3 |
| D8 | `filtered-colimits-finality-lax-adjoints.md` §3 | arrow₊, (cubes) | L2, L11, L39 |
| D9 | `filtered-colimits-finality-lax-adjoints.md` §3.1 to 3.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L18, L23, L30, L39, L42 |
| D10 | `wanted-results.md` §3 | last | – |
| D11 | `wanted-results.md` §3 | first, last | – |
| D12 | `last-literature-rows.md` §4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L2, L40 |
| D13 | `sketched-rows-written-out.md` §17.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L16, L35 |
| D15 | `wanted-results.md` §3 | arrow₊ | L6 |
| D16 | `sketched-rows-written-out.md` §17.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L2, L28, L52 |
| D17 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L22, L46 |
| D18 | `wanted-results-literature-compared.md` §3, §2.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L31, L33, L42 |
| D20 | `wanted-results-literature-compared.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L19 |
| D21 | `joined-cells-and-orientals.md` §§2, 3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L26, L40 |
| D22 | `literature-rows-written-out.md` §1 | arrow₊, D≡ | L36 |
| D23 | `sketched-rows-written-out.md` §16.3 | arrow₊, D≡ | L36 |
| D24 | `literature-rows-written-out.md` §1; `joined-cells-and-orientals.md` §1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L16, L18, L23, L36 |
| D26 | `wanted-results.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L7, L24 |
| D27 | `wanted-results.md` §3 | coherence only | – |
| D28 | sheet §11, (nat-c) | first, last | – |
| D29 | `opposites-and-stabilisation.md` §2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L19, L28, L30 |
| D31 | `remaining-literature-rows.md` §5; `last-literature-rows.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L11, L15, L16, L28, L47 |
| D34 | `objects-from-their-squares.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L48 |
| E1 | `sketched-rows-written-out.md` §7 | arrow₊, D≡ | L11, L25 |
| E2 | `sketched-rows-written-out.md` §14.3 | arrow₊ | L21, L39 |
| E3 | `wanted-results-literature-compared.md` §3 | first, last | – |
| E4 | `sketched-rows-written-out.md` §18.1 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L30 |
| E5 | `opposites-and-stabilisation.md` §§3, 4; `blakers-massey-and-pi4.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L23, L30, L41, L44 |
| E6 | `remaining-literature-rows.md` §6 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L16, L23, L44 |
| E7 | `wanted-results-literature-compared.md` §3 | first, last | – |
| E8 | `sketched-rows-written-out.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L15, L21, L28, L35 |
| E9 | `sketched-rows-written-out.md` §18.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L34, L39 |
| E10 | `wanted-results-literature-compared.md` §3 | first | – |
| E11 | `filtered-colimits-finality-lax-adjoints.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L21, L39, L42 |
| E12 | `wanted-results-literature-compared.md` §3; `remaining-literature-rows.md` §7 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L15, L16 |
| E13 | `wanted-results-literature-compared.md` §3 | first | – |
| E14 | `en-algebras-and-additivity.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L16, L23, L30, L44, L48 |
| E15 | `filtered-colimits-finality-lax-adjoints.md` §4 | arrow₊, (cubes) | L44 |
| E16 | `remaining-literature-rows.md` §7; `last-literature-rows.md` §5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L18, L23, L30 |
| E17 | `sketched-rows-written-out.md` §18.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L15, L16, L17 |
| E18 | `remaining-literature-rows.md` §7; `last-literature-rows.md` §2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L15, L16, L26, L40 |
| E20 | `sketched-rows-written-out.md` §18.4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L16, L22, L30, L34, L43 |
| E21 | `sketched-rows-written-out.md` §14.4 | (eqv) | L1 |
| E22 | `tannaka-reconstruction.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L8, L25, L34 |
| F1 | `wanted-results.md` §3 | arrow₊, D≡ | L25 |
| F2 | `wanted-results.md` §3 | coherence only | – |
| F3 | `wanted-results.md` §3 | arrow₊ | L29 |
| F4 | `sketched-rows-written-out.md` §4 | arrow₊, D≡ | L38 |
| F5 | `sketched-rows-written-out.md` §13.2 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L4, L5, L38, L41, L45 |
| F6 | `wanted-results.md` §3 | arrow₊, prod₂, D≡ | L41 |
| F7 | `wanted-results.md` §3 | arrow₊, D≡ | L25 |
| F8 | `blakers-massey-and-pi4.md` §2 | arrow₊, prod₂, D≡ | L4, L5, L29, L41 |
| F9 | `blakers-massey-and-pi4.md` §4 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L4, L5, L41, L51 |
| F10 | `sketched-rows-written-out.md` §13.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L29, L38, L51 |
| F12 | `sketched-rows-written-out.md` §13.4 | arrow₊, (cubes), D≡ | L4, L29, L37, L44 |
| F13 | `wanted-results-literature-compared.md` §3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L4, L5, L12, L13 |
| F14 | `sketched-rows-written-out.md` §10.2 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L11, L47 |
| F15 | `wanted-results.md` §3 | arrow₊, D≡ | L25, L29 |
| F16 | `sketched-rows-written-out.md` §13.1 | arrow₊, prod₂, (img), (cubes), D≡, D→† | L45 |
| F19 | `literature-rows-written-out.md` §5, after Corollary 9 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L21, L32 |
| F20 | `sketched-rows-written-out.md` §12.3 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L29, L38, L49 |
| G1 | `wanted-results.md` §3 | first, last | L11 |
| G2 | `wanted-results.md` §3 | first, last | L11 |
| G3 | `wanted-results.md` §3 | first, last | L11 |
| G4 | `sketched-rows-written-out.md` §8 | arrow₊†, D→† | L7 |
| G5 | `wanted-results.md` §3 | last | – |
| G6 | `sketched-rows-written-out.md` §15.3 | first, last | – |
| G7 | `wanted-results-literature-compared.md` §3 | first | – |
| G8 | `wanted-results-literature-compared.md` §3 | first | – |
| G9 | `sketched-rows-written-out.md` §15.2 | first, last | L11 |
| G10 | `wanted-results.md` §3 | arrow₊, D≡ | L25 |
| G11 | `wanted-results.md` §3 | first | – |
| G12 | `sketched-rows-written-out.md` §15.6, 15.7 | first, last | L11 |
| G13 | `sketched-rows-written-out.md` §15.1 | (eqv) | L1 |
| G14 | `wanted-results.md` §3 | first, arrow₀ | – |
| G15 | `wanted-results-literature-compared.md` §3 | first | – |
| G16 | `wanted-results-literature-compared.md` §3 | last | – |
| H1 | `sketched-rows-written-out.md` §9 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L1, L16 |
| H2 | `segal-families-by-modules.md` | arrow₊, prod₂, (img), (cubes), D≡, D→ | L30 |
| H4 | `wanted-results-literature-compared.md` §3 | D≡ | L13 |
| H5 | `wanted-results-literature-compared.md` §3 | last | – |
| H6 | `wanted-results-literature-compared.md` §3 | last | – |
| H7 | `sketched-rows-written-out.md` §15.5 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L6, L15, L16 |
| H9 | `sketched-rows-written-out.md` §15.4 | last | – |
| H10 | `sketched-rows-written-out.md` §15.6 | arrow₊, prod₂, (img), (cubes), D≡, D→ | L25, L34 |

<!-- end: rows -->

## 5. Items

| Item | Owner |
|---|---|
| A reading of the data: ten rows at random against their proofs, and the entries of L1 to L10 | asked of the coordinator |
| The order of §2.3 | the Rocq threads named in §2.2 |
| When a proof changes: change its line in `tools/row_dependencies.py`, run it with `--write` | whoever changes it |
