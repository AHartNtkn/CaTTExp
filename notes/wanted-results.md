# What we want to prove, and what each result needs from the kernel

*2026-12-23, ledger S106. The rules named in §3 are those of the sheet with (tensor), §8, and with (nat) by contraction, §6. Thread "Verify the repaired inner interchange proof". Argument level. **Checked** (`reviews/wanted-results-and-core-2c-check-2026-12-23.md`): §0.1 stands, Propositions 1 and 2 hold, W3, W4 and W6 applied. Lemma 0 and Proposition 3 are checked in `reviews/pushout-homs-s6-and-lemma0-check-2026-12-23.md`. The wanted results are collected from the spec (chapters 5–9), the checker's vignettes, `ordinary-math.md` and `universe-cost.md`.*

The test for a rule is Anthony's: it must give a result that we want. This note starts from the results.

## 0. Outcome

1. **Every row of the list is derived from the rules on the sheet.** §3 gives the rules, the proof and the reading for each of the 53 rows.
2. **Every rule that adds strength is needed by some row** (§3.2). (C1′) cannot be avoided for exactly one, and shortens another. Opaque definitions are needed by none, and they add no strength.
3. **No wanted result needs a rule about a generic point.** Each such rule has a version that speaks of a family of objects instead of one arbitrary object, and that version is enough (§1).
4. **How well each row is supported** is in the last column of §3, and §3.0 lists what still needs a reader. Of the 53 rows, 9 are a rule or an operation of the sheet and need no proof. **The other 44 have a written proof that someone other than its author read in full.** The former sketches are written out in `standard-results-written-out.md`.
5. **31 rows use (tensor),** in full or in part (21 were counted before `what-the-rows-rest-on.md` §3.3). Most use it through the derived statement (lift→), what an arrow into a limit is (sheet §11). Until 2026-12-23 this was a clause of the rule for limits (ledger S113, §3.2a).

*§§1, 2, 4 and 5 are older than the final rules. They explain how the rules were chosen. "The new transport and descent" there is what is now (DESC) and (DESC-maps), and (gen) is now a theorem from (cells).*

## 1. "For every object" as one map

A user who proves something for every object b of B has two ways to say it.

| | One arbitrary object | A family of objects |
|---|---|---|
| The assumption | b : ⊤ → B | a groupoid G and a map b : G → B |
| The proof is | a term in a longer context, which a rule must bind | an ordinary term. Put G := Core(B), the collection of all objects of B, and it is **one map out of Core(B)** |
| Form of a rule that uses it | a premise under a binder, or FULL | a CaTT operation: finite data in, a cell out |

*Example.* "f : A → B hits every object up to isomorphism."
- One object: from b : ⊤ → B we build a : ⊤ → A and f a ≅ b.
- Family: we build s : Core(B) → A and f s ≅ (the inclusion Core(B) → B).

In the cases I looked at, the second proof is the first one written with b : G → B. Limits, commas and homs are available over G, and their value at one b is what one expects, by pasting of pullbacks. Initial models and colimits are available over G too, but that their value at one b is the initial model at b is a case of descent (**T**). So a proof that uses them in the fibres needs T as well.

**What the difference is worth.** The model of `without-fibration-types.md` §3 has an object B with no points that is not empty. There, everything holds "at every object of B", and nothing follows. In the version with families the assumption is a map out of Core(B), and in that model it carries the information it should. So the rules on points were needed only to pass from the first column to the second. That is strength about models in which points say too little, and we do not want it for its own sake.

**The rules, one by one:**

| Rule on points | With a family | What it then needs |
|---|---|---|
| (W), (wh): a map to a groupoid B with contractible fibres is invertible | take G := B. The fibre over the family 1_B is the map itself | **nothing**: premise and conclusion are the same |
| Lemma GM: a monic map to a groupoid that lifts every point is invertible | a monic map with a section | nothing, it is known |
| (INV-grpd), cells over a groupoid | the same as (W) | nothing |
| (G-abs): a section over a groupoid from its value at a point | the value on the family 1_G is the section | nothing |
| (EQ-pt): fully faithful, and every object lifts | Core(W) → W lifts through v : J → W | (gen), §2 |
| (INV-pt): a pseudo cell between maps W → Z that is invertible at every object | it is invertible after restriction to Core(W) | (gen), §2 |
| (T-hom-pt): C is an n-category if its homs are (n−1)-categories | the homs over Core(C) × Core(C) | (gen), and transport in both directions |

*Limits of this.* The rewriting from the left column to the right is done by the user, or by the surface. It is not automatic in one case: a construction at b that uses functions *out of* an object depending on b (§4). There is also one use inside the kernel's own theory for which I have no version with families: moving an invertible cell past a groupoid on its right (§5.1).

## 2. Objects and all arrows determine an ω-category

Write ι : Core(W) → W for the collection of objects of W, and Img(ι) for the full image of `full-by-image.md` §1: the initial object over W that contains the objects of W and has all arrows of W between them.

*This is the operation (gen) of `core-and-points-operations.md` §2A, found there and in `reviews/full-by-image-check-2026-12-23.md` §4 independently. An earlier version of this note called it (obj).*

```
(gen)   arity:   W : ⋆
        type:    Inv( Img(ι) → W )
```
In words: W has no more in it than its objects and the arrows between them.

> **Proposition 1.** Given (gen): if v : J → W is fully faithful and Core(W) → W lifts through v, then v is an equivalence. Conversely, this statement gives (gen).

*Proof.*
- J is fully faithful over W and receives Core(W). So it has the structure that Img(ι) is the initial example of. This gives a map Img(ι) → J over W, and by (gen) a map s : W → J with v s ≅ 1.
- A fully faithful map is monic, by lifting the equivalence between two images, its inverse and the cancellations (`eq-pt-derivation.md` §3). From v s v ≅ v we get s v ≅ 1.
- Conversely, Img(ι) → W is fully faithful by its construction, and Core(W) lifts to it, also by construction. ∎

> **Proposition 2.** Given (gen): a pseudo cell α between maps W → Z that is invertible on Core(W) is invertible.

*Proof.* This is Proposition 3 of `collage-rule.md` §5, with one change. There J → W is the part of W on which α is invertible. It is shown to be fully faithful by the calculus of invertible cells, which the reduced kernel has. Step 4 there lifts a generic point. Here ι lifts, because ι ; α is invertible. Then use Proposition 1 in place of (EQ-pt). ∎

*Wanted because:*
- a functor that is fully faithful and essentially surjective is an equivalence;
- a natural transformation (pseudo) whose components are isomorphisms is a natural isomorphism;
- a functor into a full subcategory is a functor whose values lie in it (`full-by-image.md` §3, where it replaces (EQ-pt)).

*Is it a new rule?* **No longer:** since (cells) is on the sheet, (gen) is a theorem (`gen-from-cells.md` §0). What follows is the earlier discussion. Statements of this kind were derived in the old kernel, by gluing over an arrow. `collage-rule.md` §4 records that the pseudo half of descent cannot give it, and that the lax half does. So:
- if the new transport and descent include gluing over a **lax** arrow, (gen) may be a lemma. The old proof has to be redone, because some of its steps test at points;
- if they do not, (gen) is one operation with one argument, no binder and no FULL.

It is true in the reference model. It is also true in the model of `without-fibration-types.md` §3, so that model is no reason to expect it to be independent of transport.

## 3. The list, by result

*Made exact 2026-12-23 against the sheet of that day.* The column "Rules" names the rules that the proof uses, including what its lemmas use. **Every row also uses the coherence rule with (coh-β),** which is not repeated. In a row that names a later rule, first and last structures, (shape) and (eqv) are not repeated either, because the later rules are stated with them.

| Name | Rule of the sheet |
|---|---|
| eqv | (eqv), §4 |
| first, last | first and last structures with (form), (lift), (unit), (nat), (nat-β), §6. Uniqueness is (nat) at the type h ≡ [τ], with (unit) for its value at h = 1, so it is part of both |
| nat | (nat) at any type C, §6. That terms are natural, (nat-c), is a case of it, §11 |
| tensor | (arrow) at j ≥ 1, §6. The proofs use it as (tensor), or as (lift→), arrows into a limit. Both are derived from it, §11 |
| shape | (arrow) at j = 0, §6, for the arrow as an input. (shape) for disks of dimension ≥ 2, and with it the k-cells in the lifting rules, needs j ≥ 1 too, §11 |
| img, cells | (img), (cells), §6 |
| D≡, D→ | (effective) for cocartesian families at T = ≡ and at T = →, §7, with (DESC) and (DESC-maps) as derived. Which derived statement each row uses: `wanted-rows-by-the-single-rule.md` |
| D⁻ | their images for cartesian fibrations, §7. They follow from D≡ and D→ (`descent-is-effectivity.md`; `second-variance-from-the-first.md`), so no row lists them |
| A1, C1′ | (prod) at n = 0 and at n = 2, §8 |

"**cells, img, D≡**" is the cost of (gen): the proof lifts cells dimension by dimension over ℕ, and the step from n to n + 1 splits ℕ into 0 and the successors, which is stability of coproducts. (A1) is needed wherever a D occurs, because the map objects in (DESC-maps) discard the parameter W.

**What the rows owe to the cores** (2026-12-23). "Core(Y) is a groupoid" was a clause of the rule for last structures. It is now a theorem, (core-grpd) of sheet §11, from (effective) at → and (tensor). So the rows with (gen) or (img) rest on **D→ and tensor** as well, through this one theorem. Seven rows have D→ for this reason only, and their column "Rules" names what the proof uses *besides* (core-grpd). "ℕ is a groupoid" and "a pushout of groupoids is a groupoid" were proved with the core too. They have proofs from D≡ and tensor (`groupoids-without-directed-descent.md`, read), so ΩS¹, the sets ℕ and ℤ, effective quotients, BAut(F), coverings and Freudenthal do not need D→. The full recount is in §5 there. No result is lost.

### 3.0 Support

*Every row is at argument level: by hand, not formalised.* The column "Support" says:
- **rule**: the result is a rule or an operation of the sheet, so there is nothing to prove. The machine check of these rows in the column "Read in" was made with the native checker under the earlier rule for limits, and has to be repeated when the checker has the present one.
- **read**: a written proof, read in full by someone who did not write it.

**No row needs a reader now** (2026-12-23).

### Composition and constructions

| Result | Example | Rules | Proof | Read in | Support |
|---|---|---|---|---|---|
| Associativity, units, pentagon, Eckmann–Hilton | vignettes 01, 03 | coherence only | spec ch. 2 | native checker | rule |
| Lax naturality, with its direction | vignette 02 | coherence only | spec ch. 2 | native checker | rule |
| Products, pullbacks, commas, hom objects, algebras of a monad | vignettes 04, 14 | last, shape | the rule itself | native checker, under the earlier rule for limits | rule |
| Function objects A\C and C/A for the Gray tensor | vignettes 15, 25 | last | the rule itself | native checker, the same | rule |
| Function objects for ×: ordinary functions, currying | ℕ → (ℕ → ℕ) | last | the rule itself, source A × W | `reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` | rule |
| Functions of two arguments are functions on pairs, for sets and groupoids, variables included. A functor of two variables is a functor on the product | x ↦ f(x, x) for f : (A, A ▸ C); a monoidal product as a functor C × C → C | A1, C1′, last | `product-comparison.md` §3 | `reviews/product-comparison-check-2026-12-23.md` | read |
| ℕ, lists, trees, ℤ with their recursion; associativity of + | vignettes 05, 06, 13 | first | the rule itself | native checker | rule |
| Free ω-categories, localisations, truncations ‖X‖ₙ, S¹, spheres | vignettes 07, 22 | first, shape | the rule itself | native checker | rule |
| Induction on ℕ and on these objects | a property of all n | first, last | `standard-results-written-out.md` §6 | `reviews/standard-results-5-8-check-2026-12-23.md` §2 | read |
| Streams and trees with fixed or label-dependent branching, corecursion and coinduction; the behaviour of an automaton | n ↦ (n, n + 1, …); infinite binary trees with leaves | last | `ad-hoc-primitives.md` §2.3 | `reviews/first-or-last-structure-check-2026-12-23.md` | read |
| A construction for an arbitrary model commutes with maps of models. Two that agree in the free model agree in every model | the product of a list, taken from the left or from the right | first, nat | (nat-c), sheet §11; `ad-hoc-primitives.md` §2.3 | `reviews/first-or-last-structure-check-2026-12-23.md` | read |
| A map given by a formula on a variable element, x ↦ t(x), is a map, and is determined by the formula | f is an equivalence if composing with f is one on maps out of every W | last, nat | the same | the same | read |

### Equivalences

| Result | Example | Rules | Proof | Read in | Support |
|---|---|---|---|---|---|
| Inverses are unique; composites; two out of three |  | eqv | `invertible-cells-by-coherence.md` §§3–4 | `reviews/invertible-cells-by-coherence-s2-s4-check-2026-12-23.md` | read |
| A structure moves along an equivalence that a user proved | a monoid along A ≃ B | eqv | (ind), spec ch. 3 | `reviews/invertible-cells-by-coherence-s2-s4-check-2026-12-23.md` | read |
| Fully faithful and essentially surjective implies equivalence; the same for "equivalence on objects and on all homs" | a category and its skeleton | cells, D≡ | §2, Proposition 1; (gen) from (cells): `gen-from-cells.md` §0 | `reviews/wanted-results-and-core-2c-check-2026-12-23.md`, `reviews/gen-from-cells-check-2026-12-23.md` | read |
| A functor is an equivalence if it is one on cells of every dimension | comparing two presentations dimension by dimension | cells, tensor in part | the rule itself | `reviews/cells-rule-soundness-2026-12-23.md` | rule |
| A pseudo-natural transformation is invertible if its components are |  | cells, D≡ | §2, Proposition 2 | `reviews/wanted-results-and-core-2c-check-2026-12-23.md` | read |
| A map to a groupoid with contractible fibres is an equivalence; if there is exactly one y for each x, there is a function x ↦ y | inverses, choosing a limit | last | §1, the family of all fibres | `reviews/wanted-results-and-core-2c-check-2026-12-23.md` | read |
| An adjoint from a universal arrow at each object | free monoid on each set | cells, img, D≡, C1′, tensor | `wanted-rows-derivations.md` §3, with `equivalences-without-directed-descent.md` §2 | `reviews/wanted-rows-derivations-check-2026-12-23.md` | read |
| Adjoints are unique and compose; an adjunction as L ↓ D ≃ C ↓ U; a right adjoint preserves every limit cone that exists; it is fully faithful iff its counit is invertible. Units and counits are pseudo | base change, reflective subcategories | last, shape, eqv, tensor; for the limit cones also C1′ (Lemma 4 of the note: adjunctions act on Fun(J, –)) | `standard-results-written-out.md` §§1–3; limit cones: `wanted-results-additions.md` §A | `reviews/standard-results-adjunctions-check-2026-12-23.md`; limit cones: `reviews/wanted-results-last-rows-check-2026-12-23.md` §3 | read |
| Mates under adjunctions, for pseudo cells | base change maps | eqv | `standard-results-written-out.md` §4 | `reviews/standard-results-adjunctions-check-2026-12-23.md` | read |

### Cores and truncation levels

| Result | Example | Rules | Proof | Read in | Support |
|---|---|---|---|---|---|
| Core(Y) exists, is a groupoid, and has the maps from groupoids to Y |  | last, eqv, tensor, D→ | `signature-places.md` §3; §4, Lemma 0 (ι monic) | `reviews/signature-places-check-2026-12-23.md`, `reviews/wanted-results-and-core-2c-check-2026-12-23.md` | read |
| The (∞,k)-core for k ≥ 2 | the (∞,1)-part of an ω-category | cells, img, D≡, D→, C1′, tensor | `k-core-by-classifier.md` | `reviews/k-core-by-classifier-check-2026-12-23.md` | read |
| ℕ is a groupoid; colimits and localisations of (∞,k)-categories are (∞,k)-categories | a pushout of categories has no directed 2-cells | k = 0 (ℕ, colimits of groupoids): first, last, eqv, tensor, D≡. k ≥ 1: as in the row above | k = 0: `groupoids-without-directed-descent.md` (read). k ≥ 1: `lost-results-still-wanted.md` §1. Entries of type → with a parameter also use P(A, Dⁿ) ≃ A × Dⁿ, `one-comparison-principle.md` §3 | `reviews/colimits-fibre-by-fibre-check-2026-12-23.md` | read |
| ℕ, ℤ, Bool are sets; 0 ≠ 1 |  | first, last, D≡, tensor | `descent-and-what-it-gives.md` §§4.6, 4.7 | `reviews/homs-of-glued-objects-check-2026-12-23.md`, `reviews/lost-results-triage-check-first-half-2026-12-23.md` | read |
| Limits of n-categories are n-categories, commas and lax limits included; homs lower the level | the comma of two functors of categories | last, tensor in part | §3.1, Lemma 1 | `reviews/wanted-results-last-rows-check-2026-12-23.md` §1; `reviews/wanted-results-lemmas-and-kan-second-reading-2026-12-23.md` §1 | read |
| Functors into an n-category form an n-category; functions into a set form a set | functors C → D between categories; sequences ℕ → ℚ | last, eqv, C1′ | §3.1, Lemma 2. Lemma 3 is a second proof; with (effective) as it is on the sheet now it uses (C1′) as well (`wanted-rows-by-the-single-rule.md` §4) | `reviews/wanted-results-last-rows-check-2026-12-23.md` §2; `reviews/wanted-results-lemmas-and-kan-second-reading-2026-12-23.md` §§2, 3 | read |
| Lists and trees over n-categories form an n-category; so do coproducts (n ≥ 0) | lists of integers form a set | cells, img, D≡, C1′, tensor in part | `lost-results-still-wanted.md` §3; for groupoids of labels D≡ and Lemma 2, `descent-and-what-it-gives.md` §4.7 | `reviews/colimits-fibre-by-fibre-check-2026-12-23.md` | read |
| An object is an n-category if its homs are (n−1)-categories | ⟦D¹⟧ is a category | cells, img, D≡, C1′, tensor | `wanted-rows-derivations.md` §4, with `equivalences-without-directed-descent.md` §2 | `reviews/wanted-rows-derivations-check-2026-12-23.md` | read |
| Pasting diagrams of dimension n are n-categories; a free category on a graph is a category |  | cells, img, D≡, D→, C1′, tensor | `descent-and-what-it-gives.md` §§4.5, 4.8 | `reviews/homs-of-glued-objects-check-2026-12-23.md` | read |
| Every map to a groupoid factors as an n-connected one followed by an n-truncated one | image of a map | first, last, eqv; tensor when the source is not a groupoid | `wanted-rows-second-batch.md` §3 | `reviews/coverings-and-connected-maps-check-2026-12-23.md` | read |

### Families, gluing, homs

| Result | Example | Rules | Proof | Read in | Support |
|---|---|---|---|---|---|
| Coproducts are disjoint and stable under pullback |  | D≡, tensor | `descent-and-what-it-gives.md` §§4.6, 4.11 | `reviews/homs-of-glued-objects-check-2026-12-23.md`, `reviews/lost-results-triage-check-first-half-2026-12-23.md` | read |
| A family over a colimit is given piece by piece | the cover of S¹ with fibre ℤ | cells, img, D≡, D→, C1′, tensor | (DESC); every finite index: `descent-finite-colimits.md` | `reviews/descent-finite-colimits-check-2026-12-23.md` | read |
| ΩS¹ ≃ ℤ; words in a free group |  | D≡, tensor | `descent-and-what-it-gives.md` §§4.1, 4.2 | `reviews/homs-of-glued-objects-check-2026-12-23.md` | read |
| Paths in a graph; homs of a suspension, of a collage, of a lax pushout; paths in a pushout of groupoids (van Kampen) | the join of two categories; π₁ of a figure eight | cells, img, D≡, D→, C1′, tensor; for groupoids D≡ and tensor only | `descent-and-what-it-gives.md` §§3, 4.3, 4.4 | `reviews/homs-of-glued-objects-check-2026-12-23.md` | read |
| Quotients of sets are effective | ℚ from ℤ × ℕ | first, D≡, tensor | `descent-and-what-it-gives.md` §4.10 | `reviews/homs-of-glued-objects-check-2026-12-23.md`, `reviews/u1-and-effective-quotients-check-2026-12-23.md` | read |
| Families by recursion on ℕ, with known fibres, for positive steps | Aⁿ | first, D≡, tensor | `wanted-rows-derivations.md` §1 | `reviews/wanted-rows-derivations-check-2026-12-23.md` | read |
| The Yoneda lemma | maps of families out of a ↓ C | last, shape, tensor | `yoneda-kan-and-quotients.md` §2 | `reviews/yoneda-kan-check-2026-12-23.md` | read |
| Right Kan extension of families |  | first, last, tensor | `kan-extensions-with-a-universe.md` §1 | `reviews/kan-extensions-with-a-universe-check-2026-12-27.md` | read |
| Left Kan extension of families |  | first, last, tensor | `yoneda-kan-and-quotients.md` §3, with `equivalences-without-directed-descent.md` §3 | `reviews/yoneda-kan-check-2026-12-23.md` | read |
| Colimits and localisations of families are computed fibre by fibre; the pointwise formula for Lan | the value of Lan_f E at b | first, last, tensor; for localisation at a family over a base that is not a groupoid also cells, img, D≡, D→, C1′ | `lost-results-still-wanted.md` §2, with `equivalences-without-directed-descent.md` §3 | `reviews/colimits-fibre-by-fibre-check-2026-12-23.md` | read |
| The total object of a family is the lax colimit of its fibres | Grothendieck construction | cells, img, D≡, D→, C1′, tensor | `universality-new-kernel.md` §5, with `universal-from-descent.md` | `reviews/u-lax-check-2026-12-23.md` | read |
| Lax, oplax and marked limits and colimits | inserters, collages | first, last, shape | the rule itself | `reviews/sheet-section-6-draft-check-2026-12-23.md` | rule |
| Homs of a localisation; localisation and products; calculus of fractions | zigzags, sheafification | cells, img, D≡, D→, C1′, tensor | homs: `standard-results-written-out.md` §7; `wanted-results-additions.md` §C; fractions: `monads-and-fractions.md` §5. The two others need less: products no D, a reflective subcategory (gen) at most | `reviews/wanted-results-last-rows-check-2026-12-23.md` §5; `reviews/monads-and-fractions-4-6-check-2026-12-23.md`, `reviews/monads-and-fractions-lemma-m-theorem-3-check-2026-12-23.md`; homs: `reviews/standard-results-5-8-check-2026-12-23.md` §3 | read |

### Objects that classify, and what they give

| Result | Example | Rules | Proof | Read in | Support |
|---|---|---|---|---|---|
| Full subcategory on the objects with a property | commutative monoids | cells, img, D≡ | `full-by-image.md` §§3, 4 | `reviews/full-by-image-check-2026-12-23.md` | read |
| The object of finite sets, BAut(F) for a groupoid F, classify families over groupoids |  | first, last, D≡, tensor | `wanted-rows-derivations.md` §5 | `reviews/baut-classifier-check-2026-12-23.md` | read |
| The category of the fibres of a given family; functors into it are families | the category of finite sets; the simplex category, as the (∞,1)-core of the object for the ordinals | cells, img, D≡, D→, C1′, tensor | `directed-classifier.md` | `reviews/directed-classifier-check-2026-12-23.md` | read |
| Kleisli object, coherent monads with their algebras, monadicity, coherent adjunctions | monoids; groups over sets | cells, img, D≡, D→, C1′, tensor | `monads-and-fractions.md`, with `second-variance-from-the-first.md` §§3, 4 for contravariant families | `reviews/monads-and-fractions-check-2026-12-23.md`, `reviews/monads-and-fractions-4-6-check-2026-12-23.md`, `reviews/monads-and-fractions-lemma-m-theorem-3-check-2026-12-23.md` | read |
| Limits and colimits in an object C from a cone for each diagram; pointwise Kan extension into C along f : A → B, when the homs of B are groupoids | products in the category of finite sets | cells, img, D≡, C1′, tensor; D→ too if the homs of B are not groupoids | limits and colimits: `standard-results-written-out.md` §5; Kan extension: `wanted-results-additions.md` §B, with `equivalences-without-directed-descent.md` §2 | `reviews/wanted-results-last-rows-check-2026-12-23.md` §4; read again by this thread; limits and colimits: `reviews/standard-results-5-8-check-2026-12-23.md` §1 | read |
| BM: a monoid is a category with one object. Functors BM → C are monoid maps, for a 1-category C | the loops of BG are G | cells, img, D≡, D→, C1′, tensor | `wanted-rows-second-batch.md` §1 | `reviews/wanted-rows-second-batch-check-2026-12-23.md` | read |
| The opposite category, and the hom functor | presheaves on C | cells, img, D≡, D→, C1′, tensor | `wanted-rows-second-batch.md` §4 | `reviews/wanted-rows-second-batch-check-2026-12-23.md` | read |
| Families of n-categories over a groupoid X live over its (n+1)-truncation; paths in a truncation |  | cells, img, D≡, D→, C1′, tensor | `wanted-rows-second-batch.md` §5.1 | `reviews/wanted-rows-second-batch-check-2026-12-23.md` | read |
| Connected coverings are the subgroups of the fundamental group | coverings of S¹ | first, last, eqv, D≡, tensor | `wanted-rows-second-batch.md` §2 | `reviews/coverings-and-connected-maps-check-2026-12-23.md` | read |
| Freudenthal; πₙ(Sⁿ) ≃ ℤ |  | first, last, eqv, D≡, C1′, tensor (`groupoids-without-directed-descent.md` §4, Lemma 4) | `wanted-rows-second-batch.md` §§5.2–5.4. `wanted-rows-second-batch.md` §5.1a replaces §5.1 | `reviews/wanted-rows-second-batch-check-2026-12-23.md`; §5.1a: `reviews/freudenthal-without-lax-square-check-2026-12-23.md` | read |

*Not wanted from the kernel:* objects of all sets, of all presheaves, or of truth values, since there are no universes. A family by recursion on ℕ whose step uses the family as the source of a function object is not derivable, and is not on the list.

### 3.1 Rows that had no written proof

*Lemma 1 for cells and Lemma 2 are by "Find unbiased rules for the kernel" (`reviews/wanted-results-last-rows-check-2026-12-23.md` §§1, 2), and are read here.*

> **Lemma 1.** A limit of n-categories is an n-category, also when its entries are cells of any dimension and type, as in a comma. A\C is one if C is. If C is an n-category, n ≥ 0, then its homs are (n−1)-categories.

*Proof.* C is `trunc n` when δ_n : C_mC → P_{n+2}(C) is invertible. Both sides are limits built from C by cotensors with fixed shapes on the right.
- *Entries of type ≡, and A\C.* The two sides commute with these limits and with A\–, since maps A ⊗ (W ⊗ ⟦Dʲ⟧) → C are maps (A ⊗ W) ⊗ ⟦Dʲ⟧ → C.
- *Entries of type →.* It is enough that [I, C] is an n-category. It is C/I, since both have the maps W ⊗ I → C as W-points, and `trunc n` is closed under residuals (sheet §11, by (T-fill) at a shape input: an (n+1)-cell of C/I over W is a multimap (W, ⟦Dⁿ⁺¹⟧, I ▸ C), and its middle input is a shape). At n = −1, [I, –] preserves C × C. (This proof is R1 of `reviews/wanted-results-lemmas-and-kan-second-reading-2026-12-23.md`. The earlier one here built squares.)
- *Homs, for n ≥ 1 by (lift→).* For n ≥ 1, the map δ_{n−1} of Hom_C(x, y) is the part of δ_n over the pair (x, y) of objects. For n = 0, the map δ₀ over (x, y) is an equivalence from the object of cells x ≡ y to Hom_C(x, y)², and it factors through the diagonal δ₋₁ of Hom_C(x, y). So the diagonal has a right inverse. It also has a retraction, so it is invertible. ∎

> **Lemma 2.** If C is an n-category, n ≥ −1, then so is Fun(A, C), the function object for ×. If S is a groupoid, so is Fun(A, S).

*Proof, with (C1′).* Maps A × W → C are the maps A ⊗ W → C with mix(A|W), and mix is a property. So Fun(A, C) → A\C is monic, and A\C is an n-category by Lemma 1. Let M → N be monic and N an n-category.
- For n ≥ 0, let (f, g) be the universal pair of parallel (n+1)-cells of M and x the n-source of f. In N the pair is joined to (1_x, 1_x). P_{n+2}(M) → P_{n+2}(N) is monic, so it is joined in M. This is a section of δ_n, which has a retraction. For n = −1 take the first of two maps.
- For groupoids: a monic into a groupoid has a groupoid as source (`what-could-still-go.md` §1.4). ∎

*Remark.* For a groupoid S the map Fun(A, S) → A\S is even an equivalence. This says more than the lemma. The mixed cells have a parameter on their right, so that they are invertible in S is Corollary B of `groupoid-on-the-right.md`, not the datum of S alone.

> **Lemma 3.** Lemma 2 also holds without (C1′), with (cells), (img), (tensor) and descent.

*Proof.* Let P(X, K) be X ⊗ K with its mixed cells inverted.
1. P(X, K) ≃ X × K implies P(X, K ⊗ I) ≃ X × (K ⊗ I), by (C2) at the projection X × K → K (`one-comparison-principle.md` §3, Theorem 2, step 1). Both sides preserve pushouts in K. It holds at ∅, since X × – has a right adjoint. So the comparison holds for every K built from ∅ and ⊤ by – ⊗ I and pushouts, and for the family over ℕ of the K_j := ⟦Dʲ⟧ ⊗ L, with L such a shape.
2. Let F := Fun(A, C). By (cells), δ_n of F is invertible if it is on j-cells over every groupoid V, uniformly in j. (A family of j-cells over V → ℕ has the source D ×_ℕ V, the part of V ⊗ D over the diagonal, as in step 3 of Theorem 2 there.) These are maps A × V × K → C with K = ⟦Dʲ⟧ ⊗ L, where L is ⟦Dⁿ⟧ or the shape of a parallel pair of (n+1)-cells. (V ⊗ K ≃ V × K by `groupoid-on-the-left.md` and 1.)
3. By 1 these are the maps (A × V) ⊗ K → C with invertible mixed cells, a monic part of the maps K → (A × V)\C, natural in K. As (A × V)\C is an n-category, a pair (f, g) in the part is joined to (1_x, 1_x), and x is a restriction of f, so it is in the part too. So δ_n is invertible on j-cells.
4. For a groupoid S use the shapes L = ⟦D⁰⟧ and ⟦D¹⟧ in the same way, with (A × V)\S a groupoid. ∎

*Where (tensor) enters.* `trunc n` speaks of the free disks ⟦Dⁿ⟧, and step 1 reaches them as ⟦Dⁿ⁻¹⟧ ⊗ I with collapsed ends. *Read* (`reviews/wanted-results-lemmas-and-kan-second-reading-2026-12-23.md` §3): it holds, with these points. So the row does not depend on (C1′). With (C1′) the proof is short and needs neither descent nor (tensor), since Lemma 2 uses Lemma 1 only for A\C.

## 3.2 The list, by rule

*There are 53 rows. "Needs" means that the proof we have uses the rule, not that no other proof exists. Where a model shows that the rule cannot be avoided, it is named.*

| Rule | Rows | What is lost without it | Can it be avoided? |
|---|---|---|---|
| coherence, (coh-β) | all | (coh-β) is the computation rule of path induction. Every proof that follows a point through an induction uses it | no |
| (eqv) | all rows with (gen) or Core, and those that name it | a user's equivalence does not give a cell of type ≡; Core(Y) → Y need not be monic | no: without completeness Lemma 0 is false |
| first structures | ℕ, colimits, free objects and everything built from them | | no |
| last structures, with sources A ⊗ W, W ⊗ A | limits, commas, A\C, C/A; [⟦D¹⟧, –] is used to state fibrations | | no |
| … with source A × W | ordinary functions, natural transformations, classifiers | | it is the source N ×_P W at P = ⊤ (`what-could-still-go.md` §1.2) |
| … with source \|W\|, or a groupoid datum on the carrier | **none** | | **yes, gone** (2026-12-23). The core is a last structure with ordinary entries (`signature-places.md` §3), and the (∞,k)-core is constructed (`k-core-by-classifier.md`), both read |
| … with source N ×_P W, P a groupoid | loci in ℕ, functions between members of a family | | not known |
| … with source N ×_P W, P any object | Kan extensions and colimits of families, the classifiers. It contains (universal) at ≡ (`equivalences-without-directed-descent.md` §3) | | not known |
| … with the carrier in a target | streams, trees, automata | | streams and fixed branching: yes (`coinductive.md` §§1, 2). Label-dependent branching: not without coproducts being stable |
| (nat) | the two rows on naturality. The types of morphisms are written with it, so (unit) needs it too. Uniqueness is (unit) now | naturality of opaque terms | not for opaque terms: a model of the other rules with one unknown term refutes it (`naturality-independence.md` §1, read). For visible terms instance by instance (`naturality-from-bodies.md`, unread) |
| (nat-β) | all rows with first or last structures: the morphism 1_σ is written with its cell, and (unit) and (nat) speak of 1_σ (finding 3) | (unit) cannot be stated. Nothing says which cell (nat) gives, and a closed loop in the circle can fail to be a power of ℓ (`ad-hoc-primitives.md` §2.3) | not in this form of the rule |
| (arrow) at j = 0 | commas, free objects beside other inputs, transport, so all rows with a D | directed cells and maps out of ⟦D¹⟧ are unrelated | no |
| (cells) | 19: its own row, all rows with (gen), and all rows with D→ | full faithfulness and surjectivity give no inverse | no: the model 𝒩 of `cells-and-ghost-disks.md` §2.7 satisfies all other rules, (tensor) and descent included (`reviews/tensor-rule-independence-second-check-2026-12-23.md` §5) |
| (img) | 16: full subcategories, the rows whose proofs take a full image (`img-is-independent.md` §3), and all rows with D→. (gen) does not need it | an object of a full subcategory need not have the property | no: ω-categories in which idempotents split satisfy all other rules, and a full image gains retracts there (`img-is-independent.md`, read) |
| D≡ | **26,** one of them in part | ΩS¹, disjoint coproducts, "ℕ is a set" | no: sets with discrete homs (`descent-vs-init.md`) |
| D→ | **14,** two of them in part, with the cores and colimits of (∞,k)-categories, and 7 more through (core-grpd) only (`groupoids-without-directed-descent.md` §5). Before the core rested on it there were 11 (`equivalences-without-directed-descent.md` §4): homs of suspensions, graphs and localisations, total objects, the classifier of a family and what follows from it | | no: ∞-groupoids satisfy all other rules (`reviews/effective-with-pullback-check-2026-12-23.md` §3) |
| D⁻ | **0.** It follows from D≡ and D→, for every base and map (`second-variance-from-the-first.md`, read; `descent-is-effectivity.md` §5, a second proof, read) | | **yes** |
| (A1) | the row on pairs, and every row with a D (26) | an argument cannot be discarded, so (DESC-maps) cannot be stated | no: the model 𝒢 (`what-could-still-go.md` §3a, correction). It is not a case of (shape), since the points of a diagram are multimaps ( ▸ X) |
| (arrow) at j ≥ 1, was (tensor) | **31**, 8 of them in part. 21 are listed in §3.2a, and 10 more use it through commas or through "a glued groupoid is a groupoid" (`what-the-rows-rest-on.md` §3.3): Yoneda, comma projections and free fibrations as fibrations, homs lower the level | a square is not known to be built from its sides and a 2-cell | no: a model of all the other rules, in which a 2-cell need not be an arrow of a hom (`tensor-rule-independence.md` §1a, read). For each j ≥ 1 there is a model in which only the case j fails (`reviews/free-arrow-check-2026-12-23.md` §4) |
| (C1′) | **2:** functions of two arguments are functions on pairs; functors into an n-category form an n-category | the first row. For the second the longer proof (§3.1, Lemma 3) uses it too, since (effective) is stated with a plain pushout. *Nine more rows* use it as the short way to test an equivalence on objects and homs (`equivalences-without-directed-descent.md` §1). The rows with D→ use it too, in the derivation of (DESC-maps) at → (`wanted-rows-by-the-single-rule.md` §4). *Which form:* that derivation, and with it Lemma 3, needs only the case where one factor is a groupoid, (prod-K) of `one-comparison-principle.md` §3. Whether that is weaker than (C1′) is not known | no: the model 𝒬 (`product-comparison.md` §1) |
| opaque definitions | **none** | no result. A body can be replaced without checking its uses again | unfolding removes them |

**Findings.**
1. **Every rule that adds strength is used by a row.** Opaque definitions are the only item with no row. They add no strength and are kept for a practical reason, which the sheet should say.
2. **(C1′) is known to be indispensable for a single row.** 18 entries name it. It also shortens the proof that functors into an n-category form one. Four proofs cited it for something else, and none of them needs it. They are corrected (§3.3). So the case for (C1′) is functions on pairs. (Since it is there, other proofs may use it: that removes D→ and D⁻ from the test of full faithfulness on objects, `equivalences-without-directed-descent.md`.) The model 𝒬 shows that the row cannot be had without it.
3. **(nat-β) is part of the statement of the rule.** With (nat) by contraction, the morphism 1_σ has the cell of (nat-β) at each entry that is not a carrier. So (unit), and (nat) itself, are stated with it, and every row with a first or last structure uses it. T(1) ≡ 1 at a target T that is not a carrier, which (nat-c) needs, is also (nat-β). It is needed to compute as well: canonicity fails without it (`ad-hoc-primitives.md` §2.3). Under the earlier form no row cited it, and its only reason was canonicity.
4. **Some generality in the clauses has no row.**
   - *Targets of last structures that contain a colimit.* Streams, trees and automata have `lim` targets. Finitely branching transition systems would need more, and nobody has asked for them.
   - *Sources that contain nested first or last structures.* The sheet already says how to rewrite nested first ones. Coinductive objects inside a source have no row.
   - *(DESC) at → for a general span.* The lax pushout is the cylinder A ⊗ I with its ends glued by D≡, so the case A = B = C is enough.
   Each of them makes the rule shorter to state, and taking it out would add a condition. I see no reason to change them, and the audit should decide.
5. **(gen) costs descent at ≡.** Its derivation from (cells) goes through ℕ ≃ ⊤ ⊔ ℕ and the fibres of the family of disks. So no row with (gen) is independent of descent.
6. **(prod) is assumed at n = 0 and n = 2,** and neither follows from the other rules (models 𝒢 and 𝒬). An earlier version of this list said that (A1) is a case of (shape). That was true when a point of a diagram was a map ⊤ → X.

### 3.2a What uses (tensor) (ledger S113)

> **Settled, 2026-12-23.** The rows below are free. (tensor) is derived from the rule (arrow) of sheet §6 (ledger S123; it was a rule of §8 for some hours), and (lift→), what an arrow into a limit is, is derived from it (§11). Before that, (lift→) was a clause of the rule for limits, equivalent to (tensor) (`arrows-into-limits-as-shapes.md`). The section says what each row uses it for, and what would be lost without it.

*Without (tensor)* the kernel has no proof that a square ⟦D¹⟧ ⊗ ⟦D¹⟧ → C can be **built** from its four sides and a 2-cell. The other direction, reading the 2-cell off a square, is fine. In the table above, **tensor** means that the proof we have builds such a square, and **tensor in part** means that a part of the row does.

**Where the squares enter.**
1. *Fibrations over an object that is not a groupoid.* To show that 1_X, a comma projection s ↓ X → X, the free fibration T Y or a base change is a fibration, one needs the cell u : 1 ⇒ η ∘ α. At an arrow f of X it is the square with sides f and 1, or f, g and g ∘ f. (`reviews/fib-as-adjunction-check-2026-12-23.md`, F3. The 2-cell of that square is an identity or a composition, but the square still has to be built.) So this holds up encode–decode over such an X, Theorem 1 and Corollary 2 of `wanted-rows-derivations.md` where they are applied to commas, (COLL′), (C2), Theorem 1 of `product-comparison.md` and the directed classifier.
2. *Disks.* That ⟦D²⟧ is ⟦D¹⟧ ⊗ ⟦D¹⟧ with two sides collapsed, so that a 2-cell of C is an arrow of a hom of C, and the same in higher dimensions. This is (tensor) at (D¹, Dʲ) directly.

**What does not wait.**

> **Lemma G.** Let X be a groupoid. Then every map E → X is a fibration, of both variances, and every map over X is a map of fibrations. No square is built.

*Proof.* X → [I, X] is an equivalence, so η : E → E ×_X [I, X] is one. Take α to be its inverse and u the inverse cell, which is of type ≡. All conditions are Inv of cells of type ≡. A comparison between cells of type ≡ is invertible. ∎

> **Lemma G′.** Let S be a pseudo pushout of groupoids, or a coproduct of two. Then S is a groupoid, and for every E → S the object E is the pseudo pushout of its restrictions. This uses (DESC-maps) at ≡ only.

*Proof.* S is a groupoid by recursion into its core, or without the core by Theorem 1 of `groupoids-without-directed-descent.md`. By Lemma G, maps E → Z are maps of fibrations E → S × Z. By (DESC-maps) these are pairs of maps on the two restrictions with a cell of type ≡ over the overlap. ∎ This is universality for these S. The proof in `universality-new-kernel.md` §1 goes through S ⊗ I, which is not a groupoid, and is not needed here.

So every row stays whose families live over groupoids: ΩS¹, free groups, van Kampen, ℕ is a set, effective quotients, BAut(F), Freudenthal, πₙ(Sⁿ) and coverings. For coproducts of any A and B, map A ⊔ B to the groupoid ⊤ ⊔ ⊤ (`descent-and-what-it-gives.md` §4.11). (gen) stays too: its proof uses descent over ℕ, and disks only in the form ⟦Dⁿ⟧ ⊗ I with collapsed ends, which is how the family of all disks is defined.

**The 13 rows marked in full:** an adjoint from universal arrows; an object is an n-category if its homs are; pasting diagrams are n-categories; Yoneda; Kan extension of families; colimits of families in the fibres; the total object as a lax colimit; the category of the fibres of a family; monads; limits, colimits and Kan extensions in an object; BM; the opposite category; families over a truncation. *Over a groupoid base* Yoneda, Kan extension and colimits of families hold without it.

**The 8 rows marked in part** (the last one was missing from this table until 2026-12-23):

| Row | Waits | Stays |
|---|---|---|
| equivalence on cells of every dimension | that "cells" there are the n-cells of CaTT, n ≥ 2. The rule speaks of iterated cylinders with collapsed ends | the rule, and its use for (gen) |
| colimits of (∞,k)-categories | entries of type →, since the proof uses that ⟦Dʲ⟧ is an (∞,j)-category: lax pushouts, free categories | ℕ is a groupoid; pushouts, coequalisers and localisations, whose entries are of type ≡ |
| limits of n-categories; homs lower the level | homs, for n ≥ 1 | all limits, commas and lax limits included, A\C, function objects, and homs for n = 0 |
| lists, trees, coproducts | n ≥ 1, since the last step tests the homs | n = 0, and labels in a groupoid |
| a family over a colimit, piece by piece | pieces that are not groupoids, and directed cells of dimension ≥ 2 in the index | (DESC) itself; pieces that are groupoids |
| homs of glued objects | arrows: graphs, suspensions, collages, lax pushouts | paths in a pushout of groupoids |
| localisations | homs in general; fractions | products; a reflective subcategory |
| connected and truncated factorisation | sources that are not groupoids | sources that are groupoids, which is what Freudenthal uses |

*What settles it.* By (lift→), an arrow between two maps into a limit is an arrow between their images with a filled square at the last cell entry (`cells-of-structures.md` §5; read in `reviews/cells-of-structures-check-2026-12-23.md` and `reviews/cells-of-structures-second-reading-2026-12-23.md`). Then a square is the same as its sides with a 2-cell, 2-cells are arrows of homs, and ⟦Δ ⊗ Θ⟧ ≃ ⟦Δ⟧ ⊗ ⟦Θ⟧ for disks, which is (tensor). Commas, free fibrations and Yoneda are derived from it in `fibrations-from-cells.md` (read twice, `reviews/fibrations-from-cells-check-2026-12-23.md`, `reviews/fibrations-from-cells-second-check-2026-12-23.md`). **So all these rows are free,** with no other new assumption. Each row's proof was read again against the present rules (`reviews/wanted-rows-against-present-rules-2026-12-23.md`): all stand. Both definitions of a fibration serve (§1 there), and the step over an inverted 2-cell is Lemma 2 of `universal-from-descent.md` (§2 there). Without (tensor) I know no derivation (`connections-from-descent.md` §§0a, 3a).

*With the definition of Fib by ℓ, c and Inv(P)* (`fib-as-adjunction.md` §3), 1_X and base changes are fibrations without any square. Comma projections and the free fibration still need the fold and its laws.

### 3.3 Proofs corrected on 2026-12-23

| Where | What it cited | What it uses now |
|---|---|---|
| `wanted-rows-derivations.md` §3, step 3 | (C1′) for pseudo squares | Theorem 1 of `product-comparison.md` at I |
| `collage-equivalence-new-kernel.md` §2, (vii), and `universality-new-kernel.md` §4 | (C1′) for "a map to ∅ is invertible" | X × – has a right adjoint, Fun(X, –), so X × ∅ ≃ ∅. This also removes a circle, since Theorem 1 of `product-comparison.md` rests on (COLL′) |
| `universality-new-kernel.md` §5 | (C1′) for F₀ ⊗ I with its mixed cells inverted | the same Theorem 1 |
| `descent-and-what-it-gives.md` | "levels k ≥ 1" of (DESC) | (DESC-maps): level 1 is its value at W = ⊤, and level k + 1 at W = ⟦Dᵏ⟧ |
| `coinductive.md` §§1, 2 | rows of the old chapter 8 and an INIT rule | kept as a second construction. Streams are now last structures |

### 3.4 Rows from the literature

There is one list of wanted results, and it is §3. `wanted-results-literature.md` is a source for it, and stays as it was committed. `wanted-results-literature-compared.md` keeps the verdict on each of its rows.

- **A row enters §3 when it has a written proof that someone else read in full.** It then has the same columns as the others, and its row in the comparison becomes "on the list".
- Until then it is only in the comparison, as derivable (with a sketch), unknown or refused. A sketch that was read is still a sketch.
- A literature row that repeats a row of §3 points to it and is not entered twice.
- A row that is refused or unknown counts as evidence about the rules all the same (§5 and `open-issues.md`, S125).

*Next to enter,* when their proofs in `literature-rows-written-out.md` are read: the free ω-equivalence (§1), the lax functor classifier for 2-categories (§3), a category from its sets of arrows (§4), Quillen's Theorems A and B (§5), lax and pseudo into an (∞,1)-category (§6).

## 4. The two smaller needs

**C: the core is a groupoid.** Without it, "groupoid" and "maps into the core" do not match, and ℕ is not known to be a groupoid. The old proof used gluing over a suspension. *There is now a proposal that needs no gluing* (`core-and-points-operations.md` §2C, checked). Core(Y) is the limit whose cones over W are the maps |W| → Y, with |W| the free groupoid on W. That it is a groupoid is then immediate: |W ⊗ D¹| and |W| are the same, because a groupoid does not see the extra arrow. That the map Core(Y) → Y is monic rests on one lemma.

> **Lemma 0.** The constant map σ* : Y → [⟦D¹⟧, Y] is monic, for every Y.

*Proof.* A point of the kernel pair over any V is a pair c, c′ : V → Y with θ : σ*c ≡ σ*c′. By the lifting rule for the cotensor, θ is the same as its two faces s, t : c ≡ c′ and a filler, which joins the arrows |s| and |t| up to units. Contract c′ and s by the induction rule for ≡. What is left is a loop t : c ≡ c with a filler |t| ≡ 1. This is not a contraction, since neither end is a variable. But the pair (t, filler) is joined to (refl, the unit cell) by Lemma E⁺ of `invertible-cells-by-coherence.md` §4: two cells of type ≡ with the same arrow are the same, together with the comparison. That lemma uses (eqv). So the kernel pair is Y. ∎ (Read, and this last step corrected, in `reviews/pushout-homs-s6-and-lemma0-check-2026-12-23.md`.)

This is step 2 of `collage-rule.md` §5, Proposition 3, at k = 1. It uses (eqv), and it needs it: without completeness such a loop can be non-trivial. It uses neither (CONN), (gen), a suspension nor a point. σ* is *not* fully faithful in general: with the lax cotensor, the arrows from σ*c to σ*c′ are pairs of arrows c → c′ with a 2-cell between them. So the lemma has to be proved in this way and not from an adjunction.

**F: functions between the members of a family.** For families A and C over a groupoid G, the object over G whose fibre at g is the function object from A_g to C_g. The kernel has it when A does not depend on g, and, given descent, when G is a set. The general form is wanted for two reasons:
- *Isomorphisms between the members of two families.* They are what a map into BAut(F) consists of.
- *The rewriting of §1.* A proof about one object b may use functions out of A_b. Its version with families uses F.

It is a universal property: maps W → Π over G are maps W ×_G A → C over G. So it would be one more shape of cone for BREP, with an entry whose source is the pullback W ×_G A. It is sound for a groupoid G, and it is (EXP) of `collage-rule.md` §6 in its smallest form. The owner of (J1), "Extend classifiers and fibration colimits", confirms that this shape is sound, with the condition that G is a groupoid, and that it is enough for (J1) and for the comparison map of BAut(F).

**F over other bases.** Two rows of §3 use F over a base P that is not a groupoid, for a fibration N → P: an entry with source W ×_P N ((F⁺) of `wanted-rows-derivations.md` §2, checked, and in the spec, chapter 9 §9.3). It is sound for a fibration, and the groupoid case is a special case, since every map to a groupoid is a fibration.

**C and F are the same extension.** In both, an entry of a cone has as its source something built from W: |W|, or W ×_G A. The Gray and the ordinary function objects are of this kind too: A ⊗ W and A × W. The condition is that the construction preserves colimits in W. A syntactic form of it is open (`core-and-points-operations.md` §4).

## 5. What this says about the open questions

| Question | Answer from the wanted end |
|---|---|
| Which test at points should the kernel have? (O3) | None. Use families, and (gen) if transport does not give it |
| Does (EQ-pt) give (wh), or the other way round? (O4) | No longer needed. (wh) has no use in the version with families |
| Is (G-abs) needed? | No wanted result needs it |
| Is (T-hom-pt) needed? | The version with families is. Step 1 of its proof (`rule-replacements.md` B.3), the one that used (G-abs), becomes the premise. Lemmas D⁺ and D⁻ (B.2 there) already assume an inverse over Core(W), and the point test in their step 1 becomes Proposition 2 above |
| What must the new transport do? | Give the rows marked T: gluing over a finite colimit, transport in both directions, homs of ΣY and of a graph. If it also glues over a lax arrow, try to derive (gen) |

### 5.1 The one use of points that is left

Let U be a groupoid. For U on the left, the comparison U ⊗ W → U × W is invertible by the present rules. For U on the right, the known proof (Lemma A1 of `reviews/components-test-check-2026-12-23.md` §3) looks at one point of a groupoid and then uses Lemma GM. The version with families does not help here: the family stands on the wrong side of D¹, and moving it across is the claim itself.

*What it is wanted for.* Functors into a groupoid form a groupoid also for the other function object, C/A. More generally, a cell into a groupoid is invertible in every slot, and not only in the last one.

**One operation is enough.**
```
(cen)   arity:   W, K : ⋆,  the grpd_1 data of K
        type:    Inv( κ : W ⊗ K → W × K )
```
In words: a groupoid on the right has no direction to interchange with.

> **Proposition 3.** Given (cen), every cell (X, ⟦Dʲ⟧, Y ▸ C) into a groupoid C is invertible, for j ≥ 1. Conversely, this gives (cen).

*Proof.* X\C is a groupoid, so take X = ⊤. Let G := ⟦Dʲ⟧\C, with evaluation e : (⟦Dʲ⟧, G ▸ C). An arrow of G is a cell (⟦Dʲ⟧, V, ⟦D¹⟧ ▸ C) in the last slot, so G is a groupoid.
1. By (cen) at K := G, e comes from a map e′ : ⟦Dʲ⟧ × G → C.
2. Swap the factors and restrict to (G, ⟦Dʲ⟧ ▸ C). This is a cell in the last slot, so it is invertible, and it is joined to the degenerate cell on its source face.
3. G ⊗ ⟦Dʲ⟧ → G × ⟦Dʲ⟧ is invertible, because the groupoid is on the left (the source clause, which the reduced kernel has). So e′ is joined to a map that forgets the top cell of ⟦Dʲ⟧. Hence so is e.
4. So the identity of G factors through the degenerate cells, and so does every Y → G. By (S-conj) every cell (⟦Dʲ⟧, Y ▸ C) is invertible.

The converse is the source clause of spec §8.1, whose factor on the side of K is then invertible. ∎

(cen) is true in the reference model and in the model of `without-fibration-types.md` §3. So it may follow from the new descent. In a model the reason is that a groupoid is glued from its points. **There is now a derivation,** from gluing, (gen), (img) and (C1′): `groupoid-on-the-right.md`, checked. No row of §3 needs it, except function objects on the other side, and there a user can take A\C, which has the result. **So (cen) should not be added now.** It is a theorem, and the question is closed.

## 6. What to check

1. That Img(ι) is a legal signature. Entries u ≡ v between maps are allowed (`invertible-cells-by-coherence.md` §4). The inverse d has to be given as two one-sided inverses (P3 of `reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md`), or the signature has extra cells.
2. Lemmas 1 and 2 of §3.1.
3. The claim of §0.1 is a survey and not a theorem. A wanted result that is missing here, and that needs a point, would refute it.

| Open | Owner |
|---|---|
| Pointwise Kan extension along f : A → B when B has directed 2-cells: `wanted-results-additions.md` §B | "Find unbiased rules for the kernel", S114: done, `pointwise-kan-extension.md` with `fibrations-from-cells.md` §4, both read |
| Does (cells) follow from the other rules when ⊗ is present? | "Check the strict inner interchange proof" |
| The clauses in finding 4 of §3.2, and the reason to write on the sheet for opaque definitions | "Find what was smuggled into the kernel" |
