# What we want to prove, and what each result needs from the kernel

*2026-12-23, ledger S106. Thread "Verify the repaired inner interchange proof". Argument level. **Checked** (`reviews/wanted-results-and-core-2c-check-2026-12-23.md`): §0.1 stands, Propositions 1 and 2 hold, W3, W4 and W6 applied. Lemma 0 and Proposition 3 are checked in `reviews/pushout-homs-s6-and-lemma0-check-2026-12-23.md`. "The reduced kernel" is the kernel after the removals listed in `ad-hoc-primitives.md`: no fibration types, no descent, no (G-abs). What it still proves is taken from `without-fibration-types.md`. The wanted results are collected from the spec (chapters 5–9), the checker's vignettes, `ordinary-math.md` and `universe-cost.md`.*

The test for a rule is Anthony's: it must give a result that we want. This note starts from the results.

## 0. Outcome

1. **No wanted result was found that needs a rule about a generic point.** The rules in question are (W), (wh), (G-abs), and (EQ-pt), (INV-pt), (T-hom-pt) as they are stated now. Each of them has a version that speaks of a *family of objects* instead of one arbitrary object, and that version is enough (§1). For groupoids, the version with families is trivial.
2. **Most of what is missing needs one thing: transport and descent.** ΩS¹ ≃ ℤ, disjoint coproducts, effective quotients, "ℕ is a set", Yoneda, and gluing of families all wait for it.
3. **One more statement is wanted:** *an ω-category is determined by its objects and all the arrows between them.* It gives "fully faithful and essentially surjective implies equivalence". It can be an operation with one argument, called (gen), §2. It might also follow from transport and descent, if these include the lax case.
4. **Two smaller needs:** that the core of an object is a groupoid, and function objects between the members of a family (§4).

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

*Is it a new rule?* Statements of this kind were derived in the old kernel, by gluing over an arrow. `collage-rule.md` §4 records that the pseudo half of descent cannot give it, and that the lax half does. So:
- if the new transport and descent include gluing over a **lax** arrow, (gen) may be a lemma. The old proof has to be redone, because some of its steps test at points;
- if they do not, (gen) is one operation with one argument, no binder and no FULL.

It is true in the reference model. It is also true in the model of `without-fibration-types.md` §3, so that model is no reason to expect it to be independent of transport.

## 3. The list

**Yes**: the reduced kernel proves it. **T**: needs transport and descent. **O**: needs (gen). **C**: needs the core as a limit with entry |W| (§4), one more shape of cone. **F**: needs function objects between the members of a family.

### Composition and constructions

| Result | Example | Needs |
|---|---|---|
| Associativity, units, pentagon, Eckmann–Hilton | vignettes 01, 03 | Yes |
| Lax naturality, with its direction | vignette 02 | Yes |
| Products, pullbacks, commas, hom objects, algebras of a monad | vignettes 04, 14 | Yes |
| Function objects A\C for the Gray tensor | vignettes 15, 25 | Yes |
| Function objects for × (ordinary functions, currying) | the diagonal of ℕ → (ℕ → ℕ) | Yes, with an entry A × W → C in a cone (`ad-hoc-primitives.md` §2) |
| Functions of two arguments are functions on pairs, for sets and groupoids, variables included. In general: a functor of two variables is a functor on the product | x ↦ f(x, x) for f : (A, A ▸ C); a monoidal product as a functor C × C → C | (C1′), `product-comparison.md` §3. It does not follow from the other rules |
| ℕ, lists, trees, ℤ with their recursion; associativity of + | vignettes 05, 06, 13 | Yes |
| Free ω-categories, localisations, truncations ‖X‖ₙ, S¹, spheres, as objects with their universal property | vignettes 07, 22 | Yes |
| Induction on ℕ and on these objects | a property of all n | Yes, from recursion |
| Streams and trees with fixed branching, with corecursion and coinduction | n ↦ (n, n + 1, …) | Yes, derived (`coinductive.md` §§1, 2) |
| Trees whose branching depends on the label, finite or infinite, with corecursion; the behaviour of an automaton | infinite binary trees with leaves | Proposed: last structures (`ad-hoc-primitives.md` §2.3). With the branching given inductively, **T** is enough (`coinductive.md` §4) |
| A construction written for an arbitrary model commutes with maps of models, also when it uses an opaque definition. So two such constructions agree in every model if they agree in the free one | in every monoid, the product of a list taken from the left is the product taken from the right | Naturality of open terms: the binder, or (nat) (`ad-hoc-primitives.md` §2.3) |
| A map given by a formula on a variable element, x ↦ t(x), is a map, and two maps with the same formula agree | f : A → B is an equivalence if, for every W, composing with f is one on maps out of W | At one term in a longer context: Yes, take x := 1_A. That the map so obtained gives back t at every x: naturality, as in the row above |

### Equivalences

| Result | Example | Needs |
|---|---|---|
| Inverses are unique; composites; two out of three | | Yes |
| A structure moves along an equivalence that a user proved | a monoid along A ≃ B | Yes, with (eqv) |
| Fully faithful and essentially surjective implies equivalence | a category and its skeleton | **O** |
| The same, said as "equivalence on objects and on all homs" | | **O** |
| A functor is an equivalence if it is one on cells of every dimension (an ω-category is its cells) | comparing two ω-categories given by generators, dimension by dimension | **O** when both are n-categories for a given n. In general it needs (cells) of `one-comparison-principle.md`, a new assumption that contains (gen) |
| A pseudo-natural transformation is invertible if its components are | | **O** |
| A map of groupoids with contractible fibres is an equivalence | | Yes, with the fibres as a family |
| An adjoint from a universal arrow at each object | free monoid on each set | **O**, **T** and **F** over a base that is not a groupoid. Derived, `wanted-rows-derivations.md` §3 (unread) |

### Cores and truncation levels

| Result | Example | Needs |
|---|---|---|
| Core(Y), and that maps from a groupoid to Y are maps to it | | Yes |
| Core(Y) is a groupoid | | Yes, given **C** |
| ℕ is a groupoid | recursion gives ℕ → Core(ℕ), with composite 1 on ℕ | Yes, given **C** |
| ℕ, ℤ, Bool are sets | 0 ≠ 1 | **T**: descent over ⊤ ⊔ ⊤. In posets ⊤ ⊔ ⊤ is ⊤, so limits and colimits alone do not give it |
| Limits of n-categories are n-categories; homs lower the level | | Yes |
| Lists and trees over n-categories form an n-category; so do coproducts (n ≥ 0) | lists of integers form a set | **T**. Derived when the labels form a groupoid, `descent-and-what-it-gives.md` §4.7 (read). With labels in a category, **O** too, `lost-results-still-wanted.md` §3 (unread) |
| Colimits and localisations of (∞,k)-categories are (∞,k)-categories | a pushout of categories has no directed 2-cells | **C** at level k. Derived, `lost-results-still-wanted.md` §1 (unread) |
| Functions into a set form a set | sequences ℕ → ℚ | Yes for A\C and for ×, since the new cells stay in the last slot. For C/A see §5.1 |
| An object is an n-category if its homs are (n−1)-categories | ⟦D¹⟧ is a category | for a groupoid, Yes. In general **O**, **T** and **F** over a base that is not a groupoid. Derived, `wanted-rows-derivations.md` §4 (unread) |
| Pasting diagrams of dimension n are n-categories; a free category on a graph is a category | | **T**, and the row above |
| The (∞,k)-core for k ≥ 2 | the (∞,1)-part of an ω-category | **C** at level k. Derived, `wanted-rows-derivations.md` §7 (unread) |

### Families, gluing, classifying objects

| Result | Example | Needs |
|---|---|---|
| Coproducts are disjoint and stable under pullback | | **T** |
| A family over a colimit is given piece by piece | the cover of S¹ with fibre ℤ and transport +1 | **T** |
| ΩS¹ ≃ ℤ; paths in a graph; words in a free group | | **T** |
| Quotients of sets are effective: q x = q y iff x ~ y | ℚ from ℤ × ℕ | **T**. Derived for every equivalence relation, `descent-and-what-it-gives.md` §4.10 (checked) |
| Families by recursion on ℕ, with known fibres | Aⁿ | **T**, over a set. Derived for positive steps, `wanted-rows-derivations.md` §1 (unread). A step that uses the family as the source of a function object is not derivable, and is not on this list |
| The Yoneda lemma | maps of families out of a ↓ C | **T**, already to state it |
| Left Kan extension along f, as a comma followed by a localisation | | the object: Yes. That it is the Kan extension: **T** |
| Colimits and localisations of families are computed fibre by fibre | the value of Lan_f E at b is the colimit of E over f ↓ b | **T**. Derived, `lost-results-still-wanted.md` §2 (unread) |
| Full subcategory on the objects with a property | commutative monoids | FULL, or (img) of `full-by-image.md` with (gen) |
| The object of finite sets classifies families of finite sets | | **T**, and **F** unless the base is a set or built from finitely many cells. Derived, `wanted-rows-derivations.md` §5 (unread) |
| BAut(F) classifies families with fibre F, F an n-type | | **T** and **F**. Derived for every groupoid F, `wanted-rows-derivations.md` §5 (unread), without the estimate (J2) |

### Added 2026-12-23

*The first table is agreed with "Check the strict inner interchange proof". The answers are in `wanted-results-additions.md`, with the owners of its gaps. They are not yet read by a second reader, except as noted.*

| Result | Example | Answer |
|---|---|---|
| Adjoints are unique and compose; an adjunction as L ↓ D ≃ C ↓ U; adjoints preserve limits or colimits; pointwise Kan extension; a right adjoint is fully faithful iff its counit is invertible | base change, reflective subcategories | Derived |
| Mates under adjunctions | base change maps | Derived for **pseudo** cells. For a lax α : L′ f ⇒ g L the round trip meets the naturality square of α at the unit, which is not invertible, so it gives only a comparison |
| Algebras of a monad with their adjunction; the Kleisli object | monoids | Derived. Coherent monads with their algebras, monadicity, and coherent adjunctions: `monads-and-fractions.md` (read), which lists what is left |
| Lax, oplax and marked limits and colimits; homs of a collage | join of two categories | Derived |
| The total object of a family is the lax colimit of its fibres | Grothendieck construction | Over an arrow or a groupoid: derived. In general: being read |
| The category of the fibres of a given family; functors into it are families; their limits and colimits | the category of finite sets, the simplex category | `directed-classifier.md`. It is stronger than the row on finite sets above |
| Homs of a localisation, also at a reflective subcategory; localisation and products | zigzags, sheafification | Derived. Calculus of fractions: `monads-and-fractions.md` (§5 had a lighter reading) |

*Rows that both lists lacked:*

| Result | Example | Answer |
|---|---|---|
| A monoid is a category with one object, a group is a groupoid with one object: BM exists, with Hom(∗, ∗) ≃ M | the loops of BG are G; a group action is a family over BG | Derived for M a set, `wanted-rows-second-batch.md` §1 (checked), as a full image in M-sets. Functors BM → C, for a 1-category C, are monoid maps: Proposition 1a there (not yet read) |
| Paths in a pushout (van Kampen) | π₁ of a figure eight | Derived as an initial model, `descent-and-what-it-gives.md` §3, for objects glued from a graph |
| Connected coverings of X are the subgroups of its fundamental group | coverings of S¹ | Derived for every pointed connected groupoid, `wanted-rows-second-batch.md` §§2, 5.1 (checked) |
| A family of n-categories over a groupoid X is one over the (n+1)-truncation of X; paths in a truncation are truncated paths | families of sets over X depend on π₀ and π₁ only | Derived from the classifiers, `wanted-rows-second-batch.md` §5.1 (checked) |
| Every map factors as an n-connected one followed by an n-truncated one | image of a map | Derived for maps to a groupoid, with the fibres computed, `wanted-rows-second-batch.md` §3 (checked) |
| If there is exactly one y for each x, there is a function x ↦ y | inverses, choosing a limit | Yes: a map with contractible fibres, with the fibres as a family |
| The opposite category, and the hom functor in both variables | presheaves on C | Contravariant families are cartesian fibrations, and the hom functor is the comma over C × C. The object Cᵒᵖ is derived for every C, `wanted-rows-second-batch.md` §4 (checked): the full image of c ↦ c ↓ C in the functors from C to the category of the homs of C |
| Freudenthal, πₙ(Sⁿ) ≃ ℤ | | Derived, `wanted-rows-second-batch.md` §§5.2–5.4 (not yet read independently): the book's proof of Freudenthal with descent for the universe, and π₂(S²) from a family of circles over S² |

*Not wanted from the kernel:* objects of all sets, of all presheaves, or of truth values. There are no universes.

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
2. The rows marked Yes that are not in a vignette: limits and homs of n-categories, functions into a set, and "ℕ is a groupoid" from C.
3. The claim of §0.1 is a survey and not a theorem. A wanted result that is missing here, and that needs a point, would refute it.

| Open | Owner |
|---|---|
| (gen) from the new transport and descent | "Settle the kernel mark judgment", with this thread |
| C: the syntactic condition on entries | "Check the strict inner interchange proof" |
| (A1) and (C1′) as one product statement | "Make the kernel uniform in CaTT style" |
| An independent reading of Freudenthal and πₙ(Sⁿ) ≃ ℤ | this thread has asked for a reader |
| F as a shape of cone for BREP | "Extend classifiers and fibration colimits" |
