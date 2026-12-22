# Are the k-cores and the p-low cores definable, with their universal property, from limits, colimits, the Gray tensor, initial algebras and descent?

## Background

**Ambient.** Coinductively complete (∞,ω)-categories (Loubaton; Gepner–Heine, *Oriented category theory*, arXiv:2510.10504) with the lax Gray tensor ⊗. Dⁿ is the n-globe, σ_n : Dⁿ → Dⁿ⁻¹ the collapse of the top cell, I = D¹, ⊤ terminal. An object X is *groupoidal* when the constant map X → [I, X] is an equivalence, where [I, –] is right adjoint to – ⊗ I.

**Cells of level k.** A *cell of W at level k* is a map X ⊗ Dᵏ → W with X **groupoidal**. So X is only a parameter, and X ⊗ Dᵏ ≃ X × Dᵏ. The cell is *invertible* when it factors through the localisation of X ⊗ Dᵏ at the top cells x ⊗ Dᵏ. An object is *k-groupoidal* when all its cells of level ≥ k are invertible. The restriction on X matters. With an arbitrary X, a 1-cell X ⊗ D¹ → W contains the 2-cells of its lax squares, so asking every such 1-cell to be invertible would force every cell of W to be invertible.

**Cores.** A *wide sub-object* of Y is a mono into Y through which every point of Y factors. For a set S of levels, the *S-core* Y_S → Y is the wide sub-object whose cells are those cells c of Y such that c and all its iterated faces are invertible at every level in S. It is characterised by the **lifting rule**: a map h : W → Y factors through Y_S, essentially uniquely, exactly when h sends every cell of W at a level in S to an invertible cell. The cores in question are:
- the *groupoid core*, S = {1, 2, …}, written Y_{all};
- the *k-core* for k ≥ 2, S = {k, k+1, …}, the coreflection of Y into (∞, k−1)-categories;
- the *p-low core* for p ≥ 2, S = {1, …, p−1}, which keeps all cells of level ≥ p between the cells it keeps.

**The language.** Constructions are finite terms in object variables. Universal properties are witnessed by maps and invertible higher cells, never by strict equations, and every construction is stable under substitution.
1. *Limits* of finite diagrams, with lax, pseudo or strict cone cells chosen per cell. These include lax cotensors [K, –] (maps X → [K, Z] are maps X ⊗ K → Z), pseudo cotensors [K, –]^♮ (maps X × K → Z), and the comparison j : [K, Z]^♮ → [K, Z].
2. *Colimits* of finite diagrams, lax, pseudo or strict per cell.
3. *Gray-closed and cartesian structure:* ⊗, both residuals, ×, and cartesian exponentials. The product is the localisation of ⊗ at the mixed cells.
4. *Full sub-objects on points:* for a cell or object c(x) depending on a generic point x : ⊤ → L, the full sub-object of L on the points where c(x) is invertible, k-groupoidal or n-truncated (its mapping spaces from all objects are n-types), or a conjunction of these.
5. *Initial algebras* of finite strictly positive signatures. These may have several sorts, sorts over fixed bases (a structure map X → B, with operations over B), operations whose sources are finite limits of the sorts with fixed objects, and **cell constructors**. Example: ‖A‖ = μ(X, g : A → X, r : π₁ ≃ π₂ on X × X).
6. *Localisation* at an object-indexed family of arrows, and in higher dimensions likewise.
7. *Descent* for cocartesian fibrations (in Gepner–Heine's sense, stated with the pseudo cotensor and the comma). A compatible family of cocartesian fibrations over the pieces of a finite (partially lax) colimit S glues to one over S, and maps glue likewise at every level. At pseudo colimits, base change along a cocartesian fibration preserves the colimit. Families with n-truncated fibres over a groupoid Y descend along Y → ‖Y‖_{n+1}.

**Known.**
- *The core is definable with its lifting rule:* Y_{all} ≃ Y ×_{[I, Y⊗I]} [I, Y⊗I]^♮, the pullback of j along the unit Y → [I, Y ⊗ I]. Its lifting rule is proved in the language: a lift exists because j is a mono and X × I is X ⊗ I localised at the mixed cells.
- *The k-cores and p-low cores are images in the ambient.* Let M(A, B) := (B^A)_{all}, the mapping space as an object. Let N be the initial algebra of zero and successor, and U → N the globe family (fibres Dⁿ, an initial algebra over N). Then Y_S is the image Im_Y(v_S), where v_S evaluates the internal family of those globes of Y whose cells at levels in S are invertible. Here Im_B(v) := μ(X over B, s : A → X over v, r : π₁ ≃ π₂ over X ×_B X) is the (−1)-truncation over B. For the k-core the globes of dimension < k suffice.
- *Collapse is derivable:* an invertible n-cell factors through σ_n, with an invertible comparison.
- *Decorated structures.* Fix n ≥ 1. Equip each object with a replete class of n-cells that contains the invertible ones and is closed under all compositions and whiskerings. Maps preserve the classes. Cells between maps are the underlying cells between class-preserving maps. Limits, cotensors and exponentials distinguish componentwise. Colimits, tensors, localisations and initial algebras carry the generated class. This interprets items 1–6. (For n = 1 this has been checked in detail. For n ≥ 2 the same argument applies.)
- *Density is not derivable from items 1–6.* Density says that Im_W(ev_W) → W is an equivalence, where ev_W evaluates all globes of W. In a decorated structure the globes carry only the invertible n-cells as distinguished cells, and so does the image. So density fails at every object with a distinguished non-invertible n-cell.
- *The image formula has no provable lifting rule, for any k-core (k ≥ 2) or p-low core (p ≥ 2).* If the image formula for S satisfies the lifting rule at the identity of an object W whose cells at levels in S are all invertible, then density holds at W. This fails for:
  - the k-core at n = 1 and W = I with its edge distinguished;
  - the p-low core at n = p and W = Dᵖ ⊔_{∂Dᵖ} ⊤, one point with one free p-cell, with that p-cell distinguished.
- *Decorated structures do not by themselves answer question 1.* The S-cores exist in them (the underlying core with the restricted class) and satisfy the lifting rule. So they refute particular formulas, not definability.
- *The k-cores are not cut out by limit-type tests, even in the ambient.* Let R be the walking adjunction i ⊣ p with invertible unit η : 1 ≃ pi. Its counit ε : ip ⇒ 1 is not invertible. Its 2-core C → R is freely generated by i, p and η, so C ≠ R. But C → R lifts uniquely against each of the following:
  - equalisers of two maps Z ⇉ Z′. A counit is determined by the adjoints and the unit, so C → R is an epimorphism;
  - the inclusions [I, Z]^♮ → [I, Z]. If the squares of a lax transformation at i, p and η are invertible, so is its component at ε. One uses the triangle identity for ε i and transposes along i ⊣ p;
  - full sub-objects on points, since C and R have the same points.

  These classes are closed under base change, composition and limits. So the 2-core is not a sub-object obtained from such inclusions by pullback, intersection and composition, which is how the groupoid core is obtained. Suspending R shows the same for equalisers and full sub-objects at every k ≥ 2.
- *Descent* (item 7) appears to hold in the decorated structure for n = 1, where a cocartesian fibration must have distinguished lifts of distinguished arrows, distinguished fibre parts of distinguished arrows, and transport preserving distinguished fibre arrows (sketch).

## Questions

1. **(Main.)** For the k-cores (all k ≥ 2) and for the p-low cores (all p ≥ 2), is there a term T(Y) built from items 1–7, with a mono T(Y) → Y whose lifting rule is *provable* from the universal properties of items 1–7? "Provable" means valid in every structure interpreting items 1–7 with their universal properties, not only in the ambient.
   - Give such a term with a proof of its lifting rule, or prove that none exists. The two families may have different answers.
   - An impossibility proof has to exclude every term, not only the image formula. One possible route is a class of objects in a decorated structure that is closed under items 1–7 and not under the core in question.
2. **(Descent.)** Do the decorated structures satisfy item 7, for every n ≥ 1? If so, density is independent of items 1–7 together, and the image formulas above fail in the presence of descent as well.
3. **(The minimal addition.)** If the answer to question 1 is negative for either family, what is the weakest principle that, added to items 1–7, makes that family definable with its lifting rule? Density suffices, through the image formula and collapse. Is something weaker enough, for instance density only for objects whose cells at levels in S are invertible?

## Why it matters

A type theory without universes builds its invertibility cores either by a primitive comprehension rule or by terms from general formers. The answer decides the trade-off.
- If only the groupoid core is definable, the other two families need their own rule or an extensionality principle such as density.
- If density is independent of descent as well, adding it is a genuine strengthening. It excludes models in which cells carry structure beyond their globes.

## What would count as a solution

For question 1, for each family, either a term with a uniform derivation of the lifting rule from the universal properties, or a proof that no term has it in every structure interpreting items 1–7. For question 2, a proof or a specific gluing that fails. For question 3, a principle together with a proof that it suffices and, ideally, that nothing weaker of a stated kind does. A reference also counts.

## Literature

- Θ-density of strict and weak ω-categories: Berger, *A cellular nerve for higher categories*, Adv. Math. 2002; Ara, *Higher quasi-categories vs higher Rezk spaces*, J. K-Theory 2014.
- Completeness of Θ-spaces: Rezk, *A Cartesian presentation of weak n-categories*, Geom. Topol. 2010.
- Marked and stratified models with extra structure on cells: Verity's complicial sets; Loubaton's marked (∞,ω)-categories.

These are external statements about the ambient. We know of no internal version in a type theory without universes.
