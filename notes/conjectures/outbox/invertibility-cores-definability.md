# Which invertibility cores are definable, with their universal property, from limits, colimits, the Gray tensor, initial algebras and descent?

## Background

**Ambient.** Coinductively complete (∞,ω)-categories (Loubaton; Gepner–Heine, *Oriented category theory*, arXiv:2510.10504) with the lax Gray tensor ⊗. Dⁿ is the n-globe, σ_n : Dⁿ → Dⁿ⁻¹ the collapse of the top cell, I = D¹, J the walking invertible arrow, ⊤ terminal. A *cell* of level k between maps X → W is a map X ⊗ Dᵏ → W.

**Cores.** For a set S ⊆ {1, 2, 3, …} of levels and an object Y, the *S-core* Y_S → Y is the wide sub-object of Y whose cells at each level in S are invertible. It is characterised by the **lifting rule**: a map h : W → Y factors through Y_S, essentially uniquely, exactly when h sends every cell of W at a level in S to an invertible cell. Examples:
- S = {1, 2, …}, the groupoid core;
- S = {k, k+1, …}, the k-core, the coreflection into (∞, k−1)-categories;
- S = {1, …, p−1}, the p-low core;
- S = ∅, Y itself.

**The language.** Constructions are finite terms in object variables. Universal properties are witnessed by maps and invertible higher cells, never by strict equations, and every construction is stable under substitution.
1. *Limits* of finite diagrams, with lax, pseudo or strict cone cells chosen per cell. These include lax cotensors [K, –] (maps X → [K, Z] are maps X ⊗ K → Z), pseudo cotensors [K, –]^♮ (maps X × K → Z), and the comparison j : [K, Z]^♮ → [K, Z].
2. *Colimits* of finite diagrams, lax, pseudo or strict per cell.
3. *Gray-closed and cartesian structure:* ⊗, both residuals, ×, and cartesian exponentials. The product is the localisation of ⊗ at the mixed cells.
4. *Full sub-objects on points:* for a term c(x) in a generic point x : ⊤ → L, the full sub-object of L on the points where c(x) is invertible, k-groupoidal or n-truncated, or a conjunction of these.
5. *Initial algebras* of finite strictly positive signatures. These may have several sorts, sorts over fixed bases (a structure map X → B, with operations over B), operations whose sources are finite limits of the sorts with fixed objects, and **cell constructors**. Example: ‖A‖ = μ(X, g : A → X, r : π₁ ≃ π₂ on X × X).
6. *Localisation* at an object-indexed family of arrows, and in higher dimensions likewise.
7. *Descent* for cocartesian fibrations (in Gepner–Heine's sense, stated with the pseudo cotensor and the comma). A compatible family of cocartesian fibrations over the pieces of a finite (partially lax) colimit S glues to one over S, and maps glue likewise at every level. At pseudo colimits, base change along a cocartesian fibration preserves the colimit. Families with n-truncated fibres over a groupoid Y descend along Y → ‖Y‖_{n+1}.

**Known.**
- *The core is definable with its lifting rule:* Y_{all} ≃ Y ×_{[I, Y⊗I]} [I, Y⊗I]^♮, the pullback of j along the unit Y → [I, Y ⊗ I]. Its lifting rule is proved in the language: a lift exists because j is a mono and X × I is X ⊗ I localised at the mixed cells.
- *Every S-core is an image in the ambient.* With M(A, B) := (B^A)_{all}, the mapping space as an object, with N the initial algebra of zero and successor, and with U → N the globe family (fibres Dⁿ, an initial algebra over N), the S-core is the image Im_Y(v_S) of the evaluation v_S of the internal family of those globes of Y whose cells at levels in S are invertible. Here Im_B(v) := μ(X over B, s : A → X over v, r : π₁ ≃ π₂ over X ×_B X) is the (−1)-truncation over B.
- *Collapse is derivable:* an invertible n-cell factors through σ_n, with an invertible comparison.
- *Density is not derivable from items 1–6.* Density says that Im_W(ev_W) → W is an equivalence, where ev_W evaluates all globes of W. The countermodel equips each object with a replete, composition-closed class of distinguished arrows containing the equivalences; maps preserve the classes. The images there carry only the equivalences as distinguished arrows. In it the image formula for the k-core (k ≥ 2) fails the lifting rule already at the identity of the interval with its edge distinguished. In fact, any image-defined k-core with the lifting rule forces density on every (∞, k−1)-category.
- In the same model, the inv-profile wide sub-objects themselves exist (the underlying core, with the restricted class), so they satisfy the lifting rule there. Descent (item 7) appears to hold in that model too, provided a cocartesian fibration's lifts and fibre parts of distinguished arrows are distinguished and transport preserves distinguished fibre arrows (sketch).

## Questions

1. **(Main.)** For which level sets S is there a term T_S(Y), built from items 1–7, with a mono T_S(Y) → Y whose lifting rule is *provable* from the universal properties of items 1–7? Our conjecture: exactly S = ∅ and S = {1, 2, …}.
   - The proposed countermodel for any other S distinguishes a class of cells at the least level n ∉ S. Concretely, a replete class of n-cells containing the invertible ones and closed under all compositions and whiskerings, with maps preserving it.
   - Prove this, or give a term for some other S together with a proof of its lifting rule.
   - In particular, decide the k-cores (k ≥ 2) and the p-low cores (p ≥ 2).
   - "Provable" means valid in every structure interpreting items 1–7 with their universal properties, not only in the ambient.
2. **(Descent.)** Does the decorated structure above satisfy item 7, so that density is independent of items 1–7 together? Answer this both for the class of distinguished arrows and for the level-n classes of question 1.
3. **(The minimal addition.)** If question 1 is answered as conjectured, what is the weakest principle that, added to items 1–7, makes every S-core definable with its lifting rule? Is it density (equivalently: a mono into W through which the internal globe evaluation lifts is an equivalence)? Or is something weaker enough, for instance density only for objects whose cells at levels in S are invertible, for a fixed family of S?

## Why it matters

A type theory without universes builds its invertibility cores either by a primitive comprehension rule or by terms from general formers. The answer decides the trade-off.
- If only the core is definable, every other core needs its own rule or an extensionality principle such as density.
- If density is independent of descent as well, adding it is a genuine strengthening. It excludes models in which arrows carry structure beyond their globes.

## What would count as a solution

For each S, either a term with a uniform derivation of the lifting rule from the universal properties, or a structure interpreting items 1–7 in which no term has it. For question 3, a principle together with a proof that it suffices and, ideally, that nothing weaker of a stated kind does. A reference also counts.

## Literature

- Θ-density of strict and weak ω-categories: Berger, *A cellular nerve for higher categories*, Adv. Math. 2002; Ara, *Higher quasi-categories vs higher Rezk spaces*, J. K-Theory 2014.
- Completeness of Θ-spaces: Rezk, *A Cartesian presentation of weak n-categories*, Geom. Topol. 2010.
- Marked and stratified models with extra structure on cells: Verity's complicial sets; Loubaton's marked (∞,ω)-categories.

These are external statements about the ambient. We know of no internal version in a type theory without universes.
