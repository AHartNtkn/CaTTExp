*Answered 2026-12-22 (five answers in all; the last two are `truncation-from-homs-at-points-finite-2026-12-22.md` and `truncation-from-homs-at-points-cylinders-2026-12-22.md`). Fourth revision, as it was sent.*

# Do homs between points determine truncation?

## Setting

Write 𝒞 for coinductively complete (∞,ω)-categories (Loubaton; Gepner–Heine, *Oriented category theory*, arXiv:2510.10504), with the lax Gray tensor ⊗. Dᵏ is the k-globe and ⊤ the terminal object.

A **model** is a presentable (∞,1)-category 𝒦 with the structure below. 𝒞 is the intended one.

1. **Gray structure.** A biclosed monoidal structure ⊗ on 𝒦 with unit ⊤, and a colimit-preserving monoidal functor 𝒞 → 𝒦 that preserves ⊤. The images of the globes are again written Dᵏ. For objects W, C, a *k-cell of 𝒦(W, C)* is a map W ⊗ Dᵏ → C. For k ≥ 1 it is *invertible* if it factors through W ⊗ Dᵏ → W ⊗ Dᵏ⁻¹, the collapse of the top cell. A *point* of C is a map ⊤ → C, and a *cell of C* is a cell of 𝒦(⊤, C). For points x, y of C, Hom_C(x, y) is the fibre over (x, y) of the lax cotensor [D¹, C] → C × C, where maps W → [D¹, C] are maps W ⊗ D¹ → C.
2. **Groupoids.** C is *k-groupoidal* if every cell of 𝒦(W, C) of dimension ≥ k is invertible, for every W. A *groupoid* is a 1-groupoidal object.
3. **Descent.** p : E → S is a *cocartesian fibration* if 1-cells of S lift to cocartesian 1-cells of E, also for families W × D¹ → S with a parameter W (the pseudo reading; no lifts are assumed for lax families W ⊗ D¹ → S), and the maps on homs are fibrations with the dual lifting property, at every level. Pullback along a cocartesian fibration preserves colimits. Cocartesian fibrations over a colimit S = colim Sᵢ are the same as compatible families of cocartesian fibrations over the Sᵢ, with equivalences as transition maps. Cocartesian fibrations over a lax colimit of a graph of objects are the same as families with arbitrary maps as transitions along the arrows. The same holds for those maps between fibrations over S that preserve cocartesian cells at every level and are compatible with the transitions up to invertible cells, and likewise for the higher cells between such maps.

   *Free fibrations.* For a point a of C, the lax slice a ↓ C → C is the free cocartesian fibration on a, and C ↓ a → C is the free one of the dual variance. Their fibres over y are Hom_C(a, y) and Hom_C(y, a). This follows from the definition and the lax cotensor, and so does the version for a map q : W → C in place of a. With descent it computes homs out of a, or into a, in a glued object.
4. **Full sub-objects.** For a property φ of points of C that is invariant under equivalence and is one of "a given cell c(x) is invertible", "a given object D(x) is k-groupoidal" or "a given object D(x) is n-truncated" (defined below), with c or D a construction in x, there is a mono Full(C; φ) → C. A map h : W → C factors through it as soon as h ∘ w has φ for every point w of W. Every cell between maps into Full(C; φ), taken in C, lifts. Conversely, every *point* of C that factors through Full(C; φ) has φ. (Nothing is asserted about φ over other objects W → Full(C; φ).) Points are maps out of ⊤ here, without a parameter. This restricts the models: it forces every object without points to be empty (see the follow-up). So ω-categories internal to an ∞-topos 𝒳 form a model only if every non-initial object of 𝒳 has a global point. For 𝒳 = 𝒮 × 𝒮, pairs of spaces, this item fails already at C = ⊤.
5. **Wide sub-objects.** For k ≥ 1 and a set S ⊆ {1, …, k − 1} of dimensions there are monos Sub(C; S) → C and Sub(C; S, k) → C.
   - A map h : W → C factors through Sub(C; S) as soon as h sends every j-cell **of W**, j ∈ S, to an invertible cell.
   - It factors through Sub(C; S, k) if, in addition, h sends every cell of 𝒦(X, W) of dimension ≥ k to an invertible one, for every X.
   - The inclusions themselves have these properties.
6. **Mixed cells.** For u : X ⊗ Dⁱ → P and v : Dʲ ⊗ Y → Q with i, j ≥ 1, the *mixed cell* u ⊗ v is X ⊗ Dⁱ ⊗ Dʲ ⊗ Y → P ⊗ Q. A map P ⊗ Q → Z *inverts* it if, for the induced map Dⁱ ⊗ Dʲ → X\(Z/Y), the top cell of Dⁱ ⊗ Dʲ goes to an invertible (i + j)-cell. Here X\(Z/Y) is the two-sided internal hom: maps V → X\(Z/Y) are maps X ⊗ V ⊗ Y → Z.
   - The comparison P ⊗ Q → P × Q is the localisation at the mixed cells: maps P × Q → Z are the maps P ⊗ Q → Z that invert all of them.
   - Let p, q ≥ 1. Suppose every cell of P of dimension j with 1 ≤ j < p is invertible, every cell of Q of dimension j with 1 ≤ j < q is invertible, and Z is (p + q)-groupoidal. Then every map P ⊗ Q → Z inverts all mixed cells.
   - If P or Q is a groupoid, every map P ⊗ Q → Z inverts all mixed cells, for every Z.
7. **Fibrewise localisation.** Let q : G → S be a cocartesian fibration and w : W × D¹ → G a family of arrows, with W arbitrary, whose arrows lie in the fibres of q and are carried to arrows of the family by cocartesian transport. Let L := G ⊔_{W × D¹} W be the localisation of G at w. Then L → S is a cocartesian fibration, G → L preserves cocartesian cells at every level, and the formation of L commutes with base change along every X → S. A map of fibrations that preserves cocartesian cells and carries one such family into another induces a map of the localisations that preserves cocartesian cells.
8. **Points and cores.**
   - *(P), the point test.* A map W × D¹ → Z factors through the projection W × D¹ → W as soon as its restriction along every U → W, U a groupoid, does.
   - Every W has a *groupoid core*: a groupoid Core(W) → W through which every map from a groupoid to W factors uniquely.

**Truncation.** Let P_m(C) be the object of parallel pairs of (m − 1)-cells of C, the lax cotensor of C by ∂Dᵐ. For n ≥ 0, C is *n-truncated* if it is (n + 1)-groupoidal and the universal pair over P_{n+2}(C) has a filler. Equivalently, for every W, cells of 𝒦(W, C) above dimension n are invertible and any two parallel (n + 1)-cells of 𝒦(W, C) are joined by a cell. In 𝒞 these are the (n, n)-categories.

## Question

*A partial answer has been received. The section "Follow-up" at the end says what is now known and asks what is left.*

Let n ≥ 1, and suppose Hom_C(x, y) is (n − 1)-truncated for all points x, y of C. Is C n-truncated, in every model? Give a proof from 1–8, or a model and an object C where it fails. If it fails, give the weakest additional principle that implies it.

A proof should be finitary if possible: it should use the universal properties for finitely many diagrams, and not a colimit indexed by the points of C.

## What is known

- The statement is true in 𝒞. The homs between points determine the space of maps Dᵏ → C for each k, and hence C.
- For n = 0 the analogous statement is false: D¹ has (−1)-truncated homs.
- **Generated objects have the expected cells (sketch).** Write ι : 𝒞 → 𝒦 for the functor of item 1. Then ι[Dᵐ, K] ≃ [Dᵐ, ιK] and ι[∂Dᵐ, K] ≃ [∂Dᵐ, ιK] for every K in 𝒞 and every m. So if K is an (n, n)-category, ιK is n-truncated in every model. In particular this holds for the free object on a pasting diagram of dimension n, for example Dⁿ. So these objects give no counterexample.
  - ι preserves finite products. One shows this first for posets, then for D¹ × D¹ by item 6, then for suspensions and colimits.
  - By descent, ι sends the free fibration x ↓ K → K at a vertex to the free fibration x ↓ ιK. For a map q : Q → K let q ↓ K be the lax comma object, the pullback of [D¹, K] along q at the source. It preserves colimits in q, so ι(q ↓ K) ≃ ιq ↓ ιK follows for every q from the case Q = Dʲ. For Dʲ = ΣC with C = Dʲ⁻¹ and ends q₀, q₁, the object q ↓ K is glued from q₀ ↓ K, q₁ ↓ K and products of q₁ ↓ K with C and with C ⊗ D¹, so the case of a vertex suffices.
  - For q = 1_K this gives ι[D¹, K] ≃ [D¹, ιK]. Iterating gives cubes, and Dᵐ is a retract of a cube.
  - For the boundaries, ∂Dᵐ is the suspension of A = ∂Dᵐ⁻¹: the pushout that collapses each end of D¹ ⊗ A to a point (∂D¹ = ⊤ ⊔ ⊤). With L = [A, K] and Δ : K → L the constant maps, [D¹ ⊗ A, K] = [D¹, L], so [∂Dᵐ, K] ≃ K ×_L [D¹, L] ×_L K. That is the pullback of Δ ↓ L → L along Δ. Here Δ ↓ L → L is a cocartesian fibration. ι preserves such pullbacks by descent, because a cocartesian fibration over ιB is determined by its fibres and transitions, and ι preserves both. Induct on m, for all K at once, starting from [∂D¹, K] = K × K.
- **It holds when C is a groupoid (sketch).** The argument uses that D² is 3-groupoidal, which follows from the previous item. Call this (D2).
  - *Monos are detected on points.* Let T be a groupoid and S → T a mono through which all points factor. Then S ≃ T, given (D2). Let P be T × D¹ with its arrow inverted over S. Base change along a point t : ⊤ → T is along a cocartesian fibration, because every cell of T is invertible. So it preserves the colimit P. Every 1-cell of P is invertible, because it lies over a point t of T, and there S_t ≃ ⊤ and the fibre of P is ⊤. Let L be T × D² with its 2-cell inverted over S, and Z := Sub(L; ∅, 3), which is 3-groupoidal. By (D2) the maps T × D² → L and S × D¹ → L factor through Z. So the collapse T × (D¹ ⊗ D¹) → T × D² → Z extends to a map P ⊗ D¹ → Z. By 6 with (p, q) = (2, 1) it inverts the mixed cell, so T × D² → L factors through T × D¹. Hence L ≃ T × D¹ over T. Now compare the homs from the target 1-cell to the source 1-cell. In T × D¹ it is T, over T. In L it is S: by the free fibrations of item 3 and descent along the pushouts that define L and P, Hom_L(0, 1) ≃ P and Hom_P(1, 0) ≃ S. So S ≃ T.
  - *Families over groupoids.* Let g : X → Y be a map over a groupoid B that is an equivalence at every point of B. The object of inverse data for g over B exists by 3, and is a mono into B through which every point factors. So g is an equivalence.
  - Apply this over C × C to the fibrewise (n − 1)-truncation of [D¹, C].
- Given (D2), the same argument over U × U shows, for every C satisfying the hypothesis, that Hom_C(x, y) is (n − 1)-truncated over U for all maps x, y : U → C with **U a groupoid**. What is missing is the passage from groupoids U to arbitrary W. (The follow-up below does this for one of the two variables, under an assumption.)
- The statement holds in every model whose objects are determined by maps out of U ⊗ Dᵏ with U a groupoid, for example ω-categories internal to an ∞-topos 𝒳 as in item 4, when they form a model. For a general 𝒳 the points x, y in the hypothesis would have to be replaced by maps U → C with U a groupoid. With points out of ⊤ the statement is false there: over 𝒮 × 𝒮, the object (∅, Dⁿ⁺¹) has no points and is not n-truncated.
- In general, objects need not be determined by such maps. Take pairs of an object of 𝒞 and a class of distinguished arrows, containing the equivalences and closed under composition, with maps that preserve the class. This structure appears to satisfy 1, 2, 4, 5 and 6, but it violates 3. Over D² = ΣD¹, the fibres ⊤ and D¹ with the identity action do not glue to a cocartesian fibration, as one sees by restricting along W ⊗ D¹ → D², where W is D¹ with its arrow distinguished. We know no model that satisfies 3 and in which the U ⊗ Dᵏ do not determine objects.
- Two structures that are not models: the arrow category of 𝒞 violates 6 (take P = (∅ → D¹), which has no cells of its own). Functors from objects of 𝒞 to spaces violate descent over lax colimits.

## Why it matters

In a formal language for (∞,ω)-categories whose constructions are given by universal properties, truncation can be a structure on an object: a filler for the universal parallel pair. Such a structure has to be constructed for each object. A hypothesis about homs between points is what one can usually verify, by descent or by an encode–decode argument. If the question has a positive answer, "n-truncated" can be proved from such computations, for example for objects glued from given ones by descent, with no further axiom. If the answer is negative, one principle about points has to be added, and we want the weakest.

## What would count as a solution

A proof from the listed structure, a countermodel with the verification that 1–8 hold in it, or a reference.

## Literature

- C. Barwick and C. Schommer-Pries, *On the unicity of the theory of higher categories* (arXiv:1112.0040), characterise (∞,n)-categories by axioms that include generation by cells. Generation is what the models above are not assumed to have, and with it the statement is immediate.
- L. Martini, *Yoneda's lemma for internal higher categories* (arXiv:2103.17141), treats categories internal to an ∞-topos, where equivalences are tested on families over all objects of the topos and not on global points.
- F. Abellán and L. Martini, *(∞,2)-Topoi and descent* (arXiv:2410.02014), is the closest treatment of descent that we know.
- We found no statement of the question itself in a brief search.

## Follow-up

*Fourth revision. This section replaces all earlier versions. In the setting, item 8 is new: the point test (P) is now one of the listed rules, so you may use it. Item 3 says which reading of the fibration axiom is meant. The lead question is now the finite form of your argument. Whether (P) follows from the other items is the second question.*

Thank you for the three answers. The last one shows that, given (P), a map of cartesian fibrations that preserves cartesian cells is an equivalence as soon as it is one over every groupoid. The same was known for cocartesian fibrations. So **with item 8 the answer to the question at the top is yes, for every C.** Everything in this section is at the level of a sketch.

**What is missing.** The proof shows that a filler exists. It does not construct it by finitely many uses of the items. In a formal language n-truncation is a structure, and only a finite construction gives the filler as a term.

By *finite* we mean: finitely many uses of items 1–8, for a generic object C, with finite limits, finite colimits, free fibrations, gluing by descent, localisation at one family, and cores. (P) may be used for finitely many W and Z, with its premise checked for a generic groupoid U → W. The adjoint functor theorem, infinite resolutions, and coproducts over all points or all small groupoids are not allowed.

**Notation.** B = [Dⁿ, C], E = [∂Dⁿ⁺², C], and r : E → B is the restriction to one n-face. C is n-truncated exactly when r is an equivalence, and the filler is read off from an inverse of r. For y : U → C, write r_y : E_y → B_y for the restriction to the target pole y. It is a map over S = C × U that preserves cartesian cells.

**The steps, and which are finite.**
1. *Over groupoids in both poles.* r is an equivalence over U × U′ → C × C. The proof takes the object of inverse data of a map over a groupoid base, and shows that it is all of the base because it contains all points. That object is built from the mapping object Map_G(Y, X) over the groupoid base G. We have no finite construction of it when G is not a set.
2. *Cocartesian detection.* This is finite. For a : F → F′ over W, preserving cocartesian cells, there is a cocartesian fibration M(a) → W × D¹ with ends F and F′ and transition a, by gluing over D¹ and pullbacks. Put V := Core(W). Every map from a groupoid to W factors through V, so by (P) the pushout (W × D¹) ⊔_{V × D¹} V is W. If a is an equivalence over V, then M(a) descends to W, so it is constant along D¹.
3. *Cartesian detection.* Your proof represents L ↦ Map(L ×_S X, Z) by a cocartesian fibration D_Z(X) → S. It uses the adjoint functor theorem and a resolution of X by free cartesian fibrations.

**What we can do finitely towards step 3.**
- *Colimits.* Let X → S be a cartesian fibration and let S be the colimit of a finite diagram u_j : U_j → S. Then X is the colimit of the U_j ×_S X. Indeed U_j ×_S X is a retract of (u_j ↓ S) ×_S X, naturally in j, by x ↦ g*x for g : u_j(w) → s and x over s. The colimit of the (u_j ↓ S) ×_S X is (S ↓ S) ×_S X by your lemma on total spaces (for any map Q → S, the functor T ↦ Q ×_S T from cocartesian fibrations over S to 𝒦 preserves colimits; its proof uses item 7 for one family), applied to this one diagram. This does not give detection: it presents X, but it does not show that a family of cartesian fibrations over the U_j comes from S.
- *Sieves.* Let K → S be a mono and a cartesian fibration, and let every map from a groupoid to S factor through K. Then K = S. Indeed K ↓ S → S ↓ S is a map of cocartesian fibrations over the target, and it preserves cocartesian cells. Over a groupoid u : U → S it is an equivalence. Indeed u factors through K, so by the freeness of S ↓ u (item 3, dual variance) the source projection S ↓ u → S factors through K, and K ×_S (S ↓ u) = S ↓ u. By step 2 it is an equivalence, and at the identity arrows this says that every s lies in K.
- *Duality.* If 𝒦 has an involution that extends C ↦ C^coop on 𝒞 (reversal of cells of every positive dimension) and preserves ⊗ in its given order, as (A ⊗ B)^coop ≅ A^coop ⊗ B^coop does in 𝒞, then items 3 and 7 hold for cartesian fibrations, and step 3 is finite: it is step 2 under the involution. Items 1–8 do not assume such an involution.
- *Reduction to a terminal point.* The argument for sieves applied to a general a : X → Y gives X ↓ S → Y ↓ S. It is enough that this is an equivalence over groupoids u : U → S. So S may be replaced by S ↓ u. That does not lead further, because the fibres of X over S ↓ u are not determined by those over u.

### Follow-up questions

1. **A finite form.** Is there a finite construction, in the sense above, of an inverse of r from the hypothesis on homs? The parts that are missing are step 1, for a groupoid base that is not a set, and step 3, for the one map r_y. For step 3, for example: can D_Z(X), with X = E_y and Z = X, be built finitely? Or can a cartesian fibration over S × D¹ that is constant over Core(S) × D¹ be shown finitely to be constant along D¹? Step 3 would be finite given the involution above, or given only the cartesian form of item 3's gluing over the one pushout (S × D¹) ⊔_{Core(S) × D¹} Core(S) and over D¹. The involution does not help with step 1, which is self-dual. If there is no finite construction, which single principle about fibrations, sound in 𝒞 and as weak as possible, supplies one?
2. **The point test.** Does (P) follow from items 1–7, for all W and Z? Give a proof, or a model of items 1–7 in which it fails. The smallest case is whether an object T as described below must be ⊤. For a positive answer in that case, (Cyl) below, for the pullbacks of s ↓ ΣT to arbitrary A → ΣT, is enough. A model with such a T ≠ ⊤ would answer both (P) and the question at the top, without item 8, negatively.

### Background to question 2: the point test without assuming it

In this part only items 1–7 are assumed. Item 4 does not give (P): the full sub-object of W on the points where the arrow is invertible is all of W, but item 4 asserts nothing about the arrow over W itself. Item 7 does not give it either, because it inverts a family as a cell over W.
- *Cells.* It holds when W is a colimit of objects U ⊗ Dᵏ with U a groupoid. So it holds in every model in which such colimits give all objects. A countermodel must contain objects that are not of this form.
- *Fibrations as tests.* Let S be 2-groupoidal with all arrows ⊤ ⊗ D¹ → S invertible, and let A → S be a cocartesian fibration such that every point of S lifts to A. Then a map S × D¹ → Z collapses as soon as its restriction to A × D¹ does. This is your last answer, by item 7.
- *Objects without points.* In every model, an object W with no map ⊤ → W is empty. This uses item 4 with points out of ⊤. Let F be the full sub-object of ⊤ on the points where the arrow of D¹ is invertible. If that arrow is not invertible, F has no points. F → ⊤ is a mono, so F is a groupoid, and the first bullet of "It holds when C is a groupoid" gives F = ∅. By item 4, W → ⊤ factors through F. (If the arrow is invertible, every object is a groupoid, and the same bullet applies to W.)
- *The shape of a counterexample.* Let M → W be the largest sub-object over which a given W × D¹ → Z collapses. If all points of W lie in M, then every X → W with X ×_W M = ∅ is empty. Also, a cell X ⊗ Dᵏ → W with k ≥ 1 lies in M as soon as its boundary does.

**The smallest case.** Suppose that some 2-groupoidal object with all its arrows ⊤ ⊗ D¹ → Y invertible is not a groupoid. By your last answer there is then such an object T with these properties:
- T has an initial point 0, that is, 0 ↓ T → T is an equivalence, with arbitrary parameters;
- the space of points of T is contractible, and all arrows ⊤ ⊗ D¹ → T are invertible;
- T is 2-groupoidal, and T is not ⊤.

**Such a T also refutes the statement at the top, for n = 1 or n = 2.** The only hom of T between points is Hom_T(0, 0) = ⊤, so for n = 1 the statement says that T is 1-truncated. Suppose it is. The points of ΣT are the two poles, and its homs between them are ⊤, ∅ and T, all 1-truncated. So for n = 2 the statement says that ΣT is 2-truncated, hence 3-groupoidal. Then T ⊗ D¹ → ΣT inverts all mixed cells, by item 6 with (p, q) = (2, 1). As T = Hom_{ΣT}(s, t), every arrow X ⊗ D¹ → T is invertible, so T is a groupoid. A groupoid with a contractible space of points and an initial point is ⊤, a contradiction. So (P) implies the statement at the top, and that statement implies the smallest case of (P).

Moreover, every map U ⊗ Dᵏ → T with U a groupoid is constant at 0, but the arrow from 0 to the generic object of T is not invertible. Your test along cocartesian fibrations A → T says nothing more here, because T ≃ 0 ↓ T, so every such A with a point over 0 has a section.

**A statement that settles the smallest case.**

(Cyl) For every cocartesian fibration E → A, the map E ⊗ D¹ → (A ⊗ D¹) ×_A E is an epimorphism of the (∞,1)-category 𝒦, that is, restriction along it is a mono on spaces of maps.

Let Y be 2-groupoidal with all arrows ⊤ ⊗ D¹ → Y invertible, and let s be the source pole of ΣY. The free fibration s ↓ ΣY has fibres ⊤ and Y, and its transition along Y ⊗ D¹ → ΣY is the identity of Y. If (Cyl) holds for the pullbacks of s ↓ ΣY along all maps A → ΣY, then s ↓ ΣY is pulled back from the localisation Z of ΣY at the 3-groupoidal objects. By item 6 with (p, q) = (2, 1), the map Y ⊗ D¹ → Z inverts all mixed cells. So the transition along the 2-cell of Z given by any arrow X ⊗ D¹ → Y is invertible. That transition is the arrow itself, so Y is a groupoid. The same use of item 6, without (Cyl), shows that T is not Hom_Z(z, z′) for any 3-groupoidal Z.

(Cyl) holds when A = ⊤, when E = A and when E = A × B. It is local in A by item 3, that is, it holds for a colimit of objects A when it holds for the pieces. For free fibrations q ↓ A it is local in q as well, by your lemma on total spaces.
