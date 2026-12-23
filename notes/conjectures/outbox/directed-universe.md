# A directed universe for a type theory of ω-categories

We have a type theory 𝕋 in the style of CaTT. Its objects are ω-categories, its maps are functors and its higher cells are lax transformations. It has no universe: there is no object whose points are objects. We want one, and we do not know the right notion. The question, in one sentence:

> **What is a universe of ω-categories inside a type theory of ω-categories, what are its rules, and what follows from it? Or why can there be none?**

§1 fixes the setting, §2 describes 𝕋, §3 says what a universe is for, §4 collects what is known, with four obstacles that any answer has to deal with, and §5 asks the question in full. Appendix A sketches a construction that §4 uses. You are free to change our formulation. A better notion than the one we ask about is a good answer.

## 1. Setting

### 1.1 The model

An **ω-category** is an (∞,ω)-category. Cat_ω is the (∞,1)-category of small ones. There are two versions. In the *inductive* one, the limit of the (∞,n)-categories along the functors that discard non-invertible top cells, a cell with an endless tower of inverses need not be invertible. In the *coinductive* one it is ([G], [L2], [ORW]). Say which one you use, and whether the choice matters for your answer.

*Notation.* ⊤ is the point, ∅ the empty ω-category, Dᵏ the walking k-cell and I := D¹ the walking arrow. An object, or point, of A is a map ⊤ → A. Hom_A(x, y) is the ω-category of cells from x to y. f ; g is the composite with f first. "Invertible" means an equivalence in the model, and ≃ is equivalence. A **groupoid** has all cells of positive dimension invertible. Core(A) is the largest groupoid in A. An **n-category** is an (n,n)-category, so a 0-category is a set and a (−1)-category is a proposition. *Merely* means up to propositional truncation. Fun(A, B) is the function object for ×.

Cat_ω is cartesian closed. It also has the **Gray tensor product** ⊗ ([C]), which is monoidal with unit ⊤, not symmetric, and closed on both sides. I ⊗ I is a square with a directed 2-cell in it, and I × I is the same square with that cell inverted.

The theory is read in 𝒦, the ω-categories with functors and lax transformations. A k-cell of 𝒦(A, B) is a map A ⊗ Dᵏ → B. So a 1-cell α : F ⇒ G has for each arrow f : x → y of A a cell α_x ; G f → F f ; α_y, which need not be invertible. Composition is a map 𝒦(A, B) ⊗ 𝒦(B, C) → 𝒦(A, C). So **𝒦 is not an ω-category**. It is enriched in (Cat_ω, ⊗), an *oriented category* in the terminology of [GH1]. A transformation is **pseudo** if it factors through A × I.

### 1.2 Families

A **family** over X is a cocartesian fibration p : E → X. For every arrow f out of p(e) there is a cocartesian arrow out of e over f, and correspondingly in higher dimensions ([L1], [GH2]). Transport along f : x → y is a functor E_x → E_y. A map of families over X *preserves lifts* if it takes cocartesian cells to cocartesian cells. There are other variances, since the direction can be reversed in each dimension.

### 1.3 What a context means

A context of 𝕋 is read as the space of its instances in 𝒦, and a term over it as a choice that depends on the instance. Because instances form a *space*, such a choice is natural for equivalences of instances. For example, a term b : ⊤ → B in the context gives a choice for each point of Core(B), and not a functor on B. In a type theory whose contexts are themselves directed, the universal property of a universe has to be restricted by a modality to closed families ([LOPS], [GWB1], [GWB2]). Here a context is already of the restricted kind. We expect that no modality is needed, but this is to be checked.

## 2. The theory 𝕋

This is a description. It is complete where a universe would touch the theory, and brief elsewhere. 𝕋 is sound in 𝒦. If a sentence below seems to allow something false in 𝒦, read it in the way that is sound, and tell us.

**Judgments.** There are contexts, types, terms and substitutions, as in CaTT [FM]. The types are:
- ⋆, the sort of objects. It is not an object, and no term denotes the collection of all objects;
- (X₁, …, Xₙ ▸ Z), the multimaps, read as maps X₁ ⊗ … ⊗ Xₙ → Z. For n = 1 this is X → Z;
- t → u and t ≡ u for parallel terms t, u: the directed cells and the invertible ones. t ≡ u is also a type for two objects t, u. A cell c : t ≡ u gives a map or cell |c| : t → u.

**No definitional equality.** Two terms are equal only if they are the same expression after substitution. There are no β or η rules. Laws and universal properties are stated by cells of type ≡.

**Coherence.** One rule, that of CaTT, gives composites and coherences for pasting diagrams. Interchange across an object is a directed cell, as in 𝒦. The context of a coherence may also contain cells c : u ≡ y with y a variable. Such a cell is contracted to an identity first. This is induction along ≡.

**Equivalences.** (eqv): if t : a → b has a left and a right inverse, there is c : a ≡ b with |c| ≡ t. This includes maps between objects. So an equivalence A ≃ B gives A ≡ B, and any type of cells or maps can be moved along it.

**First and last structures.** A **signature** Δ over Γ is a list of entries: carriers X : ⋆, operations d : (S₁, …, Sₙ ▸ T), and cells between multimaps, of type → or ≡. The Sᵢ and T are built from objects over Γ, carriers, and first and last structures of signatures whose carriers' places are again of this kind and covariant. Δ is *first* if every operation or cell ends in a carrier, as for ⊤ → X and X → X. It is *last* if every operation or cell starts from a carrier, or from a lax pullback of a carrier along a fixed map, with objects over Γ beside it, as for W → A and W → B. A *morphism* σ → τ of structures of Δ has a map for each carrier and a cell of type **≡** for each other entry.
- A first signature has a first structure μΔ, and a last one has a last structure ∀Δ. Each has a morphism to, or from, every other structure, and that morphism is unique up to ≡.
- *First structures:* ℕ, W-types, coproducts, pushouts, ⊗, quotients, truncations, localisations, and the free ω-category ⟦Θ⟧ on a finite list Θ of cells. Carriers may be declared over an object B, which gives inductive families.
- *Last structures:* finite limits, lax pullbacks (comma objects), Hom_C(x, y), the function objects for × and on both sides of ⊗, streams, and Core(Y).
- (nat): *every term over a signature is natural along morphisms.* Let σ be a structure of Δ on objects A over Γ. Let C be a type that may mention a second structure τ, on carriers B, and a morphism h : σ → τ. C is a type of multimaps, or of cells between multimaps. The sources of the multimaps have to be objects over Γ, and their target has to be covariant in B. Then a term p : C[σ, 1_σ] gives a term p⟨h⟩ : C for all τ and h, with p⟨1_σ⟩ ≡ p. There is no condition on the two ends of C if C is a type of cells. *Example:* let Δ be a monoid X with two points x, y, and t a point of X made from them. Then (nat) gives h(t(x, y)) ≡ t(h x, h y) for every homomorphism h.

**Products.** A × B is A ⊗ B with its mixed cells inverted.

**Families.** That p : E → X is a family is expressed by a finite list of data: for the universal arrow out of a point of p, a chosen lift, and data that say that it is cocartesian. These data are unique. There is no type of families, and ⋆ does not occur as a target.

**Descent.** Let S be a pushout B ⊔_A C, or a cylinder A ⊗ I. Families on the pieces glue to a family on S that restricts to the given ones. For a pushout the gluing datum is an equivalence of the two restrictions to A. For a cylinder it is **any** map over A between the two families, and it need not preserve lifts. That a family over S is glued from its restrictions is then a theorem.

**Full images and equivalences.** For a groupoid G and a monic map G → Core(L) there is a full image, the full sub-ω-category of L on G, and it has no other objects. A map is an equivalence if every cube in the target, given with a sphere of lifts, merely has a lift that fills the sphere. So equivalences are detected on cells, and Whitehead's theorem holds for groupoids.

**Form.** Two rules above say only that *a certain map, which can be written down, is invertible* (products and full images). We like this form.

**What is known about 𝕋** (proofs on paper, not published and not checked by machine): 𝕋 is sound in 𝒦. Checking is decidable. It is canonical: a closed cell of a free ω-category ⟦Θ⟧ between CaTT terms is joined by a cell of type ≡ to a CaTT term, and every closed point of ℕ to a numeral. Its assumptions are the ones listed here: coherence with contraction, (eqv), first and last structures, (nat), products, descent, full images and the rule on cubes.

## 3. What a universe is for

𝕋 proves much of ordinary and higher category theory about *given* objects and *given* families. The statements below quantify over all small ones, or treat them as the points of an object, and 𝕋 does not give them. Two are special: T10 is a theorem of 𝕋 for one given F, and we do not know whether 𝕋 proves T9. In 𝒦 they hold when "small" refers to a Grothendieck universe in the metatheory and U is the ω-category of small ω-categories. U⁺ is the same for the next universe. They are the tests for an answer.

- **T1. Classification.** Maps c : X → U correspond to families over X with small fibres, naturally in X. Equivalences of families correspond to invertible cells of maps, maps of families that preserve lifts to pseudo transformations, and arbitrary maps over X to lax transformations.
- **T2. Homs.** Hom_U(a, b) ≃ Fun(El a, El b), with composition of functors as composition.
- **T3. The hierarchy.** U is a point of U⁺, up to equivalence, and U → U⁺ is fully faithful. For n ≥ 0 the small n-categories form a full subobject U_n of U that is an (n+1)-category. U_0 is the category of sets. The small propositions form a poset, the truth values. The small groupoids form a full subobject that classifies the families with groupoid fibres.
- **T4. Yoneda.** For C with small homs, Hom_C is a map Cᵒᵖ × C → U (ᵒᵖ reverses the arrows only). The map y : C → P(C) := Fun(Cᵒᵖ, U) is fully faithful, and Hom_{P(C)}(y c, F) ≃ F(c), naturally in c and F.
- **T5. Cocompletion and Kan extension.** P(C) is the free cocompletion of a small C, for the right class of colimits. For f : C → D between small objects, restriction Fun(D, U) → Fun(C, U) has a left and a right adjoint, as maps between these objects.
- **T6. Adjoint functor theorem.** A notion of presentable object, and the theorem that colimit-preserving maps between them have right adjoints.
- **T7. Objects of structures.** The category of monoids, of groups, of rings, and the (n+1)-category of small n-categories are objects, built from U by the limits of 𝕋, and their homs are the homomorphisms. *Example:* sets with a binary operation are the lax limit of the two maps A ↦ A × A and A ↦ A from sets to sets, that is, pairs (A, m : A × A → A). An arrow is then a map f : A → B with m_A ; f = (f × f) ; m_B. The free group functor and the forgetful functor are maps, and they are adjoint.
- **T8. Recursion into types.** For a small A, a family T over ℕ with T₀ ≃ A and T_{n+1} ≃ Fun(T_n, T_n). The step is not covariant, so it is not a map U → U. It is one on Core(U). 𝕋 without a universe does not prove this, already for A = ℕ (§4.1, item 6).
- **T9. Truth values.** A set of truth values with ⊥ ≠ ⊤, closed under finite meets and joins and under ∃ along maps of small sets, in which p is true iff its value is ⊤. *A consequence we want:* let R be the initial set with a map from ℚ, a separated premetric and limits of Cauchy approximations. Then 0 ≠ 1 in R. We cannot prove this in 𝕋. With T9 it is short: use lower cuts of rationals with values in the truth values.
- **T10. Classifying objects.** For a small groupoid F, the full subgroupoid BAut(F) of Core(U) on the groupoids merely equivalent to F. Its loops at F are the self-equivalences of F.
- **T11. Descent.** For small families, descent as in §2 follows from T1 and the universal property of the colimit.
- **T12. Statements about all structures.** "For every group G" can be the domain of a map, so that a construction on groups is a functor on the category of groups, and its naturality is part of its type.

## 4. What is known

### 4.1 Results

1. **The universal family exists in the model.** Let ω be the (large) ω-category of small ω-categories. Pseudo-natural maps X → ω form an ω-category equivalent to that of families over X with small fibres and maps that preserve lifts. With lax transformations X ⊗ I → ω as 1-cells, one gets families with *all* maps over X. Also Hom_ω(A, B) ≃ Fun(A, B). All of this is up to conventions on variance ([L1], Theorem 4.1.4.2, Corollary 4.1.4.3 and (4.1.1.24); [GH3], Theorem 1.8.2). For (∞,n)-categories see [N] and [MRR], for lax transformations of (∞,2)-categories [AGH]. The Yoneda embedding for ω-categories is Theorem 4.2.1.20 of [L1].
2. **Directed univalence is a consequence of classification.** Families over I with fibres A, B are functors A → B. More generally, families over the suspension of Y with fibres A and B are maps Y → Fun(A, B). So T1 gives T2.
3. **In simplicial type theory** the category of spaces and the category of (∞,1)-categories have been constructed inside a universe of all types, with directed univalence and straightening ([GWB1], [GWB2]). They use modalities and an extra right adjoint to the exponential by the interval, which exists only after passing to a cubical model. [CRS] proves directed univalence for the universal left fibration in simplicial objects in an ∞-topos.
4. **In (∞,2)-topoi** [AM], descent for fibrations is equivalent to exponentiability of fibrations together with classifying objects for the relatively κ-compact ones, for κ large enough.
5. **Classifiers of given families need no universe.** For (∞,1)-categories: for any functor Y → X there is a directed univalent cocartesian fibration that has every fibre of it among its fibres, and it classifies the families whose fibres are among its own ([SW], Theorems 7.7 and 8.1). The proof uses descent and a directed form of Rijke's join construction [R]. We have the same for ω-categories *inside* 𝕋, by an argument on paper (Appendix A):

   > **Theorem C.** Let K be a groupoid and F → K a map. There are an object B, a map j : K → B and a family El → B with El_{j k} ≃ F_k, such that Hom_B(j k, j k′) ≃ Fun(F_k, F_{k′}), and maps X → B correspond to the families over X whose fibres are merely equivalent to some F_k, for every object X.

   *Example:* the finite sets, from the family over ℕ whose fibre at n is {1, …, n}.
6. **Strength** (an argument on paper). The ω-categories with fewer than ℶ_ω cells are closed under all the rules of 𝕋. A U in this model that contains ℕ and is closed under A ↦ Fun(A, 2) would have a total object with at least ℶ_n cells for every n. So no such U is definable in 𝕋, and T8 for A = ℕ is not provable there. A universe with this closure is a new assumption, and a model needs more than 𝕋 does. An inaccessible cardinal is enough.
7. **Fixed points.** The two versions of (∞,ω)-categories are fixed points of enrichment: the coinductive one is a terminal coalgebra, and the inductive one an initial algebra, in the sense made precise in [G]. So one can ask whether U has an intrinsic characterisation by an equivalence between U and the object of categories enriched in U.

### 4.2 Four obstacles

**O1. Codes for arbitrary objects contradict (nat).** Suppose that a rule gives a code ⌜X⌝ : ⊤ → U with El ⌜X⌝ ≃ X for an object *variable* X, possibly under a hypothesis that does not determine the code. Take the signature (X : ⋆) and the type C := (⌜A⌝ ≡ ⌜B⌝), for h : A → B. Its ends are points of U, so it has no sources, and its target U is over Γ. So C is allowed. From refl at h = 1_A, (nat) gives ⌜A⌝ ≡ ⌜B⌝ for *every* map h : A → B. For ∅ → ⊤ this gives ∅ ≃ ⊤. The same happens with a rule that turns a family over a fixed X, given by variables, into a map X → U.

The rule (nat) is sound without a universe, since then every term over a signature is natural in its structure. A code is not: along h it should give an *arrow* ⌜A⌝ → ⌜B⌝. The type ⌜A⌝ → ⌜B⌝ causes no trouble here, and (nat) at this type even gives the arrow of h. But for ⌜Fun(X, ∅)⌝ the directed type fails too. We see two ways out, and there may be better ones:
- *An object is small by data.* "A is small" means a : ⊤ → U with El a ≃ A, and "E → X is small" means c : X → U with E ≃ c*El. A morphism of signatures that contain such data respects a up to ≡, so its map A → B is an equivalence, and (nat) is harmless. Then the classification rule is empty, and the content of a universe lies in univalence and in closure of U under operations.
- *(nat) is changed,* for example by a variance for terms, so that codes are covariant, contravariant or neither.

**O2. The universe is not the last family in the ordinary sense.** One would like U to come from the rule for last structures, as "the last family with small fibres". With squares of maps as morphisms the last family is ⊤ → ⊤. The morphisms that make El → U last are the *cartesian* squares, those that identify E with the pullback. That a square is cartesian is not one of the ≡-cells by which a morphism of structures of a signature preserves the entries. Is there a signature, or a natural extension of the notion, for which U is the last structure? Or is U a first structure, generated by codes, with an arrow a → b for each functor El a → El b? The second is a directed form of a higher inductive-recursive definition, and Fun(El a, El b) is contravariant in a, so it is not a first structure as it stands.

**O3. Lax transformations do not form an object.** In an ω-category interchange is invertible. For lax transformations between functors it is not. So there is no ω-category whose objects are ω-categories, whose arrows are functors, whose 2-cells are all lax transformations, and whose whiskerings are the usual ones. The 2-cells of U are pseudo. The lax ones are present in another way: by T1, a cell of 𝒦(X, U) is a lax transformation between X-indexed families. A universe for which Fun^lax(A, B) is the hom, as in the oriented category of ω-categories of [GH1], has to be something other than an object of 𝕋.

**O4. The Gray tensor is not a functor on U.** The assignment A ↦ A ⊗ I does not extend to a functor U → U that acts on arrows as f ↦ f ⊗ I. *Proof.* Let α be the 2-cell between the two functors 0, 1 : ⊤ → I. It would go to a pseudo transformation between the two inclusions I → I ⊗ I at the ends of the first factor. In I ⊗ I there is one arrow between the images of each point of I, so the components are determined. Its naturality square is the generating square of I ⊗ I, whose two sides are not isomorphic. ∎ So closure of U under an operation has a different meaning for each operation: a functor for × and ⊔, a functor of mixed variance for Fun, and for ⊗ only a functor on the (∞,1)-category under U.

### 4.3 A reduction to test

By Theorem C, directedness and univalence do not have to be assumed. Suppose we are given only a groupoid K with a family F → K, not univalent, that is *closed*: for every operation wanted, applied to members of the family, the result is merely equivalent to a member. Then the classifier B of F is a directed univalent universe closed under these operations. So the one new assumption might be that **there is a closed family**, stated by operation symbols on K, with everything directed derived.

Closure can be stated without circularity, one variable at a time. Declare K and F. The classifier B is a term built from them, so later variables may mention it. For function objects, ask for a map m : K × K → K and an equivalence F_{m(k, l)} ≃ Fun(F_k, F_l) over K × K. For total objects, let P be the core of the object of pairs of a k and a map c : F_k → B, and ask for s : P → K and an equivalence of F_{s(k, c)} with the total object of c*El, over P. In the same way one can ask for a point n with F_n ≃ ℕ, and for other operations. In 𝒦, K := Core(U) and F := El satisfy all this.

So a universe can be a *hypothesis*: a finite context Γ_U, in which 𝕋 as it stands proves what follows from closure. For example, ℕ → K defined by a and k ↦ m(k, k) gives T8. This is our own argument, please check it. A new rule is then needed only to have a closed instance of Γ_U. What we do not know:
- whether 𝕋 with a constant for such an instance is still canonical. The maps m and s do not compute, and only the equivalences describe their fibres;
- whether one closure condition can replace the list;
- which universal property singles out one closed family among the many;
- whether all this is better than assuming U with

> (dua)  for a, b in Core(U), the map Hom_U(a, b) → Fun(El a, El b) given by transport is invertible,

which has the form "a map that can be written down is invertible", and closure of U under operations.

If U satisfies (dua), it is the classifier of its own family over Core(U), by Theorem C.

## 5. The question

**Main question.** Find the right notion of a directed universe for 𝕋, *pseudo or lax*. Give its definition and a finite set of rules in the style of §2, prove that they are sound in 𝒦 and compatible with the rules of 𝕋, and derive T1–T12. Or prove that no such rules exist, say which requirement is responsible, and give the best that can be had.

*Pseudo or lax.* The cells of 𝕋 between maps are lax, and by default we prefer the lax notion to the pseudo one. But by O3 an object of 𝕋 can only have pseudo transformations as its 2-cells. So there are two candidates:
- **U, an object of 𝕋.** Its arrows are functors and its 2-cells are pseudo transformations. T1–T12 are written for it.
- **𝕌, with all lax transformations as 2-cells.** For it to be an object, the objects of the theory have to be widened from ω-categories to oriented categories. That changes 𝕋 itself, beginning with coherence, since interchange inside an object is then directed.

Which is the right one for this theory? Is U determined by 𝕌, or 𝕌 by U? We ask for a reasoned comparison and not only a choice: what each gives for T1–T12, in the lax form where there is one, and what each costs in rules, decidability and canonicity.

*Directedness is the goal, and it need not be an assumption.* A closed family over a groupoid, from which the directed universe is derived as in §4.3, is a full candidate for the answer. So is a universe that is assumed to be directed.

We ask for the general notion: all dimensions, all objects X as bases, all the operations of 𝕋. A complete answer has these parts.

**A. The notion.**
1. Should the universe be U or 𝕌, as described above, or should there be both? Give the comparison.
2. What is the universe? Give a universal property that determines it among the objects of the theory, relative to a notion of smallness. Is it a last structure, a first structure, the classifier of a closed family, a fixed point of enrichment, or something else? If several of these descriptions are correct, prove that they agree.
3. What does "small" mean, and is it data, a property, or a judgment? Resolve O1.
4. Does one universe serve all variances of families, through opposites, or is there one for each? In 𝕋 the object Cᵒᵖ can be constructed.
5. What do U_n, the universe of groupoids, and the truth values look like? Are they cut out of U, or is U built up from them?

**B. The rules.** Write them out: every premise, every side condition with its decision procedure, the terms formed, and the cells that state the laws. They must meet these conditions.
- No definitional equality. In particular El ⌜A⌝ is related to A by a cell of type ≡. If this makes some use of a universe impossible or unreasonable, say which.
- Finitely many rules or rule schemes. A side condition is a decidable condition on syntax. It does not refer to derivability or to truth in a model.
- Closure of U under the operations of 𝕋 should be one principle and not a list with a clause for each operation. The first and last structures of a signature are the operations, so we expect one clause for each kind of signature, and a clause for families. Say what closure means when an operation is not functorial (O4).
- Say what your rules add to the hypothesis Γ_U of §4.3, and why a rule is needed for it.
- Size levels: how many universes, how they are related, and whether level variables are needed. A single U with no code for itself is an acceptable start if the extension to a hierarchy is clear.

**C. Metatheory.**
1. *Soundness* in 𝒦, with the assumption on cardinals that is used.
2. *Compatibility* with (nat), (eqv), descent and full images. For O1, prove that no contradiction of that kind is left.
3. *Decidability* of checking, and uniqueness of types.
4. *Canonicity:* the statement for 𝕋 in §2 should remain true. Say also what closed points of U look like. For homotopy type theory with a univalent universe, canonicity up to a path is proved in [B]. We expect a proof by gluing. If you cannot complete it, reduce it to precise statements.
5. *Strength:* which closure conditions can be had without going beyond 𝕋, and what does each further one cost?

**D. What follows.** Derive T1–T12 from the rules, or say which fail and why. For routine ones an outline is enough. T4, T7, T8 and T9 are the ones we would use first, so please treat them in detail. For T7, compute the homs of the category of monoids.

**E. The lax side in detail.** This part supports the comparison in A.1. By O3, the oriented category of ω-categories, functors and all lax transformations is not an object of 𝕋.
1. Can it be described in 𝕋 by data over Core(U), as a category enriched in (Cat_ω, ⊗) with homs Fun^lax(El a, El b), together with a universal property that determines it?
2. Is there a natural extension of 𝕋 whose objects are oriented categories, in which it is an object 𝕌 that classifies the appropriate fibrations of oriented categories? [GH2, §5] and [GH3] have a universal fibration and a Grothendieck construction of this kind. How are U and 𝕌 related? Say which rules of 𝕋 change, which free structure replaces the one that decides coherence, and whether an oriented category of small oriented categories is again an object, or whether the same problem returns one level up.
3. If neither is possible, what exactly is lost? Give a theorem about lax transformations that can be stated in 𝒦 and is out of reach with U alone.

**F. Economy.** We prefer few assumptions, each with a reason, to many. That a statement is true and not derivable is not enough to assume it.
1. With a universe, which assumptions of 𝕋 become theorems? The first candidate is descent, for small families (T11). For a gluing by an equivalence this is the usual argument. For the cylinder A ⊗ I one needs the lax form of T1 with a parameter A. Does it follow from (dua), which speaks of points only? Other candidates are the full image, by way of Yoneda, and the rule on cubes.
2. Conversely, is a univalent U derivable from a closed family by descent, as in §4.3? Then descent and a closed family give what U gives. Compare the two bases, and say which is smaller and which explains more.
3. For each rule you keep, name a result among T1–T12 that fails without it, with a model if you have one.

**If the answer is negative,** state exactly which class of rules is excluded and which requirement is responsible: no definitional equality, (nat), decidability, finiteness, or that objects are ω-categories. Then say which requirement you would give up, and give the notion that results.

**Partial answers.** We would rather have the right notion with some proofs open than a complete treatment of a special case. State each open step precisely. *Fallback, only if the general question is out of reach:* the same questions for a universe of small groupoids, which classifies the families with groupoid fibres over an arbitrary X and gives T4 for (∞,1)-categories, T9 and T10. Say then what stands in the way of the general case.

**What gave me pause** The cells between our maps are lax transformations, and those can't be the 2-cells of any object in our kernel. So a universe that is an object has pseudo transformations inside it. Lax ones still appear, but only as cells between maps into it. The world our theory describes, with functors and all lax transformations, is a different kind of structure, called an oriented category.

It's possible that the right universe is that oriented one, and that ours is only its shadow. The draft does ask this, but in a late section, as a side question. Since we default to lax over pseudo, it should be part of the main question: should the universe be an object of the theory at all, or should the theory's objects be widened so that the lax one fits?

## Appendix A. The classifier of a given family

This is the construction behind Theorem C, for a groupoid K and a map F → K. It is an argument on paper. If you use it, please check it.

*Stages.* Define objects X_n with families E_n → X_n, and T_n → K × X_n to be thought of as T_n(k, x) = Fun(F_k, E_n(x)). Start with X₀ = K, E₀ = F and T₀(k, k′) = Fun(F_k, F_{k′}). To form X_{n+1}, add to X_n a new copy of K, with inclusion j, and an arrow g_t : j(k) → x for each t in T_n(k, x). As t varies this is one directed cell out of T_n. So X_{n+1} is the lax pushout of K ← T_n → X_n. Then invert the 2-cells of g at the cocartesian lifts of T_n, so that g_{u_! t} ≡ g_t ; u for an arrow u of X_n. By descent, a family over X_{n+1} is a family P over K, a family Q over X_n, and a map T_n ×_K P → Q over X_n that preserves transport in T_n and Q. For E_{n+1} take P = F, Q = E_n and evaluation. For T_{n+1} take composition. By induction T_n(k, x) ≃ Fun(F_k, E_n(x)) at every stage.

*Limit.* Let X_∞ be the sequential colimit. It contains, for each k, arrows from the new copy j(k) to the old one, given by the identity of F_k. Let B be X_∞ with these inverted. The families descend to El and T over B.

*Homs.* The family T(k, –) over B is freely generated by the identity of F_k over the point j(k). So Hom_B(j k, y) ≃ T(k, y) ≃ Fun(F_k, El_y).

*Classification.* Let E → X be a family whose fibres are merely equivalent to some F_k. Let Cl be the object of triples of a point x of X, a point y of B and an equivalence E_x ≃ El_y. The projection Cl → X is fully faithful, by the computation of homs, and every object is in its image. So it is an equivalence, and X ≃ Cl → B is the classifying map.

Uses: first and last structures, descent for pushouts and cylinders, full images, and the detection of equivalences on cells. No size assumption is used, since F is given.

## References

- [AGH] F. Abellán, A. Gagna, R. Haugseng, *Straightening for lax transformations and adjunctions of (∞,2)-categories*, arXiv:2404.03971.
- [AM] F. Abellán, L. Martini, *(∞,2)-topoi and descent*, arXiv:2410.02014.
- [B] R. Bocquet, *Strict Rezk completions of models of HoTT and homotopy canonicity*, arXiv:2311.05849.
- [C] T. Campion, *The Gray tensor product of (∞,n)-categories*, arXiv:2311.00205.
- [CRS] E. Cavallo, E. Riehl, C. Sattler, *Directed univalence for simplicial objects in an ∞-topos*, arXiv:2607.02420.
- [FM] E. Finster, S. Mimram, *A type-theoretical definition of weak ω-categories*, arXiv:1706.02866.
- [G] Z. Goldthorpe, *Homotopy theories of (∞,∞)-categories as universal fixed points with respect to enrichment*, arXiv:2307.00442.
- [GH1] D. Gepner, H. Heine, *Oriented category theory*, arXiv:2510.10504.
- [GH2] D. Gepner, H. Heine, *Fibrations in oriented category theory*, arXiv:2607.18418.
- [GH3] D. Gepner, H. Heine, *Colimits in oriented category theory*, arXiv:2608.02592.
- [GWB1] D. Gratzer, J. Weinberger, U. Buchholtz, *Directed univalence in simplicial homotopy type theory*, arXiv:2407.09146.
- [GWB2] D. Gratzer, J. Weinberger, U. Buchholtz, *The ∞-category of ∞-categories in simplicial type theory*, arXiv:2602.02218.
- [L1] F. Loubaton, *Categorical theory of (∞,ω)-categories*, arXiv:2406.05425.
- [L2] F. Loubaton, *Theory and models of (∞,ω)-categories*, arXiv:2307.11931.
- [LOPS] D. Licata, I. Orton, A. Pitts, B. Spitters, *Internal universes in models of homotopy type theory*, arXiv:1801.07664.
- [MRR] L. Moser, N. Rasekh, M. Rovelli, *An (∞,n)-categorical straightening-unstraightening construction*, arXiv:2307.07259.
- [N] J. Nuiten, *On straightening for Segal spaces*, arXiv:2108.11431.
- [ORW] V. Ozornova, M. Rovelli, T. Walde, *Cores and localizations of (∞,∞)-categories*, arXiv:2603.11005.
- [R] E. Rijke, *The join construction*, arXiv:1701.07538.
- [SW] C. Sattler, D. Wärn, *A synthetic construction of universal cocartesian fibrations*, arXiv:2603.28688.
