# Parallel cells of the free ω-equivalence, and the orientals as one family

*2026-12-23, ledger S125, items C and F. "List wanted results from the literature". By hand, argument level, **unread**. These are the two statements that `literature-rows-written-out.md` §7 left open. Notation is as there: E is the free ω-equivalence, F the functor of its Theorem 1.*

## 0. Outcome

1. **Any two parallel cells of E are merely joined by a cell** (Theorem 1). No new rule. In the reference model this is known: V. Ozornova, M. Rovelli, T. Walde, [*Cores and localizations of (∞, ∞)-categories*](https://arxiv.org/abs/2603.11005), Corollary 5.39 with Definition 5.12 and Lemma 5.13, for the same cell complex. The stages in Lemma 2 are theirs (Lemma 5.38). Their proof that this gives fillers uses n-surjective maps. Lemma 3 replaces that by the classifier of `directed-classifier.md`.
2. **E is still not a point,** and this cannot be improved: in the same paper E is not coinductively complete (Corollary 5.40). So "joined by a cell" and "identified" really differ for E.
3. **The orientals are one family, for all n at once,** as a first signature with two entries over the category of finite ordinals and injections (Theorem 4). It uses no list of boundaries: each oriental is the cone on the one before.
4. **Degeneracies come from a condition,** that the top cells at chains with an identity are invertible (Theorem 5). So the orientals are a family over all of Δ, and **there is one object R(A, K) whose maps into any ω-category B are the normalised lax functors with directed associativity** (Theorem 6). The step to read most carefully is step 3 of Theorem 5.

## 1. Any two parallel cells of E are joined

**Words.** For n ≥ 0 an *n-category* is an object with the datum `grpd_{n+1}`: its cells above dimension n are invertible. L_n X is the first structure on X → Z with Z an n-category. L₀X is the groupoid |X|.

> **Theorem 1.** For every m ≥ 0 and every two parallel cells x, y of dimension m in E there is merely a cell x → y.

> **Lemma 2.** L_n E ≃ ⊤ for every n ≥ 0.

*Proof.* Let E⁽¹⁾ := ⟦D¹⟧ and E⁽ᵈ⁺¹⁾ := F(E⁽ᵈ⁾), with the map E⁽ᵈ⁾ → E⁽ᵈ⁺¹⁾ that is d on ⟦D¹⟧ and F of the map before after that.

1. *E is the colimit of the E⁽ᵈ⁾.* F(X) is glued from five fixed cells and two copies of X ⊗ I with collapsed ends, along the two points of X. So F keeps sequential colimits. The sequence interleaves with the F^k(two points), since ⟦D¹⟧ lies between the two points and F of them. So its colimit is the first structure for F (`recursive-families-and-sequential-colimits.md` §3).
2. *L_d E⁽ᵈ⁺¹⁾ ≃ ⊤ for d ≥ 0.* For d = 0, a map from ⟦D¹⟧ to a groupoid Y is a point of Y. For the step let Y be a d-category, d ≥ 1. A map F(X) → Y is a, b, d, g, h and two maps X → Hom_Y(a, a) and X → Hom_Y(b, b) with given ends. The homs of Y are (d−1)-categories. With X := E⁽ᵈ⁾ and L_{d−1}X ≃ ⊤ the two maps are constant. A constant map with ends (d then g) and 1 is a cell (d then g) ≡ 1, and the other is a cell (h then d) ≡ 1. So the data say that d is invertible. By (eqv) they are a point of Y.
3. *The colimit.* Let Y be an n-category. Then Y is a d-category for every d ≥ n. So for d ≥ n maps E⁽ᵈ⁺¹⁾ → Y are the points of Y, compatibly in d. Maps E → Y are the limit of these, which is the points of Y. ∎

The induction in 2 is on the locus of the d with L_d E⁽ᵈ⁺¹⁾ ≃ ⊤, so it is inside the kernel, for all d in ℕ at once.

> **Lemma 3.** Let n ≥ 1 and L_n X ≃ ⊤. Then L_{n−1} Hom_X(x, y) ≃ ⊤ for all x, y in X.

*Proof.* Fix x.
1. *Fibre by fibre.* Let T → X be x ↓ X → X localised at all its vertical cells of dimension ≥ n. It is a fibration with fibres T(y) ≃ L_{n−1} Hom_X(x, y), and maps of fibrations from T to a fibration G whose fibres are (n−1)-categories are maps from x ↓ X to G, so they are the points of G(x). For arrows this is Proposition B′ of `lost-results-still-wanted.md` §2.3. For cells of dimension k + 1 take the pushout of V_k × D_k ← V_k × D_{k+1} → x ↓ X, for V_k the groupoid of vertical cells of that dimension, and all k ≥ n − 1 at once over ℕ. The proof of B′ applies: V_k is a groupoid, so (V_k × D_{k+1}) ×_X (X ↓ c) is a product with D_{k+1}, and a transformation is invertible as soon as its components are, by (cells). Vertical cells are closed under transport. *One localisation is enough:* let L be a fibre after it. Its n-core L′ → L (rule (k-core)) is monic. The map from the fibre before to L lands in L′ on every cell, so it factors through L′, by Lemma G of `objects-from-homs.md`. Then L′ → L has a section, so it is an equivalence.
2. *T is constant.* Let B be the object of `directed-classifier.md` for the family T(y) over y in Core(X). Its homs are Fun(T(y), T(y′)). These are (n−1)-categories, since a cell into Fun(A, C) is a cell of C with a parameter in A, to which use_k applies. Every object of B is merely one of the T(y). So B is an n-category. By Theorem 2 there T is pulled back along a map X → B. This map factors through L_n X ≃ ⊤. So T ≃ T₀ × X over X.
3. *T is a point.* The point [1_x] of T₀ ≃ T(x) gives a map of fibrations s : X → T₀ × X ≃ T over X. The composite T → X → T is a map of fibrations that keeps [1_x]. So by 1 it is the identity. The composite X → T → X is the identity. So T ≃ X, and each fibre is ⊤. ∎

*Proof of Theorem 1.* Let S_m be the groupoid of parallel pairs of (m−1)-cells of E, with S₀ = ⊤, and H_σ the object of cells between the pair σ, with H = E over S₀. So a point of S_{m+1} is σ in S_m with two objects x, y of H_σ, and H_{σ,x,y} is Hom_{H_σ}(x, y). *Claim:* L_n H_σ ≃ ⊤ for all m, all σ in S_m and all n ≥ 0. For m = 0 it is Lemma 2. The step is Lemma 3 for n + 1, with σ as a parameter in a groupoid. For n = 0 the claim says |H_σ| ≃ ⊤. The truncation of H_σ to a proposition factors through |H_σ|, so H_σ is merely inhabited. ∎

The induction on m runs over the family of all S_m, so the theorem holds for all m in ℕ at once.

> **Corollary.** For any X: if L_n X ≃ ⊤ for every n, any two parallel cells of X are merely joined.

*What it does not say.* The filler is not chosen as a function of the pair. For chosen fillers one has to choose along a cell filtration of the source, one stage after another. That is a countable choice, which the kernel does not have. In the reference model it is available, and it gives that every arrow of E is itself an ω-equivalence (Lemma 5.19 of the paper). In the kernel this is known for the arrows built from d and its inverses and witnesses, by 3a to 3c.

*Why the first idea failed.* Contracting E to a point asks for one structure that joins everything at ≡. The proof here never does this. For each n it looks at E with the cells above n inverted, and there the witnesses of witnesses have become identities.

## 2. The orientals as a family over injections

**The base.** Let J be the category of finite ordinals n = {0 < … < n−1}, 0 included, and strictly increasing maps. It is made as Δ is in `directed-classifier.md` §0. Let s : J → J be n ↦ 1 + n, which adds a new first element, and let δ : n → 1 + n be the inclusion, natural in n.

**The signature.** One carrier O with the data of a fibration p : O → J, and

    o  :  J → O                over s            a map of fibrations on J:   (1+f)_! o(n) ≡ o(m)  for f : n → m
    t  :  o(p x) → δ_! x       over s(p x)       for x in O, a cell between two maps O → O,
                                                 with  (1+f)_! t(x) ≡ t(f_! x)

All entries end in O. So this is a first signature, with two entries besides transport.

**Cones.** ⊤ ⋆ X is X ⊗ I with X ⊗ {0} collapsed to a point o. So X is included at the end 1, and a map ⊤ ⋆ X → Y is a point y with a map X → y ↓ Y into the slice.

> **Theorem 4.** O(0) ≃ ∅ and O(1 + n) ≃ ⊤ ⋆ O(n), with δ_! the inclusion and (1+f)_! ≃ ⊤ ⋆ f_!. In particular O(1) ≃ ⊤, O(2) ≃ ⟦D¹⟧, and O(k+1) is Street's k-th oriental.

*Proof.*
1. An arrow of J into 1 + n either hits the first element, and then it is 1 + f for exactly one f, or it misses it, and then it is f then δ for exactly one f. No arrow goes from an ordinal 1 + n to 0.
2. Define P by recursion on ℕ with P(0) := ∅ and P(1 + n) := ⊤ ⋆ P(n) (Theorem 1 of `recursive-families-and-sequential-colimits.md`), and transport by the two cases of 1: ⊤ ⋆ f_!, and f_! followed by the inclusion. The composite of two arrows falls into the same cases, and ⋆ is functorial, so P is a fibration over J. As J has only identities as isomorphisms and is glued from its arrows 1 + f and δ in this way, this is again a recursion on n. The apex and the cylinder of the cone are o and t.
3. A map of structures P → W is unique and exists, by recursion on n: on P(0) there is nothing to give, and on ⊤ ⋆ P(n) it is o_W on the apex, t_W of the map on P(n) on the cylinder, and the map on P(n) followed by δ_! at the end. So P is the first structure.
4. ⟦D¹⟧ = ⊤ ⋆ ⊤. For strict ω-categories the orientals are the iterated cones on the empty one (D. Ara, Y. Lafont, F. Métayer, [*Orientals as free algebras*](https://arxiv.org/abs/2209.08022), and the references there), with the same generating cells, one for each non-empty subset. ∎

*Top cells.* The top cell x_k : D_k → O(k+1) is given by recursion on k: x_{k+1} is t on x_k, read as a (k+1)-cell by Lemma 3 of `literature-rows-written-out.md`.

*Sides.* With I ⊗ X in place of X ⊗ I one gets the orientals for the other direction. So one gives the lax and the other the oplax form.

**No degeneracies, no conditions.** Over the category Δ of all monotone maps t has to satisfy t(o) ≡ 1 and a law for t(t(x)), and then all their coherences. This is the notion of an expansion in the paper just cited, and it is what made "for all n at once" look hard. Over J no such law is needed, because o and t are used once for each new first element.

## 3. Degeneracies as a condition

Let C be a simplicial groupoid, given as a family over Δ of the kind ∫C → Δ, contravariant. Write C_k for the groupoid over [k], and s_i : C_{k−1} → C_k.

> **Definition.** R′(C) is the object ∫C ×_Δ O over the injections between non-empty ordinals, with its transport arrows inverted. So it is glued from one oriental O(k+1) for each c in C_k, along the faces. **R(C)** is R′(C) with the top cell of the oriental at c inverted for each c in the image of some s_i.

Both are first structures. A map R(C) → B is a map O(k+1) → B for each chain c, compatible with all faces, such that the top cell is invertible at every degenerate c.

R keeps colimits in C, because C ↦ C_k does for each k, and the pushouts and localisations in the definition do. Write Rⁿ for R of the simplicial set Δⁿ, and N(P) for the nerve of a finite ordinal P, so that Rⁿ = R(N([n])).

> **Theorem 5.** R⁻¹ ≃ ∅ and Rⁿ ≃ ⊤ ⋆ Rⁿ⁻¹. So Rⁿ ≃ O(n+1), and n ↦ Rⁿ is a family over Δ whose restriction to injections is O.

*Proof.* The chains of [n] = {0} ∪ P are the words 0ʲc, with j ≥ 0 and c a chain of P, possibly empty, but not both empty.
1. *j = 0* gives R(N(P)) ≃ Rⁿ⁻¹.
2. *j = 1.* The words 0 and 0c add the cone: the oriental at 0c is ⊤ ⋆ that of c, by Theorem 4, and its faces are c, the words 0c′ for c′ a face of c, and 0 for c of length one. If c is degenerate, 0c is so too, and inverting both top cells is inverting x and x ⊗ I. So 1 and 2 together give ⊤ ⋆ Rⁿ⁻¹.
3. *j ≥ 2 adds nothing.* Take the words in pairs (0²ⁱc, 0²ⁱ⁺¹c), for i ≥ 1, ordered by the length of c and then by i. Let Q be what has been built before the pair. The pair adds two invertible cells: φ, the top cell at 0²ⁱc, and ψ, the top cell at 0²ⁱ⁺¹c, which has 2i + 1 faces 0²ⁱc. All other faces are in Q. *Claim:* for every map Q → B the data (φ, ψ) are contractible.
   - *They exist.* The connection of I gives a map μ_X : ⊤ ⋆ ⊤ ⋆ X → ⊤ ⋆ X, (x, r, s) ↦ (x, r ∧ s), natural in X. The unit laws of ∧ say that μ_X is the identity on both faces that leave out one of the two apexes. Iterating it gives ⊤ ⋆ … ⊤ ⋆ X → ⊤ ⋆ X for every number j of apexes. So the words 0ʲc are filled by the cells of ⊤ ⋆ Rⁿ⁻¹, compatibly with the faces, and top cells at j ≥ 2 go to cells that the connection makes invertible. By the claim for the earlier pairs, the map Q → B is this one on the words with j ≥ 2.
   - *They are unique.* Fix the solution φ₀, ψ₀. Any other φ differs from it by an automorphism z of the degenerate cell. The faces 0²ⁱc occur in the boundary of ψ with alternating signs, i + 1 of them on one side and i on the other. All cells around them are identities up to ≡, by the earlier pairs. So a ψ is an identification z^{i+1} ≡ z^i, relative to ψ₀. As z is invertible, that is an identification z ≡ 1. The pairs (z, z ≡ 1) are contractible.

   So maps out of what is built with the pair are the maps out of Q, and the pair adds nothing.

The colimit over all pairs is ⊤ ⋆ Rⁿ⁻¹. Rⁿ is functorial in [n] by definition, and on injections it is the functoriality of O by 1 and 2. ∎

*Example, n = 0.* The words are 0, 00, 000, …. The data are a point u, an invertible arrow m : u → u, an invertible 2-cell between (m then m) and m, and so on. The first pair says (m, m ≡ 1), which is contractible. So R⁰ ≃ ⊤, as it should be. This is the unit of a monad in normalised form.

*In the literature* the fact behind step 3 is that units are a property: in a semi-simplicial object it is enough to ask that the cells at would-be degenerate simplices are invertible (Y. Harpaz, [*Quasi-unital ∞-categories*](https://arxiv.org/abs/1210.0212), for Segal spaces).

## 4. Lax functors for all n at once

Let A be a category, K a groupoid and K → A a map, as in `literature-rows-written-out.md` §3. The groupoids C_k of chains with objects in K form a simplicial groupoid N(A, K): over Δ take the family of the ordinals [n] and the function object of maps from its fibres to A, with a lift of the objects to K. Put **R(A, K) := R(N(A, K))**.

> **Theorem 6.** For every object B, maps R(A, K) → B are the families of maps O(k+1) → B, one for each chain of k arrows of (A, K), that are compatible with all faces **and all degeneracies**. So R(A, K) classifies the normalised lax functors with directed associativity from (A, K) to B, for targets B of every dimension.

*Proof.* A simplicial groupoid is the colimit of the simplices over its elements: C_k is the colimit over (n, c) in ∫C of the sets Δ([k], [n]), by the Yoneda lemma, for each k. R keeps colimits, so R(C) is the colimit of Rⁿ over (n, c) in ∫C, and this is the pullback of the family n ↦ Rⁿ to ∫C with its transport arrows inverted. A map out of it is a map Rⁿ ≃ O(n+1) → B for each c in C_n, compatible with the transport along all arrows of Δ, by Theorem 5. ∎

*Compared with what was there.*
- *Finite categories with finitely many chains* (chapter 9, §9.8): the degenerate chains add nothing, so R(A, K) is ⟦A^lax⟧ for K the set of objects.
- *Proposition 5a.* For an n-category B, the entries x_{k,S} say that the cell at a chain with identities at the places S is the degenerate one, coherently in S. This is a map that is compatible with degeneracies. So 5a is the finite presentation of the same thing for bounded dimension.
- *2-categories.* For 2-categories B this is Bénabou's notion, by 5a and Theorem 5 of that note, up to normalising the unit cells e: a lax functor whose e is not invertible is not normalised, so R(A, K) covers only the normalised ones.

**General units.** For lax functors with a directed unit cell e : 1 → m(1), use Δ in place of chains: a lax functor out of ⊤ is then a monad with its unit. For targets of all dimensions with directed coherence this needs a cell for each pair of a chain and a set of units to be put in, and I have not written it. With coherent associativity and units, ⟦A, K⟧ₗ has them.

## 5. What is used

| Step | Rules |
|---|---|
| Lemma 2 | first structures, sequential colimits, (eqv) |
| Lemma 3, step 1 | Proposition B′ for a groupoid of cells, so (effective) at ≡; (k-core), (cells) |
| Lemma 3, step 2 | the directed classifier, so (effective)⁺ at → and at ≡, (img) |
| Theorem 4 | first structures, recursion over ℕ, the cell across ⊗ |
| Theorem 5 | the connection on I, invertible cells |
| Theorem 6 | the Yoneda lemma for families, colimits fibre by fibre |

Nothing is added to the kernel.

## 6. Open items

| Item | Owner |
|---|---|
| A reading of §§1 to 4, above all Lemma 3 and step 3 of Theorem 5 | asked for, through the coordinator |
| Directed units for targets of all dimensions (§4, *General units*) | "List wanted results from the literature" |
| The homs of ⟦A, K⟧ₗ are the categories of chains (from `literature-rows-written-out.md` §7) | "List wanted results from the literature" |
