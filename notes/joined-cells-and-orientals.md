# Parallel cells of the free ω-equivalence, and the orientals as one family

*2026-12-23, ledger S125, items C and F. "List wanted results from the literature". By hand, argument level. **Read** (`reviews/joined-cells-and-orientals-reading-2026-12-23.md`): §1 holds; §§2, 4, 4a and 4b hold; in Theorem 5 step 3, uniqueness was shown only for chains c of length ≤ 1 (J-4 there). **Step 3 has a new proof since, Lemma 5a, read** (`reviews/lemma-5a-unital-cones-reading-2026-12-23.md`): it holds, so Theorem 6 holds for all n. These are the two statements that `literature-rows-written-out.md` §7 left open. Notation is as there: E is the free ω-equivalence, F the functor of its Theorem 1.*

## 0. Outcome

1. **Any two parallel cells of E are merely joined by a cell** (Theorem 1). No new rule. In the reference model this is known: V. Ozornova, M. Rovelli, T. Walde, [*Cores and localizations of (∞, ∞)-categories*](https://arxiv.org/abs/2603.11005), Corollary 5.39 with Definition 5.12 and Lemma 5.13, for the same cell complex. The stages in Lemma 2 are theirs (Lemma 5.38). Their proof that this gives fillers uses n-surjective maps. Lemma 3 replaces that by the classifier of `directed-classifier.md`.
2. **E is still not a point,** and this cannot be improved: in the same paper E is not coinductively complete (Corollary 5.40). So "joined by a cell" and "identified" really differ for E.
3. **The orientals are one family, for all n at once,** as a first signature with two entries over the category of finite ordinals and injections (Theorem 4). It uses no list of boundaries: each oriental is the cone on the one before.
4. **Degeneracies come from a condition,** that the top cells at chains with an identity are invertible (Theorem 5). So the orientals are a family over all of Δ, and **there is one object R(A, K) whose maps into any ω-category B are the normalised lax functors with directed associativity** (Theorem 6). The step to read most carefully is Lemma 5a.
5. **Directed units** are covered by the same construction for a larger nerve (§4a), and **the homs of the classifier ⟦A, K⟧ₗ are the categories of chains** (§4b).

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
4. ⟦D¹⟧ = ⊤ ⋆ ⊤. For strict ω-categories the orientals are the iterated cones on the empty one (D. Ara, Y. Lafont, F. Métayer, [*Orientals as free algebras*](https://arxiv.org/abs/2209.08022), and the references there), with the same generating cells, one for each non-empty subset. *The cone here is the join with a point* (J-2): both have the cells 1, X_k and X_{k−1}, and the boundary of the cone on x is the cone on the boundary of x, and x, up to the signs that say which side is lax. ∎

*Top cells.* The top cell x_k : D_k → O(k+1) is given by recursion on k: x_{k+1} is t on x_k, read as a (k+1)-cell by Lemma 3 of `literature-rows-written-out.md`.

*Sides.* With I ⊗ X in place of X ⊗ I one gets the orientals for the other direction. So one gives the lax and the other the oplax form.

**No degeneracies, no conditions.** Over the category Δ of all monotone maps t has to satisfy t(o) ≡ 1 and a law for t(t(x)), and then all their coherences. This is the notion of an expansion in the paper just cited, and it is what made "for all n at once" look hard. Over J no such law is needed, because o and t are used once for each new first element.

## 3. Degeneracies as a condition

Let C be a simplicial groupoid, given as a family over Δ of the kind ∫C → Δ, contravariant. Write C_k for the groupoid over [k], and s_i : C_{k−1} → C_k.

> **Definition.** R′(C) is the object ∫C ×_Δ O over the injections between non-empty ordinals, with its transport arrows inverted. So it is glued from one oriental O(k+1) for each c in C_k, along the faces. **R(C)** is R′(C) with the top cell of the oriental at c inverted for each c in the image of some s_i.

Both are first structures. A map R(C) → B is a map O(k+1) → B for each chain c, compatible with all faces, such that the top cell is invertible at every degenerate c.

R keeps colimits in C, because C ↦ C_k does for each k, and the pushouts and localisations in the definition do. Write Rⁿ for R of the simplicial set Δⁿ, and N(P) for the nerve of a finite ordinal P, so that Rⁿ = R(N([n])).

> **Theorem 5.** R⁻¹ ≃ ∅ and Rⁿ ≃ ⊤ ⋆ Rⁿ⁻¹. So Rⁿ ≃ O(n+1), and n ↦ Rⁿ is a family over Δ whose restriction to injections is O.

**Unital cones.** Let X be an object. A *cone structure* on Z under X is a map X → Z, a point o of Z and a cell t : Z ⊗ I → Z from the constant map o to 1_Z. So t gives an arrow t_z : o → z for each z, lax natural in z. In particular t_o : o → o, and at the arrow t_z naturality gives a 2-cell between (t_o then t_z) and t_z. Together these are one cell Θ, with z in Z as a parameter. To say this exactly, let o ↓ Z → Z be the slice, a fibration, and read t as a map s : Z → o ↓ Z, z ↦ t_z, over Z. Then s applied to the cell t is an arrow

    σ_z : s(o) → s(z)     over t_z,        σ_z ≡ (λ_z then Θ_z),

where λ_z is the lift of t_z at s(o), and Θ_z is an arrow of the fibre at z from (t_o then t_z) to t_z. All of this is lax natural in z. Call the structure *unital* if t_o and Θ are invertible. This is a property.

> **Lemma 5a.** The first unital cone structure under X is ⊤ ⋆ X, with t given by the connection.

*Proof.*
1. *Θ is trivial.* Let (Z, o, t) be unital.
   - At z = o the cell Θ_o is (t_o then t_o) ≡ t_o. As t_o is invertible, this is the same as a cell t_o ≡ 1, and in terms of it Θ_o is the identity. So take t_o to be 1, with Θ_o trivial.
   - Now Θ is a cell of type ≡ from s to s, over Z: both ends are z ↦ t_z. A cell of type ≡ between two maps can be composed with any cell between maps into their source. Compose Θ with t : const o ⇒ 1_Z. The square says (Θ_o then σ_z) ≡ (σ_z then Θ_z), so σ_z ≡ (σ_z then Θ_z).
   - Put in σ_z ≡ (λ_z then Θ_z). This gives (λ_z then Θ_z) ≡ (λ_z then Θ_z then Θ_z). λ_z is a lift, so Θ_z ≡ (Θ_z then Θ_z), and Θ_z is invertible. So **Θ ≡ 1**, naturally in z.
2. *The standard structure.* ⊤ ⋆ X has the apex as o, and t is (x, r, s) ↦ (x, r ∧ s) on the cylinder and constant on the apex. The unit laws of ∧ give the ends. Here t_o is 1, and σ is the lift: the square r ∧ s is the lift of t_x at 1_o. So Θ ≡ 1, and the structure is unital.
3. *It is the first one.* Let (Z, o, t) be the first unital structure under X. Recursion gives a morphism ρ : Z → ⊤ ⋆ X. In the other direction let i : ⊤ ⋆ X → Z be o on the apex and t on X ⊗ I. Then ρ ∘ i ≡ 1, since ρ is a morphism.
   - *i is a morphism.* Two cells (⊤ ⋆ X) ⊗ I → Z have to agree: t ∘ (i ⊗ I), and i after the t of 2. At the apex both are 1, by the choice in 1. On X ⊗ I, read in o ↓ Z, the first is x ↦ σ_x and the second is x ↦ λ_x, the lift of t_x at 1_o. They agree by Θ ≡ 1, and at the apex end by Θ_o ≡ 1.
   - So i ∘ ρ is an endomorphism of the first structure, and i ∘ ρ ≡ 1. ∎

*Why this has no problem with whiskers.* The words 00c for all c at once are one cell Θ, natural in all of Z, and the words 000c are its naturality at the arrows t_z, which it has already. So no composite of cells of varying dimension is written.

*Proof of Theorem 5.* The chains of [n] = {0} ∪ P are the words 0ʲc, with j ≥ 0 and c a chain of P, not both empty.
1. *Without the condition.* A chain of {0} ∪ P is a chain of P, or 0w for a word w, possibly empty, in {0} ∪ P. The faces of 0w are w and the words 0w′ for faces w′ of w (0 itself, if w is one letter). By Theorem 4 the oriental at 0w is the cone on the one at w. So Z′ := R′(N([n])) is glued from X′ := R′(N(P)) and the cone on Z′ itself, whose base goes to Z′ by the identity. In other words, Z′ is the first cone structure under X′.
2. *The condition.* The degenerate chains are those of P, the words 0c with c degenerate in P, and all words 00w, with w possibly empty.
   - Inverting the first ones replaces X′ by X := R(N(P)) = Rⁿ⁻¹.
   - The cell at 0c is the cell t at the cell of c. It is invertible as soon as the cell of c is: t is natural, its values paste along composites and are identities at identities, so the values at a cell and at its inverse are inverse to each other, up to the values at the witnesses, and (cells) finishes this (J-3). So the second ones follow.
   - The cell at 00 is t_o. The cell at 00w is, up to t_o, the value of Θ at the top cell of w. By 1 the orientals at all w generate Z′. So these cells are invertible iff t_o and Θ are, by (cells).
3. So Rⁿ is the first unital cone structure under Rⁿ⁻¹, and by Lemma 5a it is ⊤ ⋆ Rⁿ⁻¹. For n = 0, X = ∅ and R⁰ ≃ ⊤.

Rⁿ is functorial in [n] by definition, and on injections it is the functoriality of O, by Theorem 4. ∎

*Example, n = 0.* The words are 0, 00, 000, …. The data are a point u, an invertible arrow m : u → u, an invertible 2-cell between (m then m) and m, and so on. The first two cells say (m, m ≡ 1), which is contractible, and Θ ≡ 1 takes care of the others. So R⁰ ≃ ⊤, as it should be. This is the unit of a monad in normalised form.

*In the literature* the fact behind Lemma 5a is that units are a property: in a semi-simplicial object it is enough to ask that the cells at would-be degenerate simplices are invertible (Y. Harpaz, [*Quasi-unital ∞-categories*](https://arxiv.org/abs/1210.0212), for Segal spaces).

## 4. Lax functors for all n at once

Let A be a category, K a groupoid and K → A a map, as in `literature-rows-written-out.md` §3. The groupoids C_k of chains with objects in K form a simplicial groupoid N(A, K): over Δ take the family of the ordinals [n] and the function object of maps from its fibres to A, with a lift of the objects to K. Put **R(A, K) := R(N(A, K))**.

> **Theorem 6.** For every object B, maps R(A, K) → B are the families of maps O(k+1) → B, one for each chain of k arrows of (A, K), that are compatible with all faces **and all degeneracies**. So R(A, K) classifies the normalised lax functors with directed associativity from (A, K) to B, for targets B of every dimension.

*Proof.* A simplicial groupoid is the colimit of the simplices over its elements: C_k is the colimit over (n, c) in ∫C of the sets Δ([k], [n]), by the Yoneda lemma, for each k. R keeps colimits, so R(C) is the colimit of Rⁿ over (n, c) in ∫C, and this is the pullback of the family n ↦ Rⁿ to ∫C with its transport arrows inverted. A map out of it is a map Rⁿ ≃ O(n+1) → B for each c in C_n, compatible with the transport along all arrows of Δ, by Theorem 5. ∎

*Compared with what was there.*
- *Finite categories with finitely many chains* (chapter 9, §9.8): the degenerate chains add nothing, so R(A, K) is ⟦A^lax⟧ for K the set of objects. This uses that a face of a non-degenerate chain is non-degenerate, which holds here: if f then g is 1 and neither is an identity, then f, g, f, g, … are chains of every length.
- *Proposition 5a.* For an n-category B, the entries x_{k,S} say that the cell at a chain with identities at the places S is the degenerate one, coherently in S. This is a map that is compatible with degeneracies. So 5a is the finite presentation of the same thing for bounded dimension.
- *2-categories.* For 2-categories B this is Bénabou's notion, by 5a and Theorem 5 of that note, up to normalising the unit cells e: a lax functor whose e is not invertible is not normalised, so R(A, K) covers only the normalised ones. For the others see §4a.

## 4a. Directed units

A lax functor in Bénabou's sense has a unit cell e : 1 → m(1_x) that need not be invertible. It is a normalised lax functor out of a larger source, in which every object has a second, new identity with a 2-cell from it to the old one. Only the nerve of that source is needed, and it can be written down.

> **Definition.** N_u(A, K) is the simplicial groupoid whose k-simplices are a chain of k arrows of (A, K) with a set U of intervals [i, j], 0 ≤ i < j ≤ k, such that
> - with an interval, U contains all intervals inside it;
> - the chain consists of identities along every interval of U.
>
> The structure map of φ : [k′] → [k] composes the chain, and [i, j] lies in the new U if φ(i) = φ(j) or if [φ(i), φ(j)] lies in U.

An interval in U is an arrow that has been replaced by the new identity. There are finitely many U for each k, and the conditions are decidable, so this is a finite sum of pullbacks of the groupoids C_j. Both conditions are kept by the structure maps, and these compose.

> **Theorem 7.** Put R_u(A, K) := R(N_u(A, K)). For a 2-category B and a set K, maps R_u(A, K) → B are the lax functors in the sense of Bénabou, with directed units. For B of any dimension R_u(A, K) is the classifier of lax functors with directed associativity and directed units, taken as a definition.

*Proof for 2-categories.* The cells of N_u that are not degenerate, up to dimension 3:
- *Dimension 1.* The arrows f, with U empty. The arrow with U = {[0,1]} is degenerate, so it is 1.
- *Dimension 2.* For U empty the cell is c(f, g). For U = {[0,1], [1,2]} without [0,2] it is a cell from 1 then 1 to m(1_x), which is e. If U is one short interval the simplex is degenerate.
- *Dimension 3.* For U empty it is the associativity law. For the chain (1_x, 1_x, g) with U = {[0,1], [1,2]} the four faces are e, c(1_x, g) and two degenerate ones. It says that (e with m(g)) then c(1_x, g) ≡ 1, the left unit law. The mirror image is the right one.
- *The rest.* The other simplices of dimension 3 give nothing new. For example (1_x, 1_x, 1_x) with all three short intervals gives e ≡ e. In general N_u is the nerve of the strict 2-category described above, so a map is a normalised lax functor out of that 2-category. Its values on the new identities and on the 2-cells between them and the old ones are 1 and e, and its laws are those of a lax functor out of A. ∎

For A = K = ⊤, R_u is the free object on a monad with directed coherence.

## 4b. The homs of the classifier for coherent associativity

This is about ⟦A, K⟧ₗ of `literature-rows-written-out.md` §3, a 2-category, for A a category and K a 1-truncated groupoid.

> **Definition.** Ch(x, y) is the category of chains from x to y. An object is a chain w of k ≥ 0 arrows of (A, K) from x to y. An arrow w → w′ is a monotone map φ : [k′] → [k] that keeps both ends, such that w′ is w composed along φ. So arrows compose neighbours and put in identities.

It is the part of the family ∫N(A, K) over the maps of Δ that keep both ends, with the direction reversed.

> **Theorem 8.** Hom(u x, u y) ≃ Ch(x, y) in ⟦A, K⟧ₗ.

*Proof.* Fix x.
1. *The family.* Let B be the object of `directed-classifier.md` for the family Ch(x, –) over K. Its homs are Fun(Ch(x, y), Ch(x, y′)), which are 1-categories, so B is a 2-category. It carries a structure of the signature: u(y) is the point of Ch(x, y), m(f) puts f at the end of a chain, c(f, g) composes the last two arrows, and e puts in an identity at the end. The laws hold, since both sides of each are the same monotone map. So there is a map ⟦A, K⟧ₗ → B. Pull back the universal family to T, with T(u y) ≃ Ch(x, y).
2. *T is free on the empty chain in T(u x).* Let G be a fibration over ⟦A, K⟧ₗ whose fibres are 1-categories, with a point z in G(u x). A map of fibrations T → G with value z on the empty chain has to send w = (f₁, …, f_k) to Φ(w) := m(f_k)·…·m(f₁)·z. On arrows: for a list v of q arrows with composite f let κ_v : m(v) → m(f) be e for q = 0, 1 for q = 1, and made from c for q ≥ 2. By the associativity and unit laws it does not depend on the way it is made, and κ of a list of lists is κ of the parts followed by κ of the composites. Let φ : w → w′ with w′ = (v′, f′). Then w splits in exactly one way as (w₁, w₂), with w₁ → v′ and with w₂ composing to f′. So Φ(φ) has to be κ_{w₂} at Φ(w₁), followed by m(f′) of Φ(w₁ → v′). This is a recursion on the length of w′. It is functorial by the property of κ, and it preserves the transport along m, c and e by definition. So it exists, and it is unique.
3. The representable family Hom(u x, –) has 1-categories as fibres and has the same property. So the two agree (Lemma 1 of `descent-and-what-it-gives.md` §2). ∎

*Consequences.*
- For A = K = ⊤ the hom is the opposite of the category of finite non-empty ordinals and maps that keep both ends, which is the category of all finite ordinals. So ⟦⊤, ⊤⟧ₗ is the free monad 2-category, as expected.
- For K = Core(A) this is the description of the lax functor classifier that the literature uses, with chains as the homs. So "coherent associativity" there is the usual notion.

## 5. What is used

| Step | Rules |
|---|---|
| Lemma 2 | first structures, sequential colimits, (eqv) |
| Lemma 3, step 1 | Proposition B′ for a groupoid of cells, so (effective) at ≡; (k-core) for n ≥ 2 and (core-grpd) for n = 1; (cells) |
| Lemma 3, step 2 | the directed classifier, so (effective)⁺ at → and at ≡, (img) |
| Theorem 4 | first structures, recursion over ℕ, the cell across ⊗ |
| Lemma 5a, Theorem 5 | the connection on I, lifts in the slice, naturality of cells of type ≡, (cells) |
| Theorem 6 | the Yoneda lemma for families, colimits fibre by fibre |
| Theorem 8 | the directed classifier, recursion on lists, encode–decode |

Nothing is added to the kernel.

## 6. Open items

| Item | Owner |
|---|---|
| A reading of Lemma 5a and the new proof of Theorem 5 | asked for, through the coordinator |
