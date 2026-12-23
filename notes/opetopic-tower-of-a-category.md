# The opetopic tower of a category as one object over ℕ

*2026-12-23, ledger S125-H3, point T-1 of [`free-operads-and-slices.md`](free-operads-and-slices.md) §6. Thread "Check the strict inner interchange proof". Argument level, by hand, **read** (`reviews/opetopic-tower-of-a-category-check-2026-12-23.md`): it holds, with T-1 to T-3 there written in. F(P), Φ, Ψ, D and Theorems 1, 2 and R are those of that note. Theorems B and E are those of [`objects-from-homs.md`](objects-from-homs.md) and [`segal-families-by-modules.md`](segal-families-by-modules.md). No new rule.*

## 0. Outcome

> **Theorem 1.** Let C be a category with objects X₀ → Core(C). There are families 𝕄 and 𝕏 over ℕ, and algebras 𝔸 over them, with 𝕄₀ = Id, 𝕏₀ = X₀, 𝕄_{n+1} ≃ 𝕄_n/𝕏_n and 𝔸_{n+1} ≃ Φ(𝔸_n) for a variable n, where 𝔸₀ is C as an operad on X₀. So Theorem 9 of `free-operads-and-slices.md` holds for categories with k a variable.

*The difficulty* was a recursion whose values are operads. *The idea:* the operad 𝔸_{n+1} is made from trees of operations of 𝔸_n. Which trees occur does not depend on C. So the nerve of 𝔸_n is the nerve of C pulled back along a map ℓ_n between fixed categories of finite trees. The recursion is then only for finite combinatorial data, which can be coded by numbers.

## 1. Operads as families over trees

For a finite tree T with set of edges E(T) and set of vertices V(T), let F(T) be the free operad on the colours E(T) with one operation for each vertex. Let Ω be the category with the finite trees as objects and the maps of operads F(T) → F(T′) as arrows: the category of fibres of the family F(T) over the groupoid of trees (compare §5 of `free-operads-and-slices.md`). Its homs are sets. η is the tree with one edge and no vertex. A corolla has one vertex.

For an operad N on X₀ the **nerve** N_d(N) is the family over Ω, contravariant, with N_d(N)(T) the groupoid of maps F(T) → N, *with a lift of the colours to X₀*. By Theorem 1 there it is the groupoid of the decorations of the edges in X₀ and of the vertices in N. So it is a **Segal family**: its value at T is the limit of its values at the vertices and edges of T.

> **Lemma 2.** N ↦ N_d(N) is an equivalence between operads on X₀ and Segal families over Ω with X₀ at η.

*Proof.* Let Y be a Segal family over Ω.
1. *The operad.* A chain in Fin\_\* with k arrows is a finite set of trees with levels, and the maps of Δ, with restriction, act on these by maps of Ω: inner faces contract the edges of a level, outer faces cut off a level, degeneracies insert unary vertices, and edges that are sent to the base point are dropped with what is above them. So the product of the Y(T) over the trees of a chain, with its tuples of colours, is a Segal family of groupoids over Δ. As in the proof of Theorem 2 there (the construction Ψ), Theorem B makes it an operad Ψ′(Y) on X₀.
2. *Ψ′(N_d(N)) ≃ N,* since the family of step 1 is then the nerve of the category N^⊗, with these objects.
3. *Y ≃ N_d(Ψ′(Y)).* Let y be in Y(T). A chain in F(T)^⊗ is a set of trees L with levels, each with a map L → T in Ω. Restrict y along these maps. This is a map from the nerve of F(T)^⊗ to the Segal family of step 1, over Δ. By Theorem E it is a map F(T) → Ψ′(Y). It is natural in T. For η and for corollas it is an equivalence, by step 1, and both sides are Segal. ∎

## 2. The operad of operations

For an operad N on X₀ let **N⁺ := N/X₀**, the slice with M = N and with X₀ as given colours. Its colours are the operations of N, with their ends in X₀. Its operations are the trees of operations of N, with inputs the vertices and with output the composite.

*N⁺ is functorial.* Let b : N → N′ lie over a map X₀ → X₀′. For a finite family P of operations of N there is the family bP in N′. Maps F(bP) → N″ over N′ are the maps F(P) → b\*N″ over N, by Theorem 1 there. So by Theorem R, F(P) ↦ F(bP) is a functor, and it uses each operation as often as before. It gives b⁺ : N⁺ → N′⁺.

> **Lemma 3.** Let N be an operad on X₀ over M, and M_X the operad M with X₀ as given colours.
> 1. M/X₀ = (M_X)⁺.
> 2. The total category of the algebra Φ(N) over M/X₀ is N⁺.

*Proof.*
1. This is the definition.
2. An object of the total category is a family f̂_J with a map F(f̂_J) → N over M. That is the same as a family of operations n_J of N. An arrow is a map of the free operads over N, which uses each generator at most once. That is the definition of N⁺. ∎

## 3. Operations of N⁺ from trees

Com is the operad Fin\_\*, on one colour. The colours of Com⁺ are the corollas, and its operations are the finite trees, with inputs the vertices. A map κ : F(S) → Com⁺ is therefore a tree S in which each vertex v has a tree T_v, whose vertices are the inputs of v, and whose composite corolla is the one at the output of v. Substituting all of them gives one tree t(S, κ).

> **Lemma 4.** t is a functor from the total category ∫N_d(Com⁺) to Ω. There is a map κ̂ : F(S) → F(t(S, κ))⁺, natural in (S, κ), over κ.

*Proof.* If S has the edge e only, t is the corolla at e. For a vertex w of S with a subtree S_w above it, t(S_w, κ) is the tree T_w with the t of the trees above substituted in its vertices. So t(S_e, κ), for an edge e and the part S_e of S above it, is a tree of the vertices at the leaves of S_e, with a map of Ω from the corolla of e, to the composite of all.
- *Definition of κ̂.* An edge e goes to the operation of F(t(S, κ)) that the corolla of e becomes in t(S, κ), that is, to a subtree of t(S, κ). At a vertex w it goes to the tree T_w, of the subtrees of its inputs.
- *On arrows.* Let S′ → S be a map of Ω, with κ′ the restriction. Each edge of S′ goes to an edge of S. Let r be the image of the root of S′. Then t(S′, κ′) has as vertices the leaves of S′. Send each to the subtree of t(S, κ) that belongs to its image. By κ̂ these subtrees are composable in the way of t(S′, κ′). So this is a map F(t(S′, κ′)) → F(t(S, κ)), by Theorem 1 there. It is the only one with κ̂ ∘ (S′ → S) ≡ (–)⁺ ∘ κ̂′, as κ̂′ sends the leaves of S′ to the generators.
- *Existence, by generators (reading T-1).* Every map of Ω is a composite of isomorphisms, degeneracies, inner and outer faces (Moerdijk–Weiss). For these the subtrees are composable in the way of t(S′, κ′), as in the examples below. By the uniqueness, composites of generators give composites, so the map exists for every arrow.
- *Coherence.* All homs here are sets, and a map out of F(T) is given by its values at the generators. By the uniqueness, composites go to composites, and that is all that is needed for a functor between categories whose homs are sets. ∎

*Examples.* An inner face of S leaves t unchanged. Cutting off a vertex at the leaves of S replaces a subtree of t by a corolla, so t(S′) → t(S) is an inner face. Cutting off the root of S leaves a subtree of t. A vertex of S without inputs has T_v = η, and its output is the unary corolla, so the map of the corresponding corolla to η is a degeneracy.

> **Proposition 5.** For every operad N on X₀,
> ```
> ∫N_d(N⁺)  ≃  ∫N_d(Com⁺) ×_Ω ∫N_d(N),      along t, over Ω by S.
> ```

*Proof.* A point of the right side over S is κ with b : F(t(S, κ)) → N. Send it to b⁺ ∘ κ̂ : F(S) → N⁺. By Lemma 4 this is natural in (S, κ, b), so it is a map of families over Ω. It is over ∫N_d(Com⁺).
- *At η:* a corolla with an operation of N on both sides. *At a corolla S:* a tree with a decoration in N on both sides.
- *Segal.* The left side is Segal. For the right side, let S be glued from S₁ and S₂ along an edge e, which is a leaf of S₁. Then t(S) is t(S₁) with t(S₂) in place of the vertex v that belongs to e. A decoration of t(S) in N is a decoration of t(S₁) and one of t(S₂) such that the operation at v is the composite of t(S₂). That is the pullback of the values at S₁ and S₂ over the value at e.

So it is an equivalence. ∎

## 4. The fixed trees

Start with Id, the operad with one colour and the identity as only operation, and Id⁺ⁿ, the n-th iterate. Its colours are the opetopes of dimension n, and all its groupoids are sets, since the trees that occur have their inputs ordered: by the line for n = 1, and by the tree below for n ≥ 2. For each numeral n let W_n be ∫N_d(Id⁺ⁿ), a category with sets as homs. W₀ is Δ, the linear trees. By Proposition 5,
```
W_{n+1}  ≃  ∫N_d(Com⁺) ×_Ω W_n,        with the projection t_n : W_{n+1} → W_n.
```
*For a variable n (reading T-2)* this formula is the definition: W is defined by this recursion on codes, with ∫N_d(Com⁺) and Ω coded once. W_n ≃ ∫N_d(Id⁺ⁿ) is then a consequence, §5 for the terminal category, and is not used. Nothing below needs Id⁺ⁿ or its rigidity.
Let ℓ_n : W_n → Δ be the composite of the t's.

**W and t are families over ℕ.** The objects of W_n are finite trees of finite trees, n times, and the arrows are finite maps. They are coded by numbers. Whether a number codes an object or an arrow of W_n is decided by a function ℕ × ℕ → 2, defined by recursion on n and on the size of the code, and so are source, target, composition and t_n. These are recursions with values in functions between fixed sets, not in objects. So 𝕎 := ⊔ W_n is a category over ℕ with sets as homs, by the theorem on such categories (`literature-rows-written-out.md`, Theorem 6), and t : suc\*𝕎 → 𝕎 is a functor.

## 5. The tower

**The algebras.** Let 𝕌 be the family ℓ\*N(C) over 𝕎, where N(C) is the nerve of C with the vertices X₀. Over W_n, view it as a family over Ω, by ∫𝕌_n → W_n → Ω. For n = 0 it is N_d(C). By Proposition 5 and induction on n,
```
∫𝕌_{n+1}  =  W_{n+1} ×_{W_n} ∫𝕌_n  ≃  ∫N_d(Com⁺) ×_Ω ∫𝕌_n.
```
So if 𝕌_n is Segal over Ω, then 𝕌_{n+1} is the nerve of the operad 𝔹_n⁺, where 𝔹_n is the operad of 𝕌_n (Lemma 2). To be Segal is a property of n. So it holds for all n by induction over ℕ. Lemma 2 in the family over ℕ gives one family 𝔹 of operads with 𝔹₀ = C and 𝔹_{n+1} ≃ 𝔹_n⁺. Let 𝕏_n be the colours of 𝔹_n, that is 𝕌_n at η.

**The bases.** 𝕄_{n+1} has to be ((𝕄_n)_{𝕏_n})⁺. Its nerve at w in W_{n+1} is a point of the nerve of 𝕄_n at t(w), with a lift of each edge to 𝕏_n. This is a limit of values of N(C) over a finite category J(w). J(w) comes with a functor d : J(w) → Δ and a cocone d → ℓ(w):
- J(w) is empty for n = 0.
- Let w be in W_{n+1}, and let e be an edge of t(w). Write e also for the object of W_n that lies over η and that e gives, with its map e → t(w). J(w) consists of J(t w); of a copy of J(e) for each e, with an arrow from each object of the copy to its image in J(t w); and of a new object e⁺ for each e, with one arrow from each object of the copy to e⁺.
- d is given on J(t w) and on the copies. On the arrows from a copy to its image it is the identity. d(e⁺) is ℓ(e), and the arrows to e⁺ go to the cocone of J(e). The cocone of J(w) is that of J(t w), as ℓ(w) = ℓ(t w), and at e⁺ it is ℓ(e) → ℓ(t w).

Precisely, J(w) is the collage of the functors J(e) → J(t w) and J(e) → {e⁺}: for j in a copy and k in J(t w), Hom(j, k) = Hom_{J(t w)}(image j, k) (reading T-3). J is functorial in w, over Δ and with the cocones: a map w′ → w sends edges of t(w′) to edges of t(w), with the same object of W_n, and the cocone components commute with ℓ(w′) → ℓ(w). J is finite, so it is coded by numbers as in §4, over all n at once. Let ℤ(w) be the limit of N(C) ∘ d over J(w)ᵒᵖ. ℤ is a family over 𝕎. The value on a copy is given by that on J(t w), since d is the identity between them. So
```
ℤ(w)  ≃  ℤ(t w)  ×_{∏_e ℤ(e)}  ∏_e 𝕌(e).
```
The cocone gives a map q : 𝕌 → ℤ, as 𝕌(w) is the value of N(C) at ℓ(w). *Examples:* ℤ₀ is ⊤, the nerve of Id. For w in W₁ with t(w) = [k], ℤ₁(w) is X₀^{k+1}.

By the formula, with n a variable: if ℤ_n is the nerve of an operad 𝕄_n on its colours, then ℤ_n with the edges lifted to 𝕏_n is the nerve of (𝕄_n)_{𝕏_n}. ℤ_{n+1} is its pullback along t, which is the nerve of ((𝕄_n)_{𝕏_n})⁺ = 𝕄_n/𝕏_n by Proposition 5 and Lemma 3. So ℤ_n is Segal for all n, by induction, and Lemma 2 over ℕ gives 𝕄 with 𝕄_{n+1} ≃ 𝕄_n/𝕏_n.

*Proof of Theorem 1.* 𝕄 and 𝕏 are made. q gives maps of operads 𝔹_n → 𝕄_n, with 𝔹_n on 𝕏_n. Let 𝔸_n be 𝔹_n with this map. By the formulas above 𝔹_{n+1} → 𝕄_{n+1} is (𝔹_n)⁺ → ((𝕄_n)_{𝕏_n})⁺. By Lemma 3 this is the total category of Φ(𝔸_n). So 𝔸_{n+1} ≃ Φ(𝔸_n), and for n ≥ 1 it is an algebra. In part 1 of Theorem 9 this was the only hypothesis for a variable k. ∎

## 6. What is left

| Item | State | Owner |
|---|---|---|
| The same for an algebra A of any operad M in place of C over Id. Com⁺ⁿ has trees with automorphisms, so W_n has groupoids and not sets of objects, and §4 has to be done for finite groupoids. Not needed for categories | open, low priority | "Check the strict inner interchange proof" |
| Homs that are not truncated, from the tower to the algebra | done (`opetopic-types-without-truncation.md`, unread) | the same |

## 7. Read

Read on 2026-12-23 (`reviews/opetopic-tower-of-a-category-check-2026-12-23.md`). Lemma 4, Proposition 5, §5 and §4 hold, with T-1 to T-3 written in above.
