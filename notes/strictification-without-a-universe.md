# Coherence for one bicategory and for one tricategory, without a universe (C6, C17)

*2026-12-23, ledger S125. "List wanted results from the literature", at the coordinator's request. By hand, argument level. **Read, holds** (`reviews/strictification-without-a-universe-check-2026-12-23.md`), with S-1 to S-4 written in.*

## 0. Outcome

The list of `wanted-results-literature-compared.md` filed C6 and C17 under "needs a universe", because the usual proof embeds a bicategory in Cat, or a tricategory in a Gray-category of all representations. **That was wrong.** Both are statements about one given object, and there is a direct proof for each.

| Row | Result |
|---|---|
| C6 | Every 2-category of the kernel with sets of objects and arrows that cover it is presented by a strict 2-category (Theorem 1) |
| C17 | Every 3-category of the kernel with such sets in dimensions 0, 1 and 2 is presented by a Gray-category (Theorem 2) |
| C18 | The theorem compares two categories of all bicategories, and still needs a universe. The fact behind it does not: a functor between two given strict 2-categories that is not equivalent to a strict one (Proposition 3) |

*Source.* The constructions are Gurski's stB and Gr T (*An algebraic theory of tricategories*, [§§2.3.3, 10.3](https://ncatlab.org/nlab/files/Gurski-AlgebraicTricategories.pdf)). The theorems are older: S. Mac Lane and R. Paré, *Coherence for bicategories and indexed categories* (JPAA 37, 1985), and R. Gordon, A. J. Power and R. Street, *Coherence for tricategories* (Memoirs AMS 558, 1995). Gurski takes from his coherence theorems that the comparison cells are unique. Here that comes from the universal property of a free category, so nothing about all bicategories is used.

No new rule.

## 1. What the statement says here

"Strict" is about equality of arrows, so it needs sets of arrows. In the kernel every object is associative up to ≡, and there is nothing to say without such sets. So the statement is about **data**: sets of objects, arrows, 2-cells (and 3-cells), with operations for which the strict laws are equations in these sets.

"2-category" and "3-category" mean in this note that all cells above dimension 2, or 3, are identities, not only invertible. So the 2-cells of B between two given arrows form a set, and so do the 3-cells of T, and parallel coherence cells in the top dimension are equal (S-1).

A *covering* of a 2-category B: a set O with p : O → Core(B) that hits every object merely, and for x, y in O a set H(x, y) with a map c to the arrows p x → p y that hits each arrow merely. A bicategory in the usual sense comes with such sets. The kernel does not say that every object has a covering. The hypothesis cannot be dropped: a strict 2-category that presents B gives one.

Data S *present* B if there are p : O → Core(B) that hits every object merely, for all x, y a map from the 1-cells of S to the arrows p x → p y that hits each merely, and a bijection from the 2-cells of S to those of B between the images, all compatible with composition up to coherent cells. This is what a biequivalence S → B is.

*The free category.* For a set O and sets H(x, y) let F be the first object with vertices O and arrows H. Its homs F(x, y) are the sets of lists of composable arrows (`descent-and-what-it-gives.md` §4.8). Composition is concatenation, so it is strictly associative and unital. A map from F to *any* object is a value for each vertex and arrow, with no coherence to check.

## 2. Bicategories

> **Theorem 1.** Let B be a 2-category with a covering (O, H). Then B is presented by a strict 2-category S with the set O of objects.

*Proof.* Let ev : F → B be the map given by p and c. So for lists l, l′ there are invertible cells χ : ev(l l′) ≡ ev(l) · ev(l′), and they are coherent, because ev is a map of objects.
1. *Data.* The 1-cells of S are the lists. The 2-cells l → m are the 2-cells ev(l) → ev(m) of B, a set. They compose vertically as in B. The horizontal composite of α : l → m and α′ : l′ → m′ is χ, then α · α′, then χ⁻¹.
2. *Laws.* Those for vertical composition hold in B. Interchange holds in B, and the inner χ⁻¹ and χ cancel. For associativity both composites of α, α′, α″ are α · α′ · α″ between two comparisons ev(l l′ l″) ≡ ev(l) · ev(l′) · ev(l″). The two are equal because χ is coherent for three lists. The equation l(l′l″) = (l l′)l″ in the set of lists goes to the associator of B, again because ev is a map. Units are the same with the empty list.
3. *S presents B.* O hits every object. Lists of length 1 hit every arrow. The 2-cells are the same by definition, and ev is compatible with composition by χ. ∎

## 3. Tricategories

Let T be a 3-category: each T(p x, p y) is a 2-category. A covering has O and H as above, for F the free category and ev : F → T. It has also, for parallel lists l, m from x to y, a set H₂(l, m) with a map c₂ to the 2-cells ev(l) → ev(m) that hits each merely. A tricategory in the usual sense has one, with all 2-cells ev(l) → ev(m) as H₂(l, m).

> **Theorem 2.** Let T be a 3-category with a covering. Then T is presented by a Gray-category G with the set O of objects and lists as 1-cells.

*Proof.*
1. *2-cells.* Let W(x, y) be the free category on the graph with vertices F(x, y) and an edge (u, a, v) : u l v → u m v for u in F(x, x′), a in H₂(l, m), v in F(y′, y), with l, m from x′ to y′. The 2-cells of G are its arrows: finite paths of such edges. For u′ in F(w, x) let u′ · – be the functor that sends (u, a, v) to (u′u, a, v), and likewise on the right. These are strict actions of F that commute with each other.
2. *Evaluation.* Let e : W(x, y) → T(p x, p y) be ev on vertices. On an edge it is ev(u) · c₂(a) · ev(v), between the comparisons χ of its ends. This is a map, as W(x, y) is free.
3. *It is compatible with whiskering.* The maps e(u′ · –) and ev(u′) · e(–) from W(x, y) to T(p w, p y) are joined by an invertible transformation ω_{u′}. As W(x, y) is free, it is enough to give a cell at each vertex and a square at each edge. At l the cell is χ : ev(u′ l) ≡ ev(u′) · ev(l). At (u, a, v) the square is the naturality of the associator of T in c₂(a), with the coherence of χ for u′, u and the lists around a. The right side is the same.
4. *ω is coherent.* For u″, u′ there are two ways from e(u″u′ · –) to ev(u″) · ev(u′) · e(–). A cell of type ≡ between them is one at each vertex, with an equation at each edge. At a vertex it is the coherence of χ for three lists. At an edge the equation is between 3-cells made from one cell c₂(a), the coherences of ev, and those of T. It holds by the coherence rule, over the pasting context of the arrows in the lists with one variable a for a 2-cell, and with the cells of ev as in (nat). Then a is replaced by c₂(a) (S-2). The same argument gives the compatibility of left with right, and of the empty list. All further conditions are about 4-cells of a 3-category, so there are none.
5. *3-cells.* Those of G from P to Q are the 3-cells e(P) → e(Q) of T, a set. They compose as in T, along paths by the functoriality of e, and are whiskered through ω. As in step 2 of Theorem 1 each hom of G is a strict 2-category, and F acts on it by 2-functors. The action is strict on 3-cells too: (u″u′) · θ and u″ · (u′ · θ) are the same whiskering of θ between comparisons at its two ends, and these agree by step 4 (S-3).
6. *Interchange.* For P : l → l′ in W(x, y) and Q : m → m′ in W(y, z) the two composites (P · m)(l′ · Q) and (l · Q)(P · m′) are different paths in general. Let the interchanger be the one of T for e(P) and e(Q), carried along ω. The axioms of a Gray-category say that it is natural in 3-cells, compatible with composites and identities of P and of Q, and with whiskering on the left, on the right and in the middle. For T each is an instance of the coherence rule, now with two variables for 2-cells. In G each is the same equation with the comparisons of steps 2 to 4 around it, and they cancel by step 4.
7. *G presents T.* Objects and 1-cells are hit as before. A 2-cell ev(l) → ev(m) is merely c₂(a) for some a, which is the image of the path of length 1 on (1, a, 1), up to units. The 3-cells are the same by definition. ∎

*Why it stops here.* Step 6 needs the finite list of axioms that defines a Gray-category. There is no agreed definition of a semistrict n-category for larger n, so there is no statement to prove.

## 4. The fact behind C18

> **Proposition 3.** There are strict 2-categories A and B, given by sets, and a map A → B of objects of the kernel that is not equivalent to a strict 2-functor.

*Proof.* A has one object, the arrows ℤ/2 and only identity 2-cells. B has one object, the arrows ℤ, and exactly one 2-cell m → n if m ≡ n mod 2, none otherwise. The strict 2-functor B → A that takes remainders is a biequivalence, so it has an inverse f : A → B in the kernel, and f sends the generator to an odd number. A strict 2-functor g sends the generator to a number n with n + n = 0, so to 0. If g were equivalent to f there would be an arrow k with an invertible 2-cell from f(1) + k to k + 0, so f(1) would be even. ∎

Lack's theorem says more: there is no triequivalence at all between the tricategory of all bicategories and the one of all 2-categories. To state it one needs both as objects.

## 5. What the proofs use

| Row | Rules used directly | Lemmas (`what-the-rows-rest-on.md`) |
|---|---|---|
| C6 | first structures, coherence | homs of a free category (`glue`), a category from sets of arrows (`arr`) |
| C17 | the same | the same |

They are in `tools/row_dependencies.py`.

## 6. Items

| Item | Owner |
|---|---|
| A reading of §§2 to 4, above all steps 3, 4 and 6 of Theorem 2 | done, `reviews/strictification-without-a-universe-check-2026-12-23.md` |
