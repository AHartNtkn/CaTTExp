# Check of coherence for one bicategory and one tricategory without a universe (C6, C17, C18)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request. By hand, argument level. Read: `strictification-without-a-universe.md` §§1 to 5. The places to press were:*
- *steps 3, 4 and 6 of Theorem 2, where the uniqueness of the comparison cells comes from the universal property of free categories;*
- *whether the covering hypothesis is what a bicategory or tricategory in the usual sense provides, and whether it can be dropped;*
- *whether the results are C6 and C17 as the literature states them;*
- *Proposition 3.*

## 0. Verdict

- **Theorem 1 holds.** Every 2-category of the kernel with a covering is presented by a strict 2-category on lists. This is C6.
- **Theorem 2 holds.** Every 3-category with a covering is presented by a Gray-category. This is C17. Steps 3 and 4 use the universal property of the free category W(x, y) correctly: transformations and modifications between maps out of it are given on vertices and edges. Steps 4 and 6 rest on the coherence rule, and the note should say in which context it is applied (S-2).
- **The covering is exactly what the usual data give.** A bicategory in the usual sense gives a covering whose maps are bijections, not merely surjections, and so does a tricategory. The hypothesis cannot be dropped in the sense the note claims: a presentation gives a covering, so the two are equivalent conditions.
- **Proposition 3 holds.** It is the standard example behind Lack's theorem.
- **Write-ins: S-1 to S-4.** They are statements of conventions and one line of proof; none changes a result. The rows are updated: C6 and C17 are **derivable, read**, and C18 keeps "universe", with its fact read.

## 1. Conventions (S-1)

Both proofs use two facts. Above the top dimension the cells are trivial, so:
- the 2-cells (resp. 3-cells) between two parallel cells form a set;
- two parallel cells made from coherences are equal, because the cell joining them, which the coherence rule provides, is an equality.

Theorem 1 uses these in step 2, and Theorem 2 in steps 4 to 6. The note uses "2-category" and "3-category" in this sense, where the cells above dimension 2 (resp. 3) are trivial, but it does not say so. Elsewhere in the notes "n-category" means an (n,1)-category, so it should. **S-1: add one sentence to §1.**

## 2. Theorem 1

- *ev : F → B* exists by the universal property of the free category (a first structure), and its comparison cells χ are coherent, by (nat).
- *Horizontal composition* of 2-cells is conjugation by χ. It is strictly associative and unital: the two composites of three 2-cells are α · α′ · α″ between two parallel comparisons, each built from χ and the associator, which are equal by S-1. Interchange holds in B, and the inner χ's cancel.
- *Presentation.* p and ev on 1-cells, the identity on 2-cells, and χ as compositor give a map S → B. On each hom it is fully faithful and merely essentially surjective, so it is an equivalence of homs into a complete target, and S → B is a biequivalence.

This holds. It is the strictification stB of the source cited, with the coherence theorem replaced by S-1.

## 3. Theorem 2

**Step 1.** The edges (u, a, v) are closed under whiskering by lists on either side, and the left and right actions of F on W are strict and commute. This holds.

**Step 2.** e is a map out of a free category, given on edges by c₂(a) between comparisons. This holds.

**Step 3.** ω_{u′} is a transformation between two maps W(x, y) → T(p w, p y). W is free, so maps from it into the arrow object of T(p w, p y) are given by:
- a value at each vertex, here χ : ev(u′l) ≡ ev(u′) · ev(l);
- a value at each edge, here a 3-cell square.

The square at (u, a, v) is made from the coherence of χ for u′, u and the lists around a, and from the naturality of the associator of T with respect to the 2-cell c₂(a). It is not a naturality of χ, since c₂(a) is not in the image of F. The note's "with the associativity of whiskering in T" is that naturality. This holds.

**Step 4.** The two transformations e(u″u′ · –) ⇒ ev(u″) · ev(u′) · e(–) are joined by a modification. Again W is free, so this is a 3-cell at each vertex with an equation at each edge.
- *At a vertex* the 3-cell is the coherence of χ for three lists.
- *At an edge* both sides of the equation are 3-cells built from one 2-cell c₂(a), the cells of ev and the coherences of T.

**S-2, which coherence rule.** c₂(a) is not a coherence. The equation is an instance of the coherence rule over the pasting context of the lists u″, u′, u, l, m, v and **one 2-cell variable a : l ⇒ m**. It is applied in the free structure on that context, with ev's cells as instances of (nat), and then sent to T by the map that sends a to c₂(a). Two parallel terms there are joined by a 4-cell, which is an equality in a 3-category (S-1). The note's "by the coherence rule" means this, and should say so. The same applies to the compatibility of left with right whiskering and with the empty list. With this it holds.

**Step 5.**
- Each hom G(x, y) is a strict 2-category by Theorem 1, applied to e : W(x, y) → T(p x, p y).
- The F-action on 3-cells is conjugation by the squares of ω.
- **S-3, one line to add.** It is strict, (u″u′) · θ = u″ · (u′ · θ), by the edge equations of the modification of step 4, applied at the two ends of θ. That is where step 4 is used, and the note should say so.

**Step 6.** The interchanger is T's, conjugated by ω and the comparisons of e. Each Gray-category axiom is checked in T, by coherence and in the context of S-2 with two 2-cell variables, and then transported. The comparisons cancel by steps 3 and 4.
- Defining it on all paths, rather than on edges and extending, makes compatibility with vertical composition a consequence of T's axioms instead of a definition. Both give the same interchanger, by S-1.
- The axioms are those of a category enriched in Gray, with the Gray tensor product (Gordon, Power and Street, *Coherence for tricategories*, Mem. AMS 117 (1995), no. 558). These are: naturality in 3-cells; compatibility with composites and identities in each variable; and compatibility with whiskering on the left, the right and in the middle. All appear.

This holds.

**Step 7.** A triequivalence G → T is biessentially surjective (O), and on each hom a biequivalence:
- objects, that is lists, by length 1;
- 2-cells by the edge (1, a, 1), since e(1, a, 1) ≅ c₂(a) by the unit comparisons;
- 3-cells by definition.

This holds.

## 4. The covering, and C6 and C17 as stated

**What the usual data give.** A bicategory B₀ in the usual sense has sets of objects, 1-cells and 2-cells. Its realisation B in the kernel has the covering with O = ob B₀ and H(x, y) = B₀(x, y), and c is a bijection, not merely surjective. A tricategory gives the same, with H₂(l, m) the 2-cells between the chosen composites ev(l) and ev(m).

**S-4, the classical statements.** With these coverings, the map S → B₀ of Theorem 1 is an explicit biequivalence of bicategories in the usual sense: lists go to their chosen composites, and 2-cells are those of B₀. No choice is needed, because H is all the arrows. So Theorem 1 is C6 as stated (Mac Lane and Paré, *Coherence for bicategories and indexed categories*, JPAA 37 (1985); Gurski, *Coherence in three-dimensional category theory*, CUP 2013). Theorem 2 is C17, the main theorem of Gordon–Power–Street, and of Gurski's book. Both are stated in the literature for one given object, and so are these. The note should name the two sources for C17, beside the nLab link.

**Dropping the hypothesis.** A strict 2-category S presenting B gives a covering: its objects, and its 1-cells between them. So "B has a covering" and "B is presented by a strict 2-category" are equivalent, and the hypothesis cannot be removed without proving that every 2-category of the kernel has one. The kernel does not say that, and objects with no set of objects, such as the core of a large structure, would contradict it. The claim is right as stated.

## 5. Proposition 3

- B → A, remainders mod 2, is a strict 2-functor. On the single hom it is the functor from the groupoid ℤ, with one cell between integers of the same parity, to the discrete ℤ/2, which is an equivalence. So it is a biequivalence, and its inverse f in the kernel sends the generator to an odd n.
- A strict g has g(1) + g(1) = g(0) = 0 in ℤ, so g(1) = 0.
- A pseudonatural equivalence f ≃ g would give an arrow k with f(1) + k ≅ k + g(1). Since ℤ is commutative, f(1) would be even.

This holds. It is the kind of example behind Lack, *Bicat is not triequivalent to Gray*, Theory Appl. Categ. 18 (2007), no. 1. C18 itself compares the tricategories of all bicategories and of all 2-categories, so it still needs a universe, as the note says. The phrase "That names both" in the note is unclear and could be dropped.

## 6. Open items

None. The note's two lines for `tools/row_dependencies.py` (its §6) are for its author to add now that the proofs are read.
