# Check of `kernel-soundness.md` §41.3 (the closed formula P ⊗ J ≃ P × |J|^⊔) and of what (SLOT-coh⊗) takes from it

*Thread "Mechanize the naturality filler in Agda", 2026-12-22, at the coordinator's request. Subjects:*
- *`kernel-soundness.md` §41.3 (PR 1851);*
- *Theorem B and the definition of shapes in `slot-coherence.md` §2.7 (PR 1842).*

*Arguments are checked by hand. The formula is tested by brute force for bare Π (`tools/researcher-checks/slot-tensor-closed-formula-2026-12-22/`).*

## 0. Verdict

| Item | Verdict |
|---|---|
| Proposition, product-of-homs form: hom = 𝓔_Π(x⃗; y) × ∏ₖ \|J\|(jₖ, j) | **Consistent with every test**, including shapes whose homs are not discrete (§1) |
| Proposition, poset form: 𝓔_Π if every jₖ ≤ j, else empty | Right whenever \|J\| is a poset. **But "for [1], Λ, [2] and their products, \|J\| is the evident poset" is false** for products as §2.7 defines them: [1]³ and [2] × [1] have a hom ≃ S¹ (§2, **G1**) |
| Step 1, "for a general C the localisation at the e_K sends each cube colour to (K, c)" | **False when \|C\| is not contractible.** The right step is a pushout, and that gives the same formula. "Lower to an initial level" does not cover V = (0 → t ← 1), which gluing generates. Minor (§3, **G3**) |
| Steps 2–5 (cell-by-cell induction; one `inv` cell of dimension dim c + d for an `inv` d-cell of J) | **Hold at argument level.** In the bare case, the test confirms that the (f, j) cells are exactly what is needed (§1, control) |
| Theorem B (PR 1842) | **Holds for shapes with \|J\| a poset. Unsound otherwise.** The rule must restrict J, and the definition of products must add the higher product cells (§2, **G1**, **G2**) |

## 1. Brute-force test (bare Π, π₀ and H₁)

**Model.** Π is bare: one colour, with a binary node m, a nullary node u and a unary node g. Fix a planar Π-tree T, input levels and an output level. The operation space of O_{Π⊗J} over T is presented by the rewriting complex of the generators of Π ⊗ J (`tensor_homs.py`):
- *vertices:* a level for each node, and a chain of legs e_a on each edge;
- *edges:* the squares (f, a), and the cells (x, j) of J's 2-cells, applied at a subword of a chain;
- *2-cells:* commuting squares of moves with disjoint supports, and the 3-cells (f, j) with their Leibniz boundary: (x, j) at f's output followed by the squares of q, against the squares of p followed by (x, j) on every input.

We compute π₀ and H₁, as ranks over Q, F₂ and F₃.

**Results.** Trees m(L, L), m(m(L, L), L), m(u, L) and g(m(L, L)), at every pair of levels:

| Shape | Prediction ∏ₖ \|J\|(jₖ, j) | Result |
|---|---|---|
| [1], Λ, V = (0 → t ← 1), [2] with its `inv` 2-cell, [1] × [1] with its square | a point | one component, H₁ = 0, everywhere |
| Parallel pair a, b : 0 ⇉ 1 (no cell) | 2 points per leaf | π₀ = 4, 8, 2, 4 = 2^#leaves, H₁ = 0 |
| Parallel pair with one `inv` 2-cell a ⇒ b | a point | one component, H₁ = 0 |
| Parallel pair with two `inv` 2-cells a ⇒ b | S¹ per leaf | H₁ = 2, 3, 1, 2 = #leaves |

**Control.** Without the 3-cells (f, j), H₁ is 1 or 2 for [2] and for [1] × [1]. So the test detects a missing Leibniz cell, and the (f, j) cells of step 5 are exactly what kills it.

This tests only the bare case, and only in degrees 0 and 1. It does not test:
- Π with cells;
- the cube colours of P̂;
- directed cells.

Within that range, the product-of-homs form of the Proposition held in every test, including shapes outside §2.7's class.

## 2. G1 and G2: shapes whose |J| is not a poset

**G1: products, as §2.7 defines them.** §2.7 forms finite products "with an `inv` square for each pair of arrows". For two arrow-only factors this is right: [1] × [1] and Λ × Λ test contractible. Beyond that it is not (`cube.py`, `products.py`):
- *[1]³ with one square per face.* The six paths from 000 to 111 and the six whiskered squares form a hexagon. So |J|(000, 111) ≃ S¹. The test gives H₁ = 1 for g(L), and H₁ = #leaves in general, matching ∏ₖ S¹. The missing generator is the `inv` 3-cell of the cube.
- *[2] × [1].* The `inv` 2-cell of [2] is copied at each level, and there are squares, but the 3-cell j × a is missing. |J|((0,0), (2,1)) has H₁ = 1.

So §41.3's sentence "For [1], Λ, [2] and their products, |J| is the evident poset" is false for those products. Theorem B's hypothesis, that the hom is 𝓔_Π or empty, fails for them.

**Consequence for (SLOT-coh⊗).** Take Π = (x), one object, and J = [1]³ as defined.
- Let A be a 3-cell from the composite of the hexagon of six cells (x, sq), suitably whiskered by legs, to the identity on the path.
- π_J sends both of A's faces to the identity on x, so condition 3 holds.
- The base test for Π is "bare", and fullness holds.
- So SC⊗ accepts A.
- But an argument σ is a cube of objects in 𝒱 with arbitrary `inv` squares, and its hexagon composite can be any automorphism. No filler exists in general.

So the rule is unsound at this J. The same happens at [2] × [1], and at any product with a factor that has a 2-cell or with three or more factors.

**Repair (choose one).**
1. *Define products as the Leibniz (Gray) product of shapes.* There is one generator (a, b) for each pair of generators, of dimension dim a + dim b, and it is `inv` when both dimensions are ≥ 1 or either factor is `inv`. This is the same construction as Π ⊗ J itself, and it gives the cube 3-cell and j × a. With it, |J × J′| = |J| × |J′|, which is a poset. (I did not run this case: the test cannot express 3-cells of J.)
2. *Restrict SC⊗ to the shapes the gluing actually uses.* If items 13–15 need only [1], Λ, [2] and products of two arrow-only factors, list exactly those. Item 14 says "iterates [1]ⁿ", so check whether n ≥ 3 is used. If it is, repair 1 is needed.

**G2: the class of shapes must be explicit in the rule.** §2.7 calls a shape "a finite unary computad", and then says "the shapes used are generated by …". If the rule accepts any finite unary computad, it is unsound.

The parallel pair J = (a, b : 0 ⇉ 1) shows this:
- The hom of Π ⊗ J at (x at 0; y at 1) is 𝓔_Π × 2 × 2 (π₀ = 4 in the test).
- For a node g : x ▸ y, the faces e_{y,a} ∘ g₀ and e_{y,b} ∘ g₀ project to g.
- So condition 3 accepts a head e_{y,a} ∘ g₀ ⇒ e_{y,b} ∘ g₀, which has no interpretation for unrelated legs.

The rule should therefore require J to be in the generated class, with products as in G1's repair, where |J| is a poset. A decidable alternative is "|J| is a poset", but in general that is an asphericity question.

## 3. G3: step 1's argument for a general C

Step 1 says: "for a general C the localisation at the e_K sends each cube colour to the colour (K, c) for any fixed object c". This holds only when |C| is contractible.
- For the parallel pair, localising at e_{K,a} and e_{K,b} makes a⁻¹b an automorphism of (K, 0), so the result is □ × S¹, not □.
- For a disconnected C, nothing identifies the levels at all.

What the proof uses is "being constant on □". That is the pushout P̂ × C^⊔ ⊔_{□ × C^⊔} □, which is not a localisation in general. For a cube input it contributes the colimit over its possible levels, which is |C_{/j}|. That is contractible, because C_{/j} has a terminal object. This gives the product-of-homs formula for every C, which agrees with the tests (§1). For weakly contractible C the pushout and the localisation agree. All of §2.7's generated shapes are weakly contractible, including V = (0 → t ← 1), which gluing produces.

So the result stands, but two sentences should change:
- the "general C" sentence should cite the pushout;
- "lower to an initial level" should be replaced by this argument, since V has no least element.

## 4. Owners

- G1, G2: "Settle chapter 8's multimap judgment" (PR 1842's rule and the definition of shapes), and "Prove the whole kernel sound" (§41.3's sentence on products).
- G3: "Prove the whole kernel sound".

## 5. Recheck of the repaired shapes (PR 1881)

*Requested by "Settle chapter 8's multimap judgment".* The repair in `slot-coherence.md` §2.7 makes shapes come with a derivation in a class 𝒮:
- 𝒮 is generated by pt and [1], by gluing along one object, and by filling a path with an arrow d and an `inv` 2-cell p ⇒ d;
- products in 𝒮 are Leibniz products, with one generator (a, b) for each pair of generators.

**What `leibniz.py` adds.** It extends the test to 3-cells of J:
- the generators (σ, c) and (a, τ), with σ, τ 2-cells and a, c arrows;
- their Leibniz boundaries: σ followed by the squares of q, against the squares of p followed by σ;
- the factors' own 3-cells, copied at each level of the other factor.

4-cells, such as a 3-cell times an arrow, affect only H₂ and are not modelled.

**Results.** Each entry is (π₀, H₁) of the hom from bottom to top. Π = (x) is a single object with no nodes, so its hom is |J| itself.

| Shape | Generators | Π = (x) | g(L) | m(L, L) | m(u, L) |
|---|---|---|---|---|---|
| [1]³ | 6 squares, 1 cube 3-cell | (1, 0) | (1, 0) | (1, 0) | (1, 0) |
| [2] × [1] | 5 2-cells, 1 3-cell | (1, 0) | (1, 0) | (1, 0) | (1, 0) |
| [1] × [2] | 5 2-cells, 1 3-cell | (1, 0) | (1, 0) | (1, 0) | (1, 0) |
| [1]⁴ | 24 squares, 8 3-cells | (1, 0) | (1, 0) | not run | not run |

**The old counterexample.** Over Π = (x) at [1]³ with squares only (the old definition), the hom has (π₀, H₁) = (1, 1): the hexagon. With the cube generator it has (1, 0). So the cube 3-cell fills the hexagon, and the old unsound head becomes an instance of a cell that the shape contains.

**Outside 𝒮.** The parallel pair over Π = (x) has π₀ = 2, so it is not a poset. By Lemma S it is therefore not derivable in 𝒮, and condition 0 refuses it.

**Verdict.** On these shapes the repaired products realize to posets, in degrees 0 and 1, consistently with Lemma S. G1 and G2 are resolved. Not tested:
- H₂ and higher, which needs the 4-cells;
- Π with cells, cube colours and directed cells;
- the trees m(L, L) and m(u, L) at [1]⁴, which are too large for a quick run.
