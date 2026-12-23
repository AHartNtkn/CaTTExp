# The operators as maps of families of tests

S139, following [the representability question, §6](directed-universe-representability.md#6-the-direct-theorem-for-an-internal-multicategory). This is a construction of a category over Δᵒᵖ **before** constructing a coherent tensor diagram on V. Its arrows are operations, and their substitution is composition in a relative function object. The only use of a monoidal structure at the start is on an ordinary category of test objects, where it follows from the binary and nullary multimap rows.

There are two steps. The construction of the operators on presheaves uses neither density nor rigidity. Identifying the operators on the small ω-categories uses a reconstruction property of the tests. I spell out that dependency below. In particular this route avoids proving anything about automorphisms of the tensor functors on V. The argument is at paper level in the [completed hierarchy](directed-universe-mere-closure.md), with the same convention on levels as the earlier notes. No rule is proposed.

## 1. The indexing categories

Write D = Δᵒᵖ and f : n → m for the opposite of α : [m] → [n]. Write E_n for the set of edges 1 through n and put

    I_j(f) = { i | α(j−1) < i ≤ α(j) },
    f* K   = union of I_j(f) for j in K,       K ⊆ E_m.

The intervals are disjoint in order. Edges before or after the retained part occur in none of them. If g follows f, the union of the I_j(f) over j in I_k(g) is exactly I_k(gf), by telescoping the endpoints. This includes empty intervals and the case of an empty edge set.

Use two families over D. Their variances matter.

* **Subsets.** Let R_n be the poset of decidable subsets of E_n in reverse inclusion. Use bit lists. The functors f* make R → D cartesian. An arrow from J to K over f means f* K ⊆ J. It is cartesian at equality. There is a direct construction by the posets with these arrows since their composition is the displayed union formula. Equivalently classify these ordinary diagrams of finite sets and subobjects. Reverse inclusion gives maps from a product to its factors.
* **Tests.** For now let G be a small ordinary monoidal category of tests, with tensor words written in the given order. Use the covariant family B → D with fibres (Gᵒᵖ)ⁿ and transport b_f given by taking the ordered product in G on every I_j(f), viewed in the opposite category. Here and below this product means the test tensor. The opposite only reverses maps within a fibre. It does not reverse the word or D. Section 4 constructs B for the particular tests needed.

## 2. Two relative function objects

For a cartesian or cocartesian family J → D and Y → D, write Π_J Y for the object over D representing

    W ↦ Fun_over_D(W ×_D J, Y).

Use the extension along a family of [sheet §11](../../../spec/kernel-summary.md) or [extension by comma](../../extension-by-comma.md#2-it-gives-the-present-clause), with the base comparison fixed. Here the notation describes the mapping test, also with parameters. All objects in this calculation have groupoid homs. We only use ordinary functors and invertible comparisons. At a vertex n the value is the functor category from J_n into Y_n.

Recall the arrow calculation when Y is constant at Z. In the cartesian case, over f an arrow from F to H is a transformation F f* → H. Indeed over the walking arrow every crossing factors through its cartesian end. The space of such factorizations with that end is contractible. The pulled-back domain is the ordinary collage of the functor f*, so a diagram is the two endpoint diagrams and precisely that transformation. In the covariant case it is a transformation F → H b_f. For a variable Y in the latter case keep the transformation **over f**, namely a diagram J_n × [1] → Y over f with the two given restrictions. This follows by the same collage description. In both cases these calculations are of mapping spaces, since one can take the product of the walking arrow with any groupoid parameter. On a composable pair, use the cartesian or cocartesian comparisons in J for the pair. Restrict a triangle to those lifts to see that the composite pastes the two transformations with the indicated reindexing. The existence of the relative function object provides coherence on arbitrary strings.

Let S denote the (∞,1)-category of small spaces. In Π_R(D × S) take the full locus C of diagrams F with invertible comparison

    F(J) → ∏_{i in J} F({i})

for each subset J, including the empty one. These tests are uniform on the bit lists. Evaluation on the singletons identifies C_n with Sⁿ. Indeed the product formula is right Kan extension from the singleton subcategory. Its comma at J consists of its members as a discrete set. This proves the comparison also for maps. Over f the preceding cartesian calculation gives an arrow space

    ∏_{j in E_m} Map_S( ∏_{i in I_j(f)} F_i, H_j ).

Restriction to singletons is justified by right Kan extension of the **target**. For composition, the component at a subset K of the intermediate outputs is the product of its singleton components after the projections. Thus for the next output k one first applies the component maps on I_k(g) and then the map for k. The empty product is the point. This builds the cartesian operators on S directly. A covariant family of input edges in place of R would give separate maps out of the factors and the wrong universal property.

Now form Π_B C. In its fibre over n keep the full locus of functors

    (Gᵒᵖ)ⁿ → Sⁿ,        T ↦ (F_i(T_i))_i,

where each component depends on its own coordinate. To express this as a property, require each component to be equivalent to the extension of its restriction obtained by inserting the unit in all unused slots. Here take G with unit terminal, as will hold in §4. The inserted tuple maps to the original one by initiality in Gᵒᵖ, so the test is invertibility of that comparison. In particular extension by projection is fully faithful by this section and natural transformation. Call the resulting full subcategory P. Its fibre is the nth power of the presheaf category on G.

## 3. Reading operations and substitution

By the covariant calculation for B, an arrow over f in P is a family of arrows over f in C, natural in the whole tuple of test objects. The cartesian calculation for C therefore gives, for each output j, a natural map

    ∏_{i in I_j(f)} F_i(T_i)  →  H_j( ⊗_{i in I_j(f)} T_i ).       (1)

All variables here are contravariant in G. More explicitly, evaluate the diagram B_n × [1] → C at the cartesian arrows of R over f. This gives maps of diagrams in B_n. Right Kan extension on subsets, with B_n still a parameter, identifies their space with the product over j of the spaces in (1). Both sides of each map ignore the same unused variables. Remove them by inserting the initial object as in §2. This proves the formula for all paths and gives the single-output decomposition, including the nullary case H_j(1).

Take f followed by g. For output k put U_j = ⊗_{i in I_j(f)} T_i. Substitution is

    ∏_{i in I_k(gf)} F_i(T_i)
        → ∏_{j in I_k(g)} H_j(U_j)
        → K_k( ⊗_{j in I_k(g)} U_j )
        ≃ K_k( ⊗_{i in I_k(gf)} T_i ).

The first arrow is the product over the intermediate intervals. The second is the next operation evaluated at the intermediate tests. The last comparison is the test-family comparison with its contravariance. This is the formula for **actual composition** by the two triangle calculations of §2. It has been read off a category already constructed. No family of pasting terms indexed by the dimension of a simplex has been assumed.

On an inert f, project the list to its consecutive sublist and use identities in (1). This arrow is cocartesian. Indeed precomposing a space of further operations just renames the test variables, including for a vertex restriction. This proves the inert and mapping-space parts of the category-of-operators test. The same calculation holds on any full locus defined by restricting the colours, since the sublists still have those colours.

## 4. An ordinary category of tests from the multimap rows

Take Q₀ = 1 and Q_{a+1} = Q_a ⊗ I. Use the small full category on these labels. One may use the 2-core of the [classifier of the given family](../../directed-classifier.md) over ℕ. Its decoding identifies it fully faithfully with the cube locus in V. The family and classifier are small by the old constructions with small inputs, so there is no smallness assumption on V at its own level. The unit is terminal.

Here is all that is needed for the ordinary-category assertion. Spaces of maps **into** each Q_a are sets. This follows from [the crossing calculation, §2](directed-universe-rigidity.md#2-a-cube-passes-its-own-test), even omitting thinness and the entire boundary calculation. Start with the point. If A has this set property, A/I has it by the multimap adjunction. Limits and retracts keep it. In A ⊗ I the core is two copies of the core of A. Within an end the hom is a fibre of A/I, and the backwards hom is empty. The forward crossing hom is a retract of the fibre of the free family on x ↓ A by [Lemma 5](../../descent-comparison-form.md#32-the-crossing-arrows). This fibre uses only limits of A, A/I and points. The set property on homs and core gives it on disk mapping spaces by suspension. Apply (cells) to the diagonal of the diagonal to conclude. This argument neither fixes a cube face nor compares natural endomorphisms.

The binary tensor restricts by the word comparison Q_a ⊗ Q_b ≃ Q_{a+b}, by recursion on b. The unitors and associator on these tests are the unique maps which take the represented inputs to the prescribed ones. They are natural by precomposition and the pair row. For the pentagon both paths take the four universal inputs to the same multimap by fixed planar substitution. They are equal in the set of maps. The unit overlaps work in the same way, also on the empty word. Take the opposite, reversing the comparison isomorphisms as appropriate. The finite normalization and incoming-arrow construction of [the representability note, §5](directed-universe-representability.md#5-a-weaker-sufficient-test-for-one-internal-diagram) now produce B, since transformations between functors to an ordinary category form a set. This application is **only to the tests**. It is independent of monoidal coherence for V.
