# The operators as maps of families of tests

S139, following [the representability question, §6](directed-universe-representability.md#6-the-direct-theorem-for-an-internal-multicategory). This is a construction of a category over Δᵒᵖ **before** constructing a coherent tensor diagram on V. Its arrows are operations, and their substitution is composition in a relative function object. The only use of a monoidal structure at the start is on an ordinary category of test objects, where it follows from the binary and nullary multimap rows.

There are two steps. The construction of the operators on presheaves uses neither density nor rigidity. Identifying the operators on the small ω-categories uses a reconstruction property of the tests. I spell out that dependency below. In particular this route avoids proving anything about automorphisms of the tensor functors on V. The argument is at paper level in the [completed hierarchy](directed-universe-mere-closure.md), with the same convention on levels as the earlier notes. No rule is proposed.

For a construction that avoids the reconstruction property see [operators on the colours by currying](directed-universe-currying.md). It uses the set condition on the tensor functors.

## 1. The indexing categories

Write D = Δᵒᵖ and f : n → m for the opposite of α : [m] → [n]. Write E_n for the set of edges 1 through n and put

    I_j(f) = { i | α(j−1) < i ≤ α(j) },
    f* K   = union of I_j(f) for j in K,       K ⊆ E_m.

The intervals are disjoint in order. Edges before or after the retained part occur in none of them. If g follows f, the union of the I_j(f) over j in I_k(g) is exactly I_k(gf), by telescoping the endpoints. This includes empty intervals and the case of an empty edge set.

Use two families over D. Their variances matter.

* **Subsets.** Let R_n be the poset of decidable subsets of E_n in reverse inclusion. Use bit lists. The functors f* make R → D cartesian. An arrow from J to K over f means f* K ⊆ J. It is cartesian at equality. For an explicit construction use [Theorem A](../../objects-from-homs.md) with labels (n,J) mapping to n in D. Keep the base arrows satisfying this containment. This is monic on each hom and closed under composition by the union formula. Over a base identity, invertibility requires both inclusions, hence equality of the subsets. The indicated cartesian lifts have the required factorization property by the same union formula. Reverse inclusion gives maps from a product to its factors.
* **Tests.** For now let G be a small ordinary monoidal category of tests, with tensor words written in the given order. Use the covariant family B → D with fibres (Gᵒᵖ)ⁿ and transport b_f given by taking the ordered product in G on every I_j(f), viewed in the opposite category. Here and below this product means the test tensor. The opposite only reverses maps within a fibre. It does not reverse the word or D. Section 4 constructs B for the particular tests needed.

## 2. Two relative function objects

For a cartesian or cocartesian family J → D and a map Y → D, write Π_J Y for the object over D representing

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

## 5. The exact reconstruction condition

Write ι : G → V for the test inclusion and

    N X(T) = Map_V(ι T,X),          C X = colim_{(T,u : ι T → X)} ι T.

The index is the category of elements of N X. Take the colimit in V and let ε_X : C X → X be the canonical cocone map. This is a natural transformation by the functoriality of the comma and the colimit. All categories of elements here are small since G is small and the values are small spaces. For the colimits one can use [the small Kan construction](directed-universe-extensions.md#first-obtain-the-left-adjoint).

The unary test is exact. A transformation N X → N Y is equivalently a compatible system of points in N Y(T) over the elements of N X. This is the description by maps of right fibrations. Hence

    Map(N X,N Y) ≃ Map_V(C X,Y),

and N on maps is precomposition with ε_X. Thus recovering all unary maps with their paths by this construction **is equivalent to density** of the test inclusion. It would be incorrect to justify this step by the detection test (cells) alone.

Here is a short way to get the needed ε comparison in the inductive theory. It uses the two reconstruction calculations of [the tower note](directed-universe-density.md). The issue is that the bounded string presentations are indexed by tuples of ordinals, whereas N tests against all maps of cubes. One has to pass between these diagrams including their paths.

1. On a test ι T, the identity is terminal in the category of elements by full faithfulness of ι. Thus ε is invertible there and on every retract of a test by naturality. In particular it is invertible at the iterated string shapes by [the pointed retractions](directed-universe-rigidity.md#4-retracts-for-strings-of-suspensions). That argument uses the two contractions of a cube and suspension. It does not use the result about tensor endomorphisms.
2. On the bounded input category V_d, write j_d for inclusion. For any H : V → V, maps of functors j_d → H j_d are calculated on the string diagram of depth d. Indeed [§4 of the tower note](directed-universe-density.md#4-bounded-stages-have-dense-string-shapes) gives the pointwise left Kan expression for j_d. Apply the mapping property with H = C and H = id. By step 1 postcomposition with ε is invertible between these two spaces. In particular the space of natural sections on this stage is contractible, including the section equation.
3. These section spaces restrict from higher stages to lower ones. Take their limit, which is contractible. For X compose K_d X → C(K_d X) with C of the counit at X, then pass out of the sequential colimit of the K_d X. This colimit is X by [§§1–3 of the tower note](directed-universe-density.md#1-the-tower), using (fill). The result is a natural s : id → C with ε s ≃ id. In particular no choice of retractions natural in the string shapes was made.
4. Now s_X ε_X ≃ id as well. On the universal element u : ι T → X its composite with the colimit leg λ_u is s_X u ≃ C(u) s_{ι T}. By step 1, s_{ι T} is the leg at the identity, with contractible choice over ε. Its image under C(u) is λ_u. These comparisons are a comparison of **cocones**. For detail, on the test category the inverse of ε ι is a natural transformation with its inverse law. The legs at identities give that inverse by the terminal-object calculation, since for a test map v the two legs are compared by the arrow from v to the terminal identity. Pull the inverse along the projection of the element category to G and paste with naturality of s on the universal cone u. This proves the comparison on the colimit.

This proves the reconstruction condition without inferring that every category containing a collection of detecting shapes is dense. It also avoids any assertion that an individual cube is compact.

## 6. Restricting the colours and checking substitution

Take O to be the full locus in P where each F_i is in the essential image of N. Use the image on cores and the full subobject construction. It gives one object over D even though the length is variable. By §5, N identifies its fibre at 1 with V and its fibre at n with Vⁿ. Write T_r for the r-letter tensor folded in V from the unit. This only uses the binary functor, before any simplicial diagram of tensor functors on V. The test tensor includes into V by this same fold, with its fixed word comparisons.

**Single output.** For A₁,…,A_r and Y in V, formula (1) is a space of natural maps

    ∏_i Map_V(ι T_i,A_i) → Map_V(T_r(ι T₁,…,ι T_r),Y).

Equivalently this is a cocone to Y on the product of the element categories G/A_j, with value the fold of their test objects. Indeed the right fibration of the product presheaf is precisely that product. Maps into the displayed target presheaf are sections of its pullback there. Consequently the space is

    Map_V(T_r(C A₁,…,C A_r),Y) ≃ Map_V(T_r(A₁,…,A_r),Y).

The colimit moves through the fold by separate preservation. For a fixed right input B the map of presheaves on V represented by evaluation at Y/B has component h ↦ ev ∘ (h ⊗ id_B) by [Theorem T](../../fibrewise-tensor.md#2-proof-of-theorem-t), also with groupoid parameters. This is the multimap adjunction. Use the other residual for the other input and iterate. The product-index calculation follows by induction using iterated colimits, starting with the terminal index and the unit for zero letters. For any fixed external list the last mapping space is the space of the original multimap judgment by repeated use of the pair and unit rows.

The forward realization of an operation f : T_r(A) → Y is particularly useful. On test maps u_j : ι T_j → A_j it is the point

    f ∘ T_r(u₁,…,u_r).

This is a formula on the universal element diagram. Consequently it is natural for the directed unary maps of all the colours. In particular the binary comparison is the intended binary functor on V.

**Compatibility with substitution.** Let f_j be operations on the first blocks and h an operation on a sequence of their outputs. Apply §3 to the universal test maps u_i in those blocks. It first forms f_j ∘ T_{r_j}(u in block j). It then applies h to their tensor with the test rebracketing inserted at the source. By functoriality of the fold and naturality of the block comparison this is the test formula for

    T_{sum r_j}(A)
       → T_s(T_{r₁}(A in block 1),…,T_{r_s}(A in block s))
       → T_s(B₁,…,B_s) → Y,

where the first arrow opens the blocks, the second folds the f_j and the last is h. For the first arrow use the same reduction to normal form as on the tests, in reverse where necessary. More explicitly, restriction to tests of each binary rotation and deletion in V is its representing comparison in G, by the generator calculation. In the opposite test category reverse the comparison when reversing arrows. Induction on the normalization route identifies the whole test comparison with the restriction of this particular comparison in V. It is unnecessary to prove that all possible normalization homotopies in V agree. Naturality here gives a path of maps **on the whole product of element categories**, so the mapping-space equivalence carries it to a path of operations. This verifies the action of actual composition even when the subsequent block is empty.

In particular substitution of p in one slot is precomposition with the fold comparison which opens that pair, and substitution of tt deletes its unit. These are equivalences uniformly in the two surrounding lengths by the fold induction. On fixed planar expressions the displayed substitution is that of the multimap judgment by the pair row applied in its slot. Inert projection and the product formula of §3 give the rest of the hypotheses of [the direct theorem](directed-universe-representability.md#6-the-direct-theorem-for-an-internal-multicategory). Hence O → Δᵒᵖ is cocartesian and is itself the desired monoidal coefficient. No coherent monoidal coefficient on V was used to construct O. ∎

## 7. What this route changes

This construction obtains the category of operators using the existing operations on the assumed size data. It works before any proof of tensor rigidity and without a rule assigning terms to variable planar contexts. In fact, for this proof any small ordinary monoidal test category with terminal unit, the indicated fold comparisons and the reconstruction property of §5 would do.

There is a limit to the conclusion. The operators on presheaves exist without §5. For the intended colours the equivalence of unary maps in this construction requires exactly §5. Thus the result is an operator construction **with a density input**, derived here in the inductive theory. It does not give a derivation purely from the fixed-word rows with no reconstruction principle. The size assumption is also separate. There is no new closed classifier of all small objects in the universe-free sheet.

## 8. A relative theorem on the universe-free sheet

For a separate theorem using closure under residuals and Segal realizations in place of the reconstruction test, see [the relative currying argument](directed-universe-currying.md#5-a-relative-theorem-without-a-hierarchy).

The notation S in §2 might suggest that forming the operators requires a universe of spaces. One can remove it. Here is a version with a finite list of inputs, and the particular check on those inputs that suffices.

Take a groupoid K and a family A → K. Let V_A be the 2-core of its given-family classifier. Suppose the following hold.

* The point and binary tensors of the fibres are represented in the family. Here one can use the point and the binary family on the completed codes, with their decoding equivalences. Merely covering the requested fibres suffices by the given-family classifier and the relative image comparison.
* For the family over K, the map from the colimit of the cube probes of A_x to A_x is invertible, over K. This is one Inv test on a map constructed from the given A. It is automatic for a family whose members are retracts of cubes by §5 step 1.

Then the construction gives the multimap operators on V_A and their cocartesian transports using only the old operations in this context. In fact the presheaf operators restricted to these colours can be formed before either test. Here are the size and dependence details.

**The two bases.** G is a given-family classifier on the cubes of the first structure over ℕ. Its opposite is obtained from the given family of representables. The ordinal category and R only use finite lists and their subobjects. In constructing B by §4 the family of powers of Gᵒᵖ is the family of maps out of the finite edge sets. To apply the incoming-arrow lemma take the classifier of just these powers over ℕ, then its 2-core. The normalizations recurse in the family of functor objects between these powers. They do not require an object containing all functor objects. The same observation applies to folds on V_A, whose binary functor is supplied by Theorem T and the first test on A.

**Replacement for S.** Over the groupoid of pairs (T,x) in Core(G) × K take the family

    Z(T,x) = Core Fun(ι T,A_x).

It is formed by relative function objects over the pair of groupoids and Core in the fibres. Take **all finite products of this one family**. For a list of pairs the fibre is the object of sections of the family of Z values over its finite set of positions. This is a last structure with extension by that fixed finite-position family over the groupoid of lists. Concatenating lists gives products, and flattening a list of lists is the same calculation on the disjoint union of the position sets. Include the empty list. Use the 2-core S₀ of the classifier of these products. Its homs are all maps of the corresponding groupoids. It has the required finite products, since the comparison against any represented test is the mapping property of the displayed products. For tuples of completed codes these witnesses extend by the full image and uniqueness of products. More explicitly a finite tuple of covered points is covered by tuples of representatives by induction on the length and pullback stability of covers. The property of existence of a terminal product cone descends along that cover. The space of terminal cones is contractible once inhabited.

Use S₀ for the space values in the two relative function objects. All singleton extensions and all subset products in §2 still exist. The family of presheaves N A_x is a genuine diagram on Gᵒᵖ, also for unary maps of colours. One construction is to classify the **single** family of test objects and colour objects over Core(G) ⊔ K, then use its hom bifunctor on the 2-core, restricted to those sources and targets. The hom bifunctor uses the given-family Yoneda construction of [the opposite](../../wanted-rows-second-batch.md#4-the-opposite-category). Its values on those pairs belong to S₀ by construction. Factorization through this full locus is tested on objects. Thus we have the map into the presheaf category whose full image is used to define O. The auxiliary category S₀ need not contain arbitrary colimits of spaces.

**Colimits and tests.** Compute the colimit in the second hypothesis in the ambient theory. Its index over x is the right fibration of elements of N A_x. The diagram of cubes on it is the pulled-back decoding. Use the family Kan pushout to the point, relatively over K. Equivalently localize the total at its cocartesian arrows. The mapping test into an arbitrary Y is the space of transport-preserving maps into the constant family Y. This gives precisely the cocones on the probes. The definition of the colimit can also be used for the diagram on ι at each fixed X, prior to taking any class of all X. It uses no colimit in S₀ or in V_A.

For §6 use the same calculation on products of those element categories. At a binary step, Theorem T gives the diagram on pairs of test objects. Taking the colimit over one index commutes with tensoring by the fixed object in the other slot. Indeed a map from the proposed result to any Y transposes against the appropriate residual of Y to a cocone on the first diagram. Transpose the legs back using the transport formula of Theorem T. This proves the colimit claim for the indicated cocone, and the result is natural in the other index by uniqueness with that cocone. Iterate by the product-index formula. For variable length the statement for a word is Inv of the map from the colimit of its folded test diagram to the fold of its colours, formed over the groupoid of lists in K. The product of element categories uses the finite-position family, and the folded diagrams and their cones use the fold on the classifier of the tests and colours. If that classifier is used for folds, first include all tensor words on those labels. They are constructed as follows.

**An explicit family of tensor words.** Write L for the groupoid of labels Core(G) ⊔ K and F for its given total. Over the groupoid of lists in L use the first structure

    W over List(L),
    1 → W over the empty word,
    (W,F ▸ W) over append.

For the last base term project to the two labels by the product comparison and append. The fibre at the empty word is 1, and that at w followed by l is W_w ⊗ F_l. Indeed this is the initial algebra on objects over the list groupoid for the coproduct of the empty-word point and the step. Its structure map is invertible by the initial-algebra argument. The two parts split by the list decomposition. On the successor part the fibre of the tensor of totals over the pair of groupoids is the tensor of fibres, by [Lemma 1 of the fibrewise tensor calculation](../../fibrewise-tensor.md#1-pulling-a-tensor-back-along-one-factor) applied to the two point pullbacks. The projection of a point to a groupoid has groupoid fibres and either variance. The concatenation comparison follows by induction on the second word, using the fixed associator and unit. The classifier on W is therefore closed under the binary construction, and the folds and diagrams just used are available there. This auxiliary enlargement does not assert the second test for extra colours.

All the comparisons of mapping spaces in §6 can now be read as comparisons of cocones with a groupoid parameter, since the inclusion of the decoded S₀ is fully faithful. This proves the relative theorem. In particular a tensor-closed family of retracts of cubes gives an instance with neither a hierarchy nor a tower argument. For the general completed small family the proof of its second test remains §5.

## 9. Checks on the indexing

The [finite check](directed-universe-operators-check.py) enumerates 456 arrows and 73,085 pairs through [4]. It checks the retained interval, identity and inert restrictions, the order of block substitution and the subset pullbacks for 780,825 choices of output subset. In the nested list an empty first block is an input to the next operation even though it contributes no position to the flattened list. The check concerns finite indexing only.
