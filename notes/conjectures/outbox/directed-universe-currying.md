# Operators on the colours by currying one variable

S139. A proposed answer to the set question in [the incoming-arrow construction](directed-universe-representability.md#5-a-weaker-sufficient-test-for-one-internal-diagram). This gives a different construction from [the operators on presheaves](directed-universe-operators.md). Here the unary category throughout is the category of colours itself. There is no restriction of a colour to a category of tests and no density hypothesis on a subcategory of probes.

> **Claim.** Let V be the underlying (∞,1)-category of the small ω-categories in the [completed hierarchy](directed-universe-mere-closure.md), with the inductive convention. For each r the space of natural endomorphisms of the r-fold tensor on V is a set. Consequently the unitors, associator and fixed comparison cells give an internal category of operators over Δᵒᵖ.

The proof is at argument level. It does **not** prove that every endomorphism is the identity. There are still substantive structural inputs. We use Segal reconstruction with actual vertices and convergence of the finite-dimensional cores under (fill). The latter is a sequential colimit statement about each object. We give the dependency below since it matters what is meant by removing density.

There are two versions for a given family. [Section 3](#3-operators-on-the-given-colours) treats arbitrary small colours by restriction inside a completed level. [Section 5](#5-a-relative-theorem-without-a-hierarchy) works entirely on a given family in an old context under explicit closure tests, with no hierarchy.

## 1. A truncation lemma for diagrams

Write S for small spaces and Map for mapping spaces. For a diagram F : J → V and an object P put

    E_P F : J → S,       j ↦ Map(P,Fj).

Let Q_a be the a-cube, starting with Q₀ = 1 and appending I on the right. Use J of sufficient size in a higher level. Let (F_i) be a family of diagrams indexed by a groupoid. Suppose for every ordered pair of members and every **independent** pair of natural numbers a,b the space

    Nat_J(E_{Q_a} F_i, E_{Q_b} F_j)                         (1)

is a set. Then all the spaces Nat_J(F_i,F_j) are sets.

The index J stays fixed. In (1) naturality is in J alone. There are no compatibility conditions between choices at different cubes. In particular the proof cannot appeal to extending a compatible assignment on cubes to a map of colours.

### The one-step calculation

Write N_m X for degree m of the [Segal nerve with vertices Core(X)](../../segal-families-by-modules.md#4a-the-nerve-is-fully-faithful). It is a category, generally with directed higher cells. Set

    W(m,a) = ΣQ_a ∨ … ∨ ΣQ_a       (m copies, the point at zero),

where Σ collapses the two ends of Q_a ⊗ I separately. There is a natural equivalence of spaces

    Map(Q_a,N_m X) ≃ Map(W(m,a),X).                         (2)

Indeed the choices of vertices are maps from Q_a into Core(X) at the m+1 vertices. These are equivalent to choices of points, by contractibility of the groupoid reflection of the cube. For the latter, a map from a cylinder into a groupoid is equivalent to its restriction to the first end, by the groupoid comparison with the arrow residual. Induct starting at the point. Over these vertices the Segal comparison leaves one map from Q_a into each successive hom. Transpose using the generating cylinder of the suspension and glue at the vertices. This is (2), including its inverse. All maps used commute with postcomposition in X. More explicitly the projection to the vertex groupoid, its constant-map comparison, the Segal maps and the transposes by the fixed cylinder are maps of diagrams in X. One can use [the nerve in families](../../segal-families-by-modules.md#4b-in-families-over-an-1-category) over J. Inverting the equivalences gives (2) on J.

Each W(m,a) is a retract of a cube. We use only [the pointed suspension and appending argument](directed-universe-rigidity.md#4-retracts-for-strings-of-suspensions). To recall its ingredients, min and max give contractions of a cube in either gap. At the two ends of Q_a ⊗ I use the right-gap contractions before and after the generating crossing to give a section of the collapse onto ΣQ_a. Appending B to a string A gives a retract of A ⊗ B. On the last suspension of A, use the left-gap contraction from the constant bottom to the inclusion of B to extend the constant-diagram map into (A ∨ B)/B. Evaluation at the bottom of B gives back the inclusion of A. The retraction fixes the outside vertices. Thus for m positive one can take a cube of dimension m(a+1). We require no simultaneous choices with respect to ordinal maps.

It follows that the enlarged family (N_m F_i) indexed by (m,i) again satisfies (1). In detail the test for two such diagrams at a,b is, by (2), the space

    Nat_J(E_{W(m,a)} F_i, E_{W(l,b)} F_j).

For a retraction W → Q → W the contravariance of E makes E_W a retract of E_Q. Take the two retractions independently and use contravariance in the source and covariance in the target of Nat. The displayed space is a retract of a set. This is a property, so mere existence of the retractions suffices. This step explains why testing only equal indices or only endomorphisms would leave a gap.

### Induction on the core dimension

Let K_d X keep all cells through dimension d and only invertible cells above. The two facts used about this construction are

    K₀ X ≃ Core(X),          N(K_{d+1} X) ≃ K_d(N X) degreewise,
    colim_d K_d X ≃ X.

For the first line see [the tower construction, §1](directed-universe-density.md#1-the-tower). Realizing the degreewise core with the given vertices leaves precisely those vertices up to equivalence, since the counit is monic on homs and the vertex comparison is split. This gives the comparison of nerves with their transports. For the second line see [§§2–3](directed-universe-density.md#2-the-colimit-with-the-vertices-retained). In brief the degreewise sequential colimit satisfies the Segal condition over the fixed vertices by finality of the diagonal. At the resulting realization the vertex cover on paths is the analogous cover for the hom object restricted to equivalences. Thus all its iterated relative diagonals cover. Whitehead gives the equivalence on cores, and the hom calculation and (cells) give the result. Neither step uses the dense string diagram of §4 of that note.

For every family satisfying (1) prove by induction on d that

    Nat_J(K_d F_i, K_d F_j) is a set for every i,j.           (3)

At zero take a = b = 0. At the successor apply the fully faithful Segal nerve to both diagrams and exchange the variables J and Δᵒᵖ by cartesian currying. By the first line above we have to calculate maps of simplicial diagrams in Fun(J,V) with degrees

    K_d N_m F_i,          K_d N_l F_j.

The full subcategory on **all** the displayed degrees has set-valued homs by the induction hypothesis applied to the enlarged family. Thus it is an ordinary category. Both simplicial diagrams land there. Maps of diagrams into an ordinary category form a set. Indeed on the components the choices are arrows in sets, and the naturality comparisons are equations in those sets. Given these, all higher compatibilities are properties by the spine comparison. Full inclusion of the target is fully faithful on diagram categories, giving (3).

For internal indexing one need not quantify over arbitrarily large families in this induction. Starting with the original labels, use finite lists of ordinals as extra labels, applying one more N_m to the current diagram at each step. These form one family by recursion in Fun(J,V). The one-step calculation applies to pairs of lists of the same length by induction on that length with arbitrary last indices m,l. At the dimension induction assert (3) for every common list length. At the successor invoke the preceding dimension at length one greater. A family of degrees need only factor through its full image. This use of lists requires no action on maps between lists.

Finally the second line gives the equivalences

    Nat_J(F_i,F_j)
       ≃ lim_d Nat_J(K_d F_i,F_j)
       ≃ lim_d Nat_J(K_d F_i,K_d F_j).

The first is mapping out of a pointwise sequential colimit. For the second, the adjunction to the full locus of dimension at most d acts pointwise on diagrams, and the source already lies there. Take transitions via the first limit, or equivalently apply the smaller core to a map of larger cores. All terms are sets by (3), so the limit is a set. This proves the lemma.

## 2. The arity induction

Let L_{a,r} be the functor on Vʳ which starts at Q_a and appends the r arguments by the binary tensor on V. The definition uses just [Theorem T](../../fibrewise-tensor.md#2-proof-of-theorem-t), the classifier and recursion on the finite powers. In particular it needs no monoidal structure on V. We prove simultaneously for all a,b that

    Nat(L_{a,r}, L_{b,r}) is a set.                         (4)

At zero this is Map(Q_a,Q_b). The spaces are sets by [the crossing calculation](directed-universe-operators.md#4-an-ordinary-category-of-tests-from-the-multimap-rows). Only the fact that the targets are gaunt is used. There is no assertion about automorphisms fixing the faces.

For the successor write X for the first variable and U for the remaining r variables. For a target Y define R_a on J = (Vʳ)ᵒᵖ × V by

    Map(X,R_a(U,Y)) ≃ Map(L_{a,r+1}(X,U),Y).               (5)

These are the ordinary space-valued mapping functors. Representability follows from the ordered residuals. Starting at Y remove the last input of U by the right residual, repeat toward the first, then take the left residual by Q_a. In particular at r = 1 the answer is Q_a ∖ (Y/U₁). There is no interchange of the first and last gap.

**Assembly of (5).** For a fixed right factor B, evaluation at Y/B gives by Yoneda a map from the representable to X ↦ Map(X ⊗ B,Y). Its value on f is evaluation after f ⊗ id_B by Theorem T, with groupoid parameters. Hence it is the right residual comparison on spaces, natural in X. The argument at Q_a ⊗ X uses the other residual. Iterate these representing comparisons in the indicated order. The original right hand side of (5) is already a functor of X,U,Y. In the category of presheaves on the **entire** V, it lands in the full locus of representables. Invert the Yoneda equivalence onto that locus to obtain R_a with the natural identification. This is ordinary representing-object assembly and can equally be done by the universal-arrow argument in [the Kan note](directed-universe-extensions.md#an-internal-route-to-t5). It requires no comparison between V and presheaves on a smaller category.

There are two applications of ordinary Yoneda, first in Y and then in X. With M_a(X,U,Y) denoting the right hand side of (5), they give

    Nat(L_{a,r+1},L_{b,r+1})
       ≃ Nat(M_b,M_a)
       ≃ Nat_J(R_b,R_a).                                  (6)

The order reverses on passing to maps **out of** the tensor. It stays in that order on passing to maps **into** the residual. Full faithfulness with the other variables still present follows by cartesian currying and full faithfulness of postcomposition with a fully faithful functor.

Apply §1 to the family of the R_a. For independent c,d the two diagram values in its test are

    E_{Q_c} R_b(U,Y) ≃ Map(L_{b+c,r}(U),Y),
    E_{Q_d} R_a(U,Y) ≃ Map(L_{a+d,r}(U),Y).

Indeed (5) places the test cube immediately after the initial cube. The equivalence Q_b ⊗ Q_c ≃ Q_{b+c} uses the right unitor and one fixed reassociation at each successor. Whisker it along the remaining fold. This needs only a map between two fixed starting objects for that fold, natural in the remaining inputs. There is no compatibility problem between different decompositions of the integer b+c.

By Yoneda in Y the space of transformations from the first diagram to the second is

    Nat(L_{a+d,r}, L_{b+c,r}).

This is a set by the preceding arity. Hence (1) holds for all ordered pairs of residuals. The diagram lemma gives the set on the right of (6). This proves (4) at the successor. The family of pairs of cube indices is unchanged in the induction. The parameter r uses the family of finite powers as in [the block construction](directed-universe-blocks.md#3-passing-to-code-functors).

At a = b = 0 we obtain the endomorphism space of the fold from the unit. The natural self-equivalences are a union of components of this set, hence a set. A change of bracketing or elimination of the initial unit transports the assertion by a natural equivalence. ∎

## 3. Operators on the given colours

Here is the construction over D = Δᵒᵖ. We use the [comparison and incoming-arrow lemmas](directed-universe-representability.md#5-a-weaker-sufficient-test-for-one-internal-diagram). The order of the steps matters. We construct coherence on the ambient colours and restrict the **operations** to the given family. No residual or test object has to occur in that family.

### Making the action coherent

For f : [n] → [m] in D write α : [m] → [n] in Δ and put

    I_j(f) = (α(j−1),α(j)],      b_f(A)_j = T(A restricted to I_j(f)).

Here T is the right comb, with T() = 1 and T(A) = A for one letter. To apply §2 to T, normalize the fold starting at 1 by the unitors and associator. This is a family of natural equivalences by recursion on expressions. For successive f,g normalize the nested combs to get

    μ_{g,f} : b_g b_f ≃ b_{gf}.

The concatenation in each surviving interval is in input order. The [marked comparisons on totals](directed-universe-representability.md#2-natural-comparisons) supply the local cells for normalization, including overlaps at the empty word. In particular the two paths from three nested combs agree by the reduction argument of the incoming-arrow lemma. This uses the specified pentagon. The fact that comparison paths form a set would give no reason for two of them to agree.

Use [chosen arrows](../../objects-from-homs.md) in D × Cat with labels ([n],Vⁿ), retaining over f the component of b_f. One can use the 2-core of the given-family classifier of the powers for Cat. Closure follows from μ and the identity comparison. In this category L each mapping space is a 1-type. Indeed the loops at b_f split as the product of the natural automorphism spaces of its outputs. For each projection to a block, insertion of terminal objects in the omitted places gives a section. The natural arrow to the resulting replacement projects to the identity. Naturality along this arrow identifies extension after restriction with the identity on the whole transformation space, with groupoid parameters. Thus each factor is the automorphism space of the corresponding T, a set by §2. This includes constant outputs. For m = 0 the product is terminal.

Now apply the incoming-arrow lemma to L → D. In brief, mark a possible value x over [m] by maps u_a into x from the source labels for every a ending at [m], with u_id invertible, and paths u_a b_h ≃ u_{ah} satisfying the unit and triple equations. The labels with b and μ give points. Over f a map of marked values is forced by its comparison at id, since the comparison at a follows by pasting at (id,a). The remaining equations hold by cancellation using the triple equation. The 1-type bound makes those equations properties, so this computes a contractible space of arrows over f. The category of marked values is therefore equivalent to D. Invert that equivalence, forget the markings and decode. This gives one family M → D with the stated transports and compositors. It is here that a collection of comparisons becomes a functor with all higher coherences.

### The operations and their substitution

Decode the action as a cocartesian family. In the fibre at n we have Vⁿ. An arrow A → B over f factors through the lift at A, so its space is

    ∏_{j=1}^m Map_V(T(A restricted to I_j(f)), B_j).         (7)

For m = 0 there is one such arrow over each choice of vertex. A repeated vertex contributes Map_V(1,B_j). An interval inclusion gives the projection to its edges. In particular the inert projections give the Segal comparison and at the unary identity we have exactly Map_V(A,B).

For s : b_f A → B and t : b_g B → C the actual composite corresponds to

    b_{gf} A  ──μ_{g,f}^{−1}──▶  b_g b_f A  ──b_g(s)──▶  b_g B  ──t──▶  C.    (8)

Indeed moving s past the second lift gives b_g(s) by its transport square. The two consecutive lifts have target b_g b_f A and must be reached **from** the chosen lift to b_{gf} A. This explains the inverse in (8).

For each fixed word w let p_w be the multimap into T(w) obtained by grafting the pairs, the empty generator and the unary identity. The pair and unit rows give the equivalence taking an operation s to s p_w. For a list of blocks w_j the comparison μ carries the graft of the p_{w_j} into the outer generator to the generator of the concatenation. This follows at each rotation or unit deletion by its defining marked path. Consequently applying (8) to the generator first cancels that comparison, then substitutes the s_j p_{w_j} in the outer operation by naturality of the pair. This is exactly planar substitution, including empty blocks. For example a contraction of a pair followed by an operation with arbitrary surrounding slots opens that slot by the inverse normalization. Its precomposition map is an equivalence, as is insertion of the empty generator. These last two statements hold at **variable** lengths by (8) with identity vertical maps and invertibility of μ. The agreement with each syntactic multimap judgment uses only its fixed finite word.

### Restriction and size

Let A → K be a given family of small categories on a groupoid. Write V_A for the 2-core of its [given-family classifier](../../directed-classifier.md). Decoding identifies V_A with the full locus of V on the image of K in Core(V), by the hom comparison and [completion](directed-universe-mere-closure.md#the-comparison). Take the full subcategory M_A of M on lists lying in that locus at every edge. This is one condition over the family of finite sets of edges. Equivalently take the full image of the lists of raw labels, since finite products of covers cover by induction.

The fibre over [n] is V_Aⁿ. Formula (7) still computes the entire mapping space over f between these lists, even when an intermediate tensor in (8) lies outside V_A. Composition and all its higher cells are inherited. Inert lifts stay inside, and their universal comparisons restrict because the subcategory is full. Thus this is the category of operators of the planar multicategory on the given colours. Repeated raw labels have the equivalences supplied by decoding.

If the point and the binary tensors of the given colours merely occur in the family, the image is closed under both operations. This follows by descent of membership, a property, along the covers by representatives. Induction on the block length gives membership of every b_f A. Thus **all** the ambient lifts restrict, and their mapping comparisons still hold against every target of M_A. This gives the monoidal coefficient on V_A. In the absence of closure the construction asserts only the multicategory conclusion.

For a change of level one can make both coefficients in a common larger V. Take the two full loci on lists as above. The smaller includes fully faithfully into the larger over D and carries every lift to a lift, since both use the ambient lifts. The binary family so obtained agrees with the smaller one by [change of base for the universal pair](directed-universe-blocks.md#3-passing-to-code-functors), and the unit is the same point. The marked comparisons agree by the same pullback on generators. This constructs compatible choices. It requires no uniqueness assertion for arbitrary monoidal structures on the same binary functor.

## 4. What has been removed?

* The operators are built on lists of colours. The unary category and its mapping spaces are given at the outset. No test nerve has to be fully faithful. No density of a family of shapes, left Kan presentation by strings, or rigidity of the Gray tensor is used.
* Cubes still occur as individual starting objects in §2. We need their mapping spaces to be sets and the retractions in §1. We also still use the exhaustion of each colour by its own finite-dimensional cores. If density includes such an exhaustion by **all** bounded objects, this proof retains that weaker input. It is [proved from Segal reconstruction and (fill)](directed-universe-density.md#1-the-tower) in the proposed hierarchy.
* No new multimap or coherence rule occurs. The ambient V matters in (5) and (6). For instance a residual need not be represented among the given colours. Applying Yoneda there as though it were represented would invalidate the induction. This is a construction for any small family in the completed setting. It does not construct a closed V in the universe-free kernel or deduce the result just from the fixed-word rules. For the separate theorem in an old context with a reconstruction test see [the relative construction](directed-universe-operators.md#8-a-relative-theorem-on-the-universe-free-sheet).

## 5. A relative theorem without a hierarchy

One can also run the argument on a given family itself under more closure hypotheses. The issue is how to iterate the core construction with a variable dimension when there is no universe in which to recurse on predicates. The following version uses recursion on a space of **endofunctors** instead.

Take the 2-core C of the classifier of a family B over a groupoid. In statements about objects of C we mean their decodings. Assume the following results of operations merely occur in B.

1. The point, I, the binary tensor and both residuals on members.
2. Pullbacks of members over members, cores, spaces Map(X,Y) for members, their hom objects Hom_X(x,y), and the degrees N_m X for members X.
3. Realizations with specified vertices of Segal diagrams in C with groupoid vertices, in the sense of [Theorems C–E](../../segal-families-by-modules.md).

Then the construction of §§1–3 works with C in place of V. In particular it gives the operators for B and for every subfamily, with no density assumption and no size rule. These are sufficient conditions. They include more than closure under the unit and pair. One may take B auxiliary and impose only membership in B on the colours of interest.

**Form of the tests.** The operations of 1 and 2 are on given families over groupoids of parameters. For 3 take the core of the full locus of the indicated diagrams in Fun(Δᵒᵖ,C). Decode the diagram, realize with these parameters and test membership of the resulting family. For the cartesian convention over Δ one can use the change of variance of [the tower note](directed-universe-density.md), with the opposites taken in the ambient theory. Each membership test uses the relative image, so provides the classified result with decoding equivalence by [completion](directed-universe-mere-closure.md#the-comparison). Full faithfulness on decoded maps makes the selected limits limits in C. None of the three tests quantifies over all objects of the theory.

### Iterating the core inside C

The [nerve in families](../../segal-families-by-modules.md#4b-in-families-over-an-1-category) and 2 give a fully faithful

    N : C → Fun(Δᵒᵖ,C).

For the vertex data use actual cores, so a map on vertices over a given functor is forced. This nerve preserves the terminal object and pullbacks. In a pullback the vertices are the pullback of the cores, and at a tuple of such vertices the individual homs are pullbacks with the given endpoint identifications. Taking the successive product of those homs proves the assertion on degrees. It also reflects these limit comparisons by full faithfulness.

Form the space of H : C → C with ε : H → id satisfying the following properties.

* H preserves the terminal object and pullbacks.
* Each ε_X is monic and induces an equivalence of cores.
* ε_{H X} is invertible.

These are tests on given families. In particular monicity can be tested on the diagonal since 2 includes the actual pullbacks. Core with its inclusion is a point of this space. Indeed a pullback of groupoids over an arbitrary object is a groupoid, by the equivalence test on its projections. Applying Core therefore computes the self-pullback of Core(X) → X as the self-pullback of the identity of Core(X). This proves monicity.

Given such H, apply it degreewise to N X. It preserves the Segal pullbacks and fixes groupoids by the core comparison and monicity. Indeed for a groupoid G the inverse core comparison supplies a section of ε_G, hence an inverse. By 3 the realized object belongs to C. Its map to X exhibits the original vertex groupoid as its actual core. The vertex map covers and has a retraction. On paths between covered vertices the retraction is monic by the hom formula

    Hom_{realization}(jx,jy) → Hom_X(x,y)    ≃    ε_{Hom_X(x,y)}

as arrows, using preservation of the pullback to those vertices. Since the path map also has a right inverse, it is invertible. Hence the vertex map is fully faithful and covers.

Consequently H N X belongs to the full image of N. Invert N onto that image to get H⁺ and its counit, with

    N H⁺ ≃ H N,         N ε⁺ ≃ ε N.

This works in the parameter H as well. Preservation of terminal objects and pullbacks, monicity of the counit and invertibility of ε⁺ at H⁺ X all follow after applying N by the corresponding properties degreewise. The core comparison is the vertex calculation. Thus successor acts on the single space above.

Iterate from Core to get K_d. Order the counits by factorization over id. Factorizations are propositions by monicity, also in the functor category by pointwise pullbacks. Core is least by the core comparison, and successor is monotone by applying N. Hence d ≤ e gives K_d → K_e over id. To assemble the tower take the full image of the discrete labels (d,K_d → id) in the product of the order category with the slice of Fun(C,C) over id. Projection to the order category is an equivalence since the required mapping spaces over inequalities are contractible. The positive tail on homs is the preceding tower on the hom object, by uniqueness over the original hom. Finally every map K_d X → Y factors uniquely through ε_Y at stage d. Apply K_d to the map and precompose with the inverse of ε at K_d X. Monicity gives uniqueness. This argument works unchanged in diagram categories.

### Convergence and the remaining constructions

Take the sequential colimit of the decoded tower in the ambient theory, by the [family Kan pushout](directed-universe-extensions.md#first-obtain-the-left-adjoint) to a point. To assemble the resulting degrees into a simplicial diagram, enlarge the given-family classifier by these colimits with their parameters. The cones remain universal by fullness. The category of such colimit cones projects equivalently to the diagram of indices since over an index map the new leg and comparison are determined by the source colimit. Invert that projection and evaluate at the apex. For the mapping calculation one can include the degrees of the target nerve in the same enlargement. See the [independent reading](directed-universe-coherence-review.md#2-convergence-outside-the-given-classifier) for the calculation and the uniform tests for the two inductions. The [proof of convergence](directed-universe-density.md#2-the-colimit-with-the-vertices-retained) now applies over Core(C). Its simultaneous inductions pass from X only to Hom_X(x,y), which belongs to C by 2. The relative diagonals for Whitehead and the disk tests are formed on the decoded families. The degreewise colimit and its realization need not be in C during this calculation. Once the comparison is invertible the given cocone to X is a colimit in C by fullness. Thus the pointwise sequential colimit and the mapping equivalences used in §1 hold. There is no assumption that C admits general sequential colimits.

Use the groupoids in C for S. All mapping functors used in (5) and (6) land there by 2. The hom bifunctor is obtained from the given-family opposite and evaluation, as in [the relative operator calculation](directed-universe-operators.md#8-a-relative-theorem-on-the-universe-free-sheet). Yoneda only needs the representables in these functor categories. Cubes are in C by 1. For (2) the strings W need not be in C. To read the retraction naturally, temporarily classify the members together with the family of strings over the discrete pairs (m,a). Its hom bifunctor restricts on these sources and targets in C to groupoids represented in C by (2) and 2. The two maps of the retraction therefore act on diagrams with values in S. Alternatively transport the retraction of the decoded families directly across (2).

This supplies every diagram used in the two inductions. The binary comparison and the local marked cells only need 1 for the resulting fibres. The category of powers for §3 uses the classifier of the given family Cⁿ. All these classifiers, functor objects and parameter spaces are formed in the old context. No premise asks that C itself be a member of B. In the completed hierarchy the small family satisfies 1–3 by closure, including the size calculation for realization in [the tower note](directed-universe-density.md). For a general B, existence of such an enlargement from B alone is not asserted.

## 6. A sign check on substitution

The [finite check](directed-universe-currying-check.py) takes objects in ℤ/3 with automorphism group ℤ/3 at each and no other arrows. Tensor adds, and the associator from ((x y) z) to (x (y z)) is x times the carry in y+z. The carry identity for a sum of three residues gives the pentagon. In this example either sign of the cocycle would give an associative calculation, so associativity alone cannot test the inverse in (8).

For every triple of letters the left contraction followed by the **given** associator must equal the right contraction. All 27 comparisons pass. The script also checks 28,001,110 triples of ordinal maps with input length at most four and subsequent lengths at most three, including discarded ends and empty blocks. It checks the constant terms of (8) since the linear terms just add along concatenated intervals. These tests concern ordinary categories and do not verify the truncation argument.
