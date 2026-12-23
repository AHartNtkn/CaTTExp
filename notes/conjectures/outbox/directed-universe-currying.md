# Operators on the colours by currying one variable

S139. A proposed answer to the set question in [the incoming-arrow construction](directed-universe-representability.md#5-a-weaker-sufficient-test-for-one-internal-diagram). This gives a different construction from [the operators on presheaves](directed-universe-operators.md). Here the unary category throughout is the category of colours itself. There is no restriction of a colour to a category of tests and no density hypothesis on a subcategory of probes.

> **Claim.** Let V be the underlying (∞,1)-category of the small ω-categories in the [completed hierarchy](directed-universe-mere-closure.md), with the inductive convention. For each r the space of natural endomorphisms of the r-fold tensor on V is a set. Consequently the unitors, associator and fixed comparison cells give an internal category of operators over Δᵒᵖ.

The proof is at argument level. It does **not** prove that every endomorphism is the identity. There are still substantive structural inputs. We use Segal reconstruction with actual vertices and convergence of the finite-dimensional cores under (fill). The latter is a sequential colimit statement about each object. We give the dependency below since it matters what is meant by removing density.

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

Indeed the choices of vertices are maps from Q_a into Core(X) at the m+1 vertices. These are equivalent to choices of points, by contractibility of the groupoid reflection of the cube. For the latter, a map from a cylinder into a groupoid is equivalent to its restriction to the first end, by the groupoid comparison with the arrow residual. Induct starting at the point. Over these vertices the Segal comparison leaves one map from Q_a into each successive hom. Transpose using the generating cylinder of the suspension and glue at the vertices. This is (2), including its inverse. All maps used commute with postcomposition in X. More explicitly the projection to the vertex groupoid, its constant-map comparison, the Segal maps and the transposes by the fixed cylinder are maps of diagrams in X. One can use [the nerve in families](../../segal-families-by-modules.md#4b-in-families-over-an-1-category) over J. Inverting the equivalences gives (2) on J, not just at individual points.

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
