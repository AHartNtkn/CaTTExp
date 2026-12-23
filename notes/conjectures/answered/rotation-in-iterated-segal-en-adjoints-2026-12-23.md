# Bending a bimodule in the two Segal directions

Answer to question 2. Use H (horizontal) for the first variable and V (vertical) for the second. Write juxtaposition for H, and ; for diagrammatic composition. A vertical bimodule P → Q has P on its left. Reversing this convention interchanges the signs below.

We give a proof by an equivalence of mapping categories. This is helpful for the triangles: an equality of the underlying objects of the two bimodules in a triangle would not suffice. We also describe the actual contraction of the four copies.

## 1. Which category to calculate in

First take algebras in all the remaining variables. This category has H and V, by interchange. It has the required geometric realisations, created on underlying objects: in each operation use the final diagonal of the finitely many simplicial indices and preservation in each argument, then apply the same formula to every string of operations. This gives both the structure and the colimit mapping property. We continue to call this coefficient category T. At the end equivalences of these structured objects give equivalences in the remaining Morita directions by regular bimodules. No symmetry of T is assumed.

Use the monoidal bicategory D of V-algebras, vertical bimodules and their maps, with tensor H. Here bicategory allows infinity categories of arrows. All the following calculations are in those categories. A vertical algebra map f:P → Q has companion f₊ (Q with left action via f) and conjoint f* (Q with right action via f). They are adjoint f₊ ⊣ f*, by the unit P → Q and multiplication of Q. Omit the plus on maps. Conjoints compose backwards. In identifying **algebra maps** inside D keep a point I → M on each auxiliary bimodule. Compose points by the degree-zero bar map. All regular points are units, and the companion adjunctions, interchange, split contractions and comparisons below preserve these points. This avoids confusing maps with maps up to inner conjugacy. A bimodule whose pointed right module is identified with the regular module is precisely a companion with that identification: the action on a free rank-one module is specified by its value on the unit. Dually for conjoints. In particular equivalences between pointed companions are precisely paths of algebra maps: the pointed right-module equivalence on the free generator has contractible choice. The argument for arbitrary 2-cells in §§4–5 does not require a point. This argument uses the free module adjunction, so includes the higher action maps.

R and S are horizontal monoids in vertical algebra maps. A is a vertical algebra with commuting horizontal actions
```
                 l : R A → A,             r : A S → A
```
in those maps. A 2-cell is a vertical bimodule with strong horizontal equivariance on the two sides. For example the right comparison for N:P → Q is
```
                 r_P ; N   ≃   (N S) ; r_Q .                      (2)
```
Both sides have underlying N, the second by cancellation of the regular S. Giving (2) is precisely making the horizontal action on N commute with the vertical actions: restriction on the first side acts through P, on the second through Q. More explicitly, restricting along P times the unit gives the identity comparison, and the remaining S-action is carried across this identification. In the other direction restrict the two vertical module actions of an equivariant N to the vertical units of P and Q with the S-factor left in. Horizontal equivariance identifies them with the action on N. For a string use P S^j and insert the same units. The two constructions are inverse by the module units, with concatenations and empty strings giving the faces and degeneracies. This proves the description directly from the two slice variables.

Horizontal composition is the bar of horizontal actions in vertical algebras, and on bimodules the bar of the equivariant modules. All interchanges used here have a single justification. Expand each vertical composite as a bar. H of such composites is the diagonal of the separate bars by the strong interchange of H with V. For two horizontally composable squares, the vertical composite of their horizontal bars is the realisation in i,j of the vertical j-bar of the two horizontal i-strings over their common horizontal i-string. Indeed the diagonal in the j+2 horizontal indices is final. In each such string cancel the j-bar at the intermediate horizontal letters by the regular module law. This gives the horizontal bar of the vertical composites. The same formula with a separate index per cut works for every rectangle of cuts: refinement just repeats indices by diagonals, and the comparison to a multiple colimit is its universal cone. Hence these exchanges are compatible with units, associations and further subdivision. In particular this argument does not commute two relative products merely on the grounds that both are colimits.

## 2. Turning a vertical algebra

Use the order construction and the sign convention of the braid supplement. Denote by K the following functor on vertical algebras: reverse V and carry back by the half-turn from the doubly reversed T to T with negative tensor comparison. It reverses H as a monoidal functor. Write B=K(A). In words with H identified with V by the increasing diagonal, B has multiplication m_A after the negative exchange. The comparison K(D) K(A) → K(A D) is the negative block exchange. This follows by restricting the frame path to the two axes. For a longer list the half-turn crosses each pair once in that sign: decompose the product into binary products and cable the binary path. This is independent of decomposition by the braid relations.

We need the following precise compatibility:
```
       I → A B,   B A → I     are a dual pair in D,
       K(f) is the right dual of f* .                              (3)
```
Here I is the tensor unit. We give details to specify which duality and which monoidal comparison. The evaluation e is A, acted on from the left by B A. The coevaluation c is A acted on from the right by A B. On a word, writing a letter b for a B-input, these are
```
            b a x → a x b → product,      x a b → b x a → product.
```
Both movements use negative crossings. The last product is in V. These are module laws: in the first word with two acting pairs the positive interchange of a with b' cancels the negative crossing moving b' past a. The two b's reverse by the negative crossing of the opposite multiplication. In the second word the positive crossing of b with a' cancels the negative movement of b past a'. What remains in each case is successive action. For a string, move the b's in reversed order to the indicated end, multiplying the a's in order. Each crossing from interchange with a letter of a different pair cancels the corresponding inverse crossing, by sliding a block past a product. This proves compatibility with arbitrary groupings and with the empty word. The free vertical test in the supplement justifies this verification for coherent algebras.

For the first snake take the vertical tensor over A B A of c A and A e. The first module is induced from A B, the second from B A, since the extra A is regular. The middle algebra as an (A B,B A)-module is
`(A B) ⊗^V_B (B A)`
by regular cancellation. Thus one gets c restricted to B tensored over B with e restricted to B. Both restrictions are regular B, identified by action on the unit. The remaining two A-actions are regular A: on the balanced pair the map is multiplication in the order 'e letter, c letter', moving them by the negative exchange (the B multiplication). Equivalently insert a unit in either of the two regular B factors to read the corresponding outer action. The second snake uses B A B, cancels the outer B's and then regular A, giving the regular B-actions. The comparisons agree on the inserted unit. The bar unit contractions are split by inserting that unit.

For f:P → Q the common source is K(P) Q and the pairing comparison is
```
           (K(f) Q) ; e_Q   ≃   (K(P) f*) ; e_P .                 (4)
```
Both are Q, with the b-input acting through f on the right, by the displayed word rule and cancellation. For tensor compatibility evaluate K(D) K(A) A D by first pairing the middle two. The resulting module is A D by cancellation of the two outside regular factors. On its unit the two b-inputs arrive in order b_D,b_A. To put b_D next to the D factor one undoes the positive interchange in the right action of the outside regular factors, giving exactly the negative block exchange to b_A,b_D. The A D action is regular, so evaluation on the unit determines this comparison. For several pairs one undoes one interchange per inversion, the same cabled word as above. This proves (3) monoidally, including on composable maps.

## 3. Horizontal actions and the two bends

We record the mate calculation which makes the transport on R and S unambiguous. For a horizontal monoid S with multiplication p and unit u, S is its own right dual in D by
```
              u ; p* ,                  p ; u* .                 (5)
```
The requisite sliding identity for any right action r is
```
          r ; r*   ≃   (A p*) ; (r S)    : A S → A S .          (6)
```
It is the mate of associativity. On the right the underlying tensor is
`(A S) ⊗^V_{A S S} (A S)`
where the first restriction multiplies the last two and the other acts with the first S. Restrict first to the common middle S: as modules the two outside factors are regular in the A and last S positions respectively. More explicitly A S S is the relative product of A S and S S over the middle S. Inducing the right S S-module S along S S → A S S gives A S with the first restriction, and inducing the left A S-module A along A S → A S S gives A S with the other. Cancellation therefore gives
`S ⊗^V_S A`
with the appropriate handedness (the S in the first position is regular). The map to A is exactly the mate, as seen by inserting the regular unit. This also proves the reflected identity and the commuting-actions version, replacing the last multiplication by the other action. The same induction proof works for blocks. For instance for the commuting-actions square use R A S as the middle algebra and induce from R A and A S over A. The free factors cancel, leaving the regular A. Taking r=p gives the Frobenius slides; composing with the units proves both snakes of (5). All slide comparisons are mates of the original strings, so pasting is coherent: the mate of a pasted rectangle is the paste of mates, by cancellation of the intermediate unit and counit.

By (3) and uniqueness of a dual, (5) gives a pointed equivalence d:K(S) → S in D. It comes from an algebra equivalence. Indeed restrict (d S) ; (p ; u*) ≃ e_S along K(S) u. The left side is d with its right action forgotten, since p on S times the unit is the identity. The right side is regular K(S) as pointed left module, by the formula for e. Thus d is a conjoint. Apply the same test with the two evaluations exchanged to the inverse comparison. The two resulting algebra maps are inverses by pointed full faithfulness. This is a horizontal algebra identification. Indeed the dual of p* under (5) is p: pair with a third S and slide by (6), obtaining either association of the triple product followed by u*. The empty case gives u and the same argument with a string gives the monoidal coherences. This identification is the one for the chosen rotation. One way to verify the latter detail is to work in the universal two-axis algebra of the braid supplement. The comparison between the two evaluations is obtained by the regular unit contractions just used, so the comparison on the letter is the identity (both regular modules are read on the unit). All its structure maps to that letter then agree coherently by the contractible active slice there. This test is legitimate even without arbitrary colimits in the envelope: all tensors used to identify the pairings are the induced-module cancellations above, split regular bars preserved by any monoidal functor. Equivalently compare the two left actions on the regular letter before taking those split bars.

It follows that the transported reversed A has actions on B characterised as follows:
```
  B R → B      corresponds under e to preacting by l on A,
  B → S B      is the conjoint of S B → B and corresponds to r* on A.
                                                                    (7)
```
For the first formula take the dual of l* and use (5): insert l* on A, pair the resulting R with the incoming R by p ; u*. The reflected (6) and the unit reduce this to l. For the second take the dual of r (the conjoint of the dual of r*), insert u ; p* to its left and act by r. Formula (6) precomposed with A u reduces this to r*. Thus the mixed compatibilities in (7) are also mates, including all strings. This gives the adjoint exactly as double reversal transported in the ambient category, with the two ends exchanged.

## 4. Two descent rules

Write ⊙ for horizontal relative product, with the intervening monoid as subscript. We use the following rules with arbitrary outer parameters.

**Restriction.** Maps in D out of a horizontal bar are the limit of the categories of maps out of its terms by companion restriction. Maps into it are the corresponding limit by conjoint restriction. Indeed the object of the bar is a colimit of vertical algebras. A left action on a fixed vertical right module is a compatible family of actions: the action maps out of the realisation are cones, and for j inputs the diagonal is final in the j independent indices. This proves the assertion for every string of action maps, also for families of modules and maps. The right action proof is identical. At degree zero the restrictions are along the canonical algebra map q from the ordinary product to the relative product. In particular they do not change the underlying module object.

**Mates.** For N:P → Q the right S-linearity data (2) are equivalent to right colinearity data
```
                    N ; r_Q*   ≃   r_P* ; (N S).                   (8)
```
Take mates of the square with the two action arrows as adjoint sides (orient (2) from left to right). Mating a square does not in general preserve invertibility. Here restrict (8) on the right along Q u by its conjoint. On the left this gives N. On the right use
`(N S) ; (Q u)* ≃ (P u)* ; N`
by tensoring, and then the unit of the action. The resulting map is (2) restricted on the left along P u. This follows by inserting the adjunction unit and counit in the mate formula and cancelling the regular factors. In detail the two restricted modules are N via the maps multiplying the extra S against the acting module, with inverse inserting the unit; the mate inserts the unit, applies the original square and multiplies. Both restrictions detect equivalences since they preserve underlying objects. This argument applies to any block of S's. Mates identify the full coherent data: for each composable string take mates on its two outside edges. Subdivision gives the same mate since the intermediate adjunctions cancel, and identities give the empty string. The inverse uses the reverse mate correspondence. Thus the spaces of compatible squares, including families of them, agree. The left equivariance and all commuting comparisons can be retained as parameters.

In particular maps of right modules are computed either by the usual action cobar with terms
`D(P S^j,Q)`
or by the coaction cobar with terms
`D(P,Q S^j)`.
Here and below D(P,Q) denotes the category of bimodules. The two end cofaces act on the source and target, the internal ones multiply (respectively comultiply), and codegeneracies use units (respectively counits). This is simply expansion of a coherent equivariant map as its string of comparisons. In the action version it also follows by resolving P by free modules P S^{j+1}, split on underlying objects. The mate assertion concerns the **limits**, not termwise equivalences of these two cobars.

## 5. The adjunction

For X:L → R and Y:L → S the following is an equivalence of categories of 2-cells, natural also in L:
```
      Hom_{L,S}(X ⊙_R A, Y)   ≃   Hom_{L,R}(X, Y ⊙_S B).          (9)
```
Keep left L-equivariance everywhere. Expand the left side by restriction at R and the coaction version at S. Expand the right by the action version at R and restriction at S. The comparison is termwise
```
  D(X R^i A, Y S^j)   ≃   D(X R^i, Y S^j B)
            F         ↦   (X R^i c) ; (F B).
```
The inverse appends A and evaluates. These are exactly the two snakes of §2. At the inside R face the comparison is the first line of (7), at the inside S face the second. All remaining faces and degeneracies commute by tensoring. The mixed square is the commuting-actions mate of §3. The same proof after prefixing L^k verifies left equivariance. This proves (9) in all degrees.

Here are details ensuring that (9) is an adjunction for **horizontal composition**, including whiskering. Precomposition in X commutes with the restriction formula: on the free strings it tensors the given module with identities. Postcomposition in Y uses (8). More explicitly, for an equivariant N:Y → Z the comparison
```
     (N ⊙_S B) ; q_Z*    ≃    q_Y* ; (N B)
```
is computed by expanding the bar on the right before tensoring over Y B. In degree j the module Y S^j B on the right is restricted by the unit inclusion of Y B. Its tensor with N B is N S^j B by cancellation of Y and B (or tensor the unit conjoint with the identities). For the face acting on Y the comparison is exactly (8), for the other faces it is tensor functoriality. Realising gives the displayed comparison with its full system of restrictions. The companion version for X uses (2). This proves naturality for arbitrary 2-cells, not just algebra maps.

The comparison commutes with prefixing by any ordinary horizontal factor, by its termwise formula. It commutes also with prefixing by a relative product. We detail the descent argument for this often implicit step. Resolve the prefixed object by the strings Z L^k X, or Z L^k Y. The maps from free strings to the composite are companions. In comparing the unit transformations on X, restrict their common **source** to these strings. Naturality moves each string map to the target, where its whiskering is the companion of the map on bars (degreewise regular modules realise to the regular module). On each string we have precisely the unit on X prefixed by Z L^k. For the counit on Y restrict the source
`((Z ⊙_L Y) ⊙_S B) ⊙_R A`
to the corresponding strings, using the exchange of §1. The same naturality moves the string maps across the counit. The restrictions, including every simplicial comparison, are therefore the bars of the prefixed transformations. Restriction computes a limit by §4, proving the assertion. One can forget the outer left action while doing this and repeat after prefixing all L'-strings for the new outer action.

Consequently the images of the identities in (9) and its inverse at X=R and Y=S, respectively (with the other argument A or B), give
```
                η : R → A ⊙_S B,           ε : B ⊙_R A → S .
```
Their degree-zero descriptions are
```
       η ; q*   ≃   (R c) ; (l B),         q ; ε  ≃   (B r*) ; (e S).
```
The first is A with the R-action through l, the second A with the S-action through r, by regular cancellation. These are the requested two copies of A with their full balancing data. For example the S-balancing on the first is the coaction mate of right equivariance of the identity on A. It would be unsafe to infer this balancing just from a formula on elements.

### The four factors and both triangles

By naturality and the prefix computation, (9) sends F to
`(X η) ; (F B)`
and its inverse sends G to
`(G A) ; (Y ε)`,
where adjacent factors now use the indicated horizontal relative products. Apply the inverse after the forward map to the identity on A, and the forward after the inverse to the identity on B. These are precisely the two triangle comparisons, including their outer actions.

To spell out the contraction in this proof, the first vertical bar has top and bottom modules and intervening algebra
```
      (η ⊙_R A)       A ⊙_S B ⊙_R A       (A ⊙_S ε).
```
The underlying four letters are (c, regular A) and (regular A, e). The three columns connect, in order along the path,
```
   bottom regular A —[first A]— c —[B]— e —[last A]— top regular A.
```
The brackets indicate the acting **vertical** algebras before the horizontal balances. There is a precise reason why the contraction can be done there. Restrict the composite as in the left side of (9), to X R^i A with output Y S^j, for X=R,Y=A. Its map on that entry is the inverse mate of the mate of the entry F of the identity cone. In full it is
```
      (X R^i c A) ; (F B A) ; (Y S^j e).
```
This identification follows from the two whiskering comparisons above, so it includes the horizontal bar maps. By tensor interchange slide F past the evaluation to obtain the ordinary snake on the final A followed by F. The snake is the induced-module calculation of §2: cancel the outside regular A factors, then the regular B. These are three applications of the split bar law. The inverse order of mates gives the other path, with centre A and outside B's. All contractions are maps of the cones by (7) and pasting of mates. This proves the triangles without replacing a tensor over a quotient algebra by a tensor over its source. Such a replacement in isolation could change the answer. The unit and counit of the termwise equivalence of categories supply the compatible higher comparisons.

This constructs a right adjoint. Apply the same proof with the horizontal direction reversed, then read back, for a left adjoint. Reflection conjugates the chosen half-turn to the opposite path, so this uses the other transport of the doubly reversed bimodule. There is no assertion that the two transports agree. The untouched directions in §1 retain every comparison, which completes the argument for m ≥ 2.
