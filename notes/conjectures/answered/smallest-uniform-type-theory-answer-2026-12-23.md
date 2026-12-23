# A small theory with bounded families

An answer to *The smallest uniform type theory for ω-categories* (S112).
I use coinductively complete Cat_ω. The level of proof is a mathematical
rule specification and hand derivations. There is a conditional canonicity
theorem in §8. I give deletion arguments, several only heuristic, in §9.
I make no claim of absolute minimality.

The main choice is **which variables to bind**. Bind a point of a small
space, including the space of objects of an arbitrary category. Allow a
family declaration, with no object of all its possible values. Give the
same full-image operation for a list of objects of C and a list of
fibres. This puts the cost of directed classification in one visible
place. For example, we can do descent for maps by putting *both*
diagrams in the same small full image. No formation test has to know
whether an expression is a fibration.

Three consequences make this choice worthwhile.

* Ordinary recursion on a natural number into a declaration suffices
  even for the pullback steps of W26. There is no positivity checker.
* In the presence of this recursion there is no first/last algebra
  primitive. Both are constructed by sequences. There is also no
  primitive opposite, graph hom formula, gluing of maps, group
  presentation or set quotient.
* A path in the object sort handles a change of carrier. A different
  operation on **open syntax** handles a homomorphism. The distinction
  matters even for sets.

Here and below, "space" in the language means a type of data in a
context. It is never a term denoting the collection of such types.
All references by short keys are to the bibliography of the question.

### Where to find a result

| Results | Construction |
|---|---|
| W1–W7, W9–W10, W13–W16, W18–W20, W33 | §4, first five arguments |
| W8, W35–W39 | §5, universal arrows, diagrams in categories and the pseudo collage |
| W11–W12, W17, W26, W34 | §4, sequences and the two contractions of recursion data |
| W21, W24 | §4, word families, and the first argument of §5 |
| W22, W30 | §4, indexed sums and the two shears |
| W23, W25, W27–W29, W31–W32, W40 | §4, small full images and extension |
| W41–W46 | §5, regular actions, truncation, reversal and sections |
| Naturality for every term of the specified type | §§6–7 |
| Conditional canonicity, costs and open assertions | §§8–9 |

## 1. Reading the rule tables

Use the following conventions to expand the tables into rules. They are
also a checking algorithm. Nothing is inferred by searching for a proof.

* Contexts start empty and extend by a fresh variable of a formed type.
  Variables have their declared weakened type. A substitution into the
  empty context is empty. Into `Δ,x:T` it is `(σ,t)` with σ into Δ
  and t of literal type T[σ]. Types and terms weaken and substitute.
  Use indices for bound variables. A row with parameters Δ and result
  telescope R declares, for each entry i and **each** σ into Δ,
  `r_i[σ] : R_i[σ,r_1[σ],…,r_{i-1}[σ]]`. Substituting τ changes
  σ to στ. A premise in a longer context is a scoped subtree with
  the indicated type there. Substitution lifts through the binders.
  Equivalently keep the whole derivation of a binding row as a closed
  index over its parameter context and instantiate as above. In
  particular substituting into a naturality cell never re-runs its
  syntactic test on the substituted body.
* All free letters in a row are premises, in order of dependency.
  A subscript on a product or sum binds in the body only. `x:A`
  for a category A in a point position means `x:O(A)`.
  `1` in a map position means identity. Write gf for first f then g.
  Equalities in data or results are **path types**, including those
  displayed with an equals sign in the calculations. All the equations
  used in those calculations require paths. None is a conversion.
* `contr T = Σ(c:T) Π(t:T) (c=t)`. Allow this abbreviation for
  large T as **a row with t as an extra parameter**, giving the
  centre and contractions, not a type quantifying over a large sort.
  For a displayed restriction r from data U to V, write
  `U ≃ V via r` for the row
  `v:V ⊢ contr (Σ(u:U) (r u=v))`. Include r itself if supplied by
  the row. Use this convention also for equivalent telescopes. A
  contraction gives all relative higher lifts by contracting path
  spaces of its fibre, or equivalently by applying the inverse to
  paths and transporting their ends by the contraction. This fixes
  the triangle between the two round trips. **Do not add independent
  β and η loops.** For large telescopes the contractions are indexed
  operations with paths at every instance. Where the comparison is
  between objects, use paths of objects as specified below.
* Calculations with inferred boundaries abbreviate explicit transport.
  For example the fibre of a map r at v is pairs u and p:r u=v,
  and a path between pairs consists of a path q on u and a path
  from transport along q of p to the other witness. Throughout, a
  dependent substitution across a displayed comparison uses J on that
  comparison, in telescope order. One can always retain the entire
  pair until after the dependent operation. In particular a universal
  cone includes the comparisons on the previous legs.
* Metavariables in a schema range over finite syntax. A numeral used
  as an external height is a finite string of successors. A variable
  height is a point of N. The only free finite shapes used by the
  checker are described in §2. Each check parses a finite constructor
  tree, checks its immediate premises, performs the specified finite
  tests and compares the resulting strings after substitution. Sharing
  is acyclic. A row expressed with an equivalence is expanded using
  the preceding convention, never by testing whether a map is an
  equivalence. No type has an equality test other than syntactic
  identity. The semantic explanations following the rows are **not**
  parts of these tests.

### P. Data in a context

There are small types and large types, with small usable as large.
Neither size is a type. In addition to the atomic types below use the
following rules.

```
T type, a,b:T                   Id_T(a,b) type, refl(a):Id_T(a,a)
a:T, b:T, p:a=b,
  (y:T,q:a=y ⊢ U type), d:U[a,refl]
                                J(U,d,b,p):U[b,p], J(U,d,a,refl)=d

T type, (x:T ⊢ U type)          Σ(x:T)U type, pair(a,b) for a:T,b:U[a]
z:Σ(x:T)U                       fst z:T, snd z:U[fst z]
                                pairing ≃ pairs via (fst,snd)

T small, (x:T ⊢ U type)         Π(x:T)U type
f:Π(x:T)U, a:T                  app(f,a):U[a]
(x:T ⊢ b:U)                     λx.b:Π(x:T)U, (x:T ⊢ app(λx.b,x)=b)
f,g:Π(x:T)U                     (f=g) ≃ Π(x:T)(app(f,x)=app(g,x)) via ap
```

More precisely the Σ row is the centre and contraction of the fibre
of the two projections over each telescope pair, with pair the first
component of the centre. Paths of telescope pairs use the preceding
transport convention. In the λ row likewise take as result the
contractible choice of function and pointwise β paths (uniqueness
follows by the last row). Σ and Π are small for small inputs.
Paths have the size of their type, except for the locally small
sorts specified below and products of locally small sorts over small
domains, where they are small. One can instead always use the small
representatives of those paths given by the tables. For Π the pointwise
description is then the representative. Use Σ paths componentwise.

Small types 0, 1, S+T (S,T small), N have constructors respectively
none, unit, inl(s) and inr(t), zero and succ(n). For each such D and
`x:D ⊢ U type` take a method in U at each constructor, in its argument
context, with one extra `u:U[n]` for succ(n). The result is the
contractible telescope of `h:Π(x:D)U` with a path at each constructor
from h there to its method with h(n) inserted for u. For zero
constructors the method list is empty. This is one dependent recursion
rule, including into large declarations. It is sound by disjoint sums
and ordinary recursion in spaces, including spaces in a larger
metatheoretic size. P otherwise uses paths, dependent sums and sections
in spaces. The binding premises are necessary to express hypotheses and
conclusions at arbitrary points, including W26. They never bind a
variable running through all types.

Use isProp(T) = Π(x,y:T)(x=y), isSet(T) = Π(x,y:T)isProp(x=y).
Truncation levels of spaces continue by paths. In particular a local
proof of a proposition is data, and can be abstracted. Every
point-quantified assumption in this answer can be declared using Π.
The same is true of a property supplied by a family of propositions
using §3. A construction at an arbitrary point can be used by λ.

## 2. Geometry

### C. Maps, shapes and paths

```
                                ⋆ large
A,B:⋆                           M(A,B) small
A:⋆                             id_A:M(A,A)
f:M(A,B), g:M(B,C)              gf:M(A,C)
A,B:⋆                           A⊗B:⋆
f:M(A,B), g:M(C,D)              f⊗g:M(A⊗C,B⊗D)
```

Use terminal e from L below as unit. O(A) abbreviates M(e,A).
Use a left-associated word for repeated tensor. Include both
rebracketings and insertions/deletions of e as maps with inverse.
The following is the coherence schema for these rows. In
each path clause the conclusion for parallel a,b of type U is
an element of Id_U(a,b). A paste in such a clause means the
inductively generated identity, inverse, concatenation or
action on a path by an allowed operation, starting with the
specified generic comparisons. All faces must match literally
after the indicated transports. A user path variable is never
an allowed generating comparison. This restriction is checked
on the generic expressions, before applying the substitution.

1. For expressions in identities, composition, tensor, structural
   maps and map letters, give a path for parallel expressions with
   identical planar string diagram. Flatten object words, erase units,
   tape the input and output wires in order at each labelled box and
   glue in order at composition. Keep the order of independent boxes
   modulo adjacent interchange on disjoint blocks only, including the
   two placements of a nullary block at a cut. Equivalently use
   planar progressive diagrams modulo level exchange. Decide by
   enumerating the orders of the finite labelled occurrences and
   their legal exchanges, preserving boundary order and incidence.
   Include higher paths for parallel pastes of these comparisons in
   the **same** diagram with matched occurrences. Work with
   generic distinct generating boxes, then substitute. This is
   monoidal coherence of the underlying (∞,1)-category, with
   equivalences for reassociation, never an interchange of two
   *directed transformations*. In particular two unattached identical
   boxes must not be matched by a permutation forming a braid. Here
   the tensor unit is terminal, so a box with no outputs can first
   be replaced by the unique discard. Discard maps and tensor of
   discards agree by terminality. In the diagram
   test delete dead subdiagrams before doing exchanges. The
   justification is contractible choice of composites on a fixed
   planar pasting, with terminality on discarded outputs.
2. Use shape constants `[P]` for finite unital strongly loop-free
   Steiner bases, with maps `[h]` for positive augmentation-preserving
   chain maps between them. A basis is a finite graded list, integral
   boundary matrices and augmentation, zero above the list. Check
   ∂²=0 and ε∂=0. Split a boundary into disjoint positive and
   negative parts. Iterating each part from each basis vector to
   degree zero must give augmentation one. Check acyclicity of
   the edges negative face → generator → positive face on basis
   elements. Check chain maps by nonnegative matrices and matrix
   identities. Use the signed tensor differential in the question.
   Identify by **comparison equivalences** the point with e and
   `[P⊗Q]` with `[P]⊗[Q]`. Give paths between parallel shape maps
   having the same matrix after these identifications, and paths
   between parallel pastes of these paths recursively. The inputs
   of this test are only shape maps, their composites, tensors and
   structural comparisons, before arbitrary substitution.
3. For a subbasis closed under both faces use its inclusion. For
   adjoining a generator of degree r, restriction on maps to any C
   is an equivalence onto the previous map together with a map
   `Dʳ→C` and a path of agreement on `∂Dʳ`. Use the two attaching
   faces of its atom for the boundary map. Here Dʳ is the basis of
   one globe, two faces at each lower degree with boundary target
   minus source. Its boundary omits the top. At r=0 use empty
   boundary and the empty basis is initial. Equivalently read the
   attaching map by sending the two generators in dimension j<r
   to the iterated negative and positive j-faces of the atom.
   This is the free cell attachment theorem for these bases
   (Steiner, [C1, Cor. 3.5], [C2]). Parallel **shape** comparisons
   in 2 are unique because these strict shapes have no
   nonidentity equivalences. Part 3 is important. Naming a strict
   cell alone would give no way to evaluate it on a weak diagram.

This is an alternative to a support test. Within C a cell is a map
Dʳ→C with specified boundary, i.e. a fibre. Between A and B use
A⊗Dʳ→B in the same way, with r=0 an ordinary map. The shape
equivalence for the latter follows by currying. Map action is
postcomposition and whiskering uses tensor. Composition at any cut
uses the shape for the two composable cells and its total composite.
A pure CaTT operation in a hom uses the map of its total globe into
the pasting shape. In the coherence case take the identity of the
common strict value, transported to the specified boundaries using
the comparisons of parts 2–3. More explicitly evaluate the entire
input diagram on the shape by 3, recursively compare its restrictions
with each subexpression by the contractions in 3, and apply 2 to
the resulting shape maps. Full parallel CaTT terms on a pasting tree
have equal strict value by the usual pasting theorem (or compute
the matrices by induction on the tree). This procedure also applies
to a whole string of hom shapes by tensoring in order. It does not
equate different matrices. For internal language calculations with
maps, restriction to each generating cell of a finite shape and the
comparison on each attaching boundary is exactly the inverse of 3.

### E. Completeness and detection

Let H_C(x,y) be the fibre object at (x,y) of the **right-input**
cotensor, maps from W being W⊗I→C with both ends constant at x,y,
where I=D¹. Use L below. With this orientation the top of
D¹⊗I is directed from the transformation at the source to that at
the target when the two end functors are constant. The horizontal
edges at the ends are identities. For general W this is the
directed suspension description of H. Use the globe comparison
`(Dʳ⊗I) with its ends collapsed ≃ Dʳ⁺¹` with the appropriate
orientation **as specified just below**.

For clarity about signs, ∂(x⊗i) includes ∂x⊗i with positive
coefficient. On collapsing the two end copies of Dʳ, the surviving
basis elements are the two vertices and z⊗i with z in Dʳ.
Their boundaries above degree one are ∂z⊗i. Thus the comparison
is induced by the matrix killing positive end cells and sending
z⊗i to the corresponding shifted generator. Its mapping property
follows by 3 in order of dimension, with the end diagrams fixed
constant. The same calculation applies to a boundary. It identifies
points and iterated hom points with the globe convention above.

For a map f let bi(f) consist of a left inverse and a right inverse
**separately**, with paths to the identities after composition.
Use the same formula for an arrow in an object using O(H) for arrows
and its paths for the laws, and iterate in homs. These are small
types. Write Eq for a map or arrow with this data. The rules are

```
A,B:⋆                       (A=B) ≃ Eq(A,B) via transport of identity
C:⋆, x,y:O(C)               (x=y) ≃ Eq_C(x,y) via transport of identity
```

Both rows express the same completeness
condition in the ambient and in a hom. They hold by univalence of
the spaces of instances, respectively completeness of C. Two
one-sided inverses form a property since on having both, composition
on either side is an equivalence and each inverse fibre contracts.
Full faithfulness and essential surjectivity will be used
as a derived criterion in G.

### L. Representing maps

Each entry gives an object, the displayed universal map(s) at the
identity, and the equivalence **by composition with them**, at
arbitrary small test object W. For a pullback or pushout include
the path on the span. Tensor and cartesian currying use their
evaluation maps. Write M(W,–) on the left for incoming tests.

| Parameters | Result and data at W |
|---|---|
| empty | M(W,e) ≃ 1 |
| f:A→C, g:B→C | M(W,A×_C B) ≃ Σ(a:W→A,b:W→B) (fa=gb) |
| f:C→A, g:C→B | M(A⊔_C B,W) ≃ Σ(a:A→W,b:B→W) (af=bg) |
| A,C | M(W,[A,C]ₗ) ≃ M(A⊗W,C), M(W,[A,C]ᵣ) ≃ M(W⊗A,C), M(W,[A,C]) ≃ M(A×W,C) |
| S small, s:S ⊢ A_s:⋆ | M(Σₛ A_s,W) ≃ Π(s:S)M(A_s,W) |

Products use e. Here and below lower-case s in a subscript on a
binder denotes its whole indicated domain. Empty sums give the
initial object. L is sound by completeness, cocompleteness and the
three closed structures. The last row concerns **space** indices
only. In particular it does not make arbitrary slice categories
cartesian closed. The product version is derived below.

## 3. Families, dimension and the Gray comparison

### S. Spaces as indices

Put iS = Σₛ e. L gives M(iS,C) ≃ (S→O(C)). Write ι for
the unit on points. It is an equivalence by the constant globe
probe of G at zero. Use the following indexed sum rule, including
its empty and point instances.

```
S small, s:S ⊢ A_s:⋆            A_s ≃ fibre_s(Σₛ A_s → iS) via injection
S small, p:E→iS                 Σₛ fibre_s(p) ≃ E via projection
```

Take the comparisons over the base, i.e. use the path of the
corresponding composite to the base in the map into the pullback.
This is the Grothendieck construction over a space. Equivalently
Cat_ω over a space is the category of space-indexed systems with
pointwise maps. One proof computes the Segal nerve of the total
by summing the nerves in each degree over S. Connected Segal
gluings are preserved by this sum, and paths in S transport whole
cells by equivalences, giving completeness. Pulling back at s
recovers every degree of the input. Conversely a diagram over the
constant nerve S is the sum of its fibres in each degree. This
also proves the map statement by L and the pullback property.
In particular i of a path space gives the hom of iS. More explicitly
M(W⊗I,iS) restricts equivalently to M(W,iS) for W a globe
(the nerve of a space is constant on globes and their contractible
pasting tensors). The groupoid comparison in D below lets one
use this fact internally.

**Products indexed by spaces.**
For p:E→iS the section object is the fibre of [iS,E]→[iS,iS]
at the identity. Its W-points are maps W×iS→E over iS.
Since W×– preserves sums by closure, this is Π(s:S)M(W,E_s).
Apply to Σₛ A_s. Use this definition for the product row.

### D. Cutting off dimension

For a numeral k use the following recursive **types of evidence**.

```
K₀(C)       bi(iO(C)→C)                         (the evaluation)
T₀(C)       K₀(C) × isSet(O(C))
T₋₁(C)      K₀(C) × isProp(O(C))
Qₖ₊₁(C)     Π(x,y:O(C)) Qₖ(H_C(x,y))             Q = K or T
```

In the last line k starts at zero. T₀ is essential. Recursing
one more time from propositions would admit ordered sets.
K means (∞,k), T means k-category. These are properties by P,E.
Use the following rules, with the indicated ranges.

```
C:⋆, n≥−1       t:C→TⁿC, Tₙ(TⁿC),
                (W:⋆, Tₙ(W) ⊢ M(TⁿC,W) ≃ M(C,W) by t)
C:⋆, k≥1        c:KᵏC→C, Kₖ(KᵏC),
                (W:⋆, Kₖ(W) ⊢ M(W,KᵏC) ≃ M(W,C) by c)
```

K⁰ is already iO. Its universal property follows by S and L.
The two rules are opposite universal properties. On the nerve
they are the ordinary truncation (discard directions above n by
inverting, then truncate the remaining homotopy) and the underlying
(∞,k)-category, respectively. Existence of the former also follows
by localization at the collapses of globes above n and folds of
parallel boundaries above n, tested on mapping spaces in every
higher degree. The locality
test for propositions is e⊔e→e together with collapse of all
positive globes. For the latter use the core adjunction of [ORW].
The recursive meanings follow from the description of globes by
suspension in C. In particular no coinduction premise is hidden
in the syntax.

Write ∥S∥ for O(T⁻¹ iS). Maps into iP for P propositional show
that this is propositional truncation. Dependent elimination into
propositions follows by factoring into the total proposition over
∥S∥. Space set truncation is the groupoidal case of T⁰.
All iS satisfy K₀ by S, since the evaluation after iι is the
identity. Conversely K₀ supplies the replacement by iO. For
K₀(C) the operation
`(x=y)→O(H_C(x,y))` is an equivalence
and `H_C(x,y) ≃ i(x=y)`. Use the constant-globe rule in G
below, or the formula for maps into iS there.

### G. Testing cylinders

To bind over **all** dimensions we need actual indices, not an
infinite premise list. Use N recursion into ⋆, starting with e
and taking the suspension
`e ⊔_X (X⊗I) ⊔_X e` at its two ends. Denote the result by D(r).
Include the collapse d_r:D(r+1)→D(r) by iterated suspension
of I→e (for D(1) use the unit comparison). At each numeral the
comparison with the shape Dʳ is obtained by the calculation in C.
A cell z:D(r+1)→C is marked if

```
                 Σ(h:D(r)→C) (h d_r=z).
```

This says its top arrow is equivalent to an identity **with ends
allowed to move**. Here is the precise rule table for using these
tests. Write Inv(z) for bi on the
corresponding arrow at the last hom, equivalently being in the
above fibre. At numeral heights the equivalence of the two
descriptions follows by fixing all lower boundaries and applying
E to the two moving top ends. For a bound height use the fibre definition.
To see it is a proposition internally, recursively form the
small index of parallel ends as points of an indexing object:
start with e and the constant family C. Replace the index by
the sum over it of the spaces of pairs of objects in the current
fibres, and replace the fibres by their homs. This is recursion
in the telescope of a groupoid index and a family over it,
using S and F. At depth r, maps from D(r) are the sum of
the spaces of objects of those fibres, and maps from D(r+1)
the sum of their arrow spaces. Prove these identifications
together by suspension, or retain at each step the comparison
for all further heights m:N obtained by shifting D(m) to
D(m+1). Collapse is the fibrewise identity-arrow inclusion.
E identifies its fibres with the two-inverse property. At positive r,s give a map
`b_rs:D(r+s)→D(r)⊗D(s)`. At numerals give its path to the
matrix of the total atom (send the top generator to the tensor
of the tops, and the faces to its iterated signed faces).
This is a single N-indexed family with numeral comparisons. It
is interpreted by these very atoms. Recursion into ⋆ is not a
method of making a variable-height shape matrix judgment.

```
A,B,C:⋆, h:A⊗B→C
   contr (Σ(g:A×B→C) (gκ=h))    if
   r,s:N, x:D(r+1)→A, y:D(s+1)→B ⊢ Inv(h(x⊗y)b_(r+1,s+1))
   conversely the displayed marks for h=gκ, for each g:A×B→C
```

κ is the pair of the projections by discard. The row uses the marked
Gray tensor theorem [L1, §3.1.3, Prop. 3.1.3.1], with all mixed
generators marked. In the cellular formulation apply the comparison
to free cubes, where these generators are tensors of two positive
faces, and then present each input by its cubes. Both products
preserve these colimits. A limit of the resulting empty or
contractible lifting fibres is contractible exactly when all the
restrictions pass. Necessity for arbitrary globes follows also
by the two projections of the tensor atom.

**Probes.** Use two rules for the globe nerve.

```
r:N, S small                             S ≃ M(D(r),iS) by constants
f:A→B, (r:N ⊢ bi(M(D(r),f)))             bi(f)
```

These hold by the constant nerve of a space and the Segal
description on trees, which computes tree values as limits of
globes. For example, if all positive cells of X are marked, then
d_r* is an equivalence for every r. By N induction the map
O(X)→M(D(r),X) is an equivalence. Apply the two rules to iO(X)→X.
This gives K₀. Taking fibres of the globe probes, by suspension,
also proves the hom calculation for iS in D.

**Derived equivalence test.** For f:A→B, suppose
`x,y:O(A) ⊢ bi(H_f(x,y))` and
`b:O(B) ⊢ ∥Σ(a:O(A)) (fa=b)∥`.
Here H_f is induced by f on the displayed fibre. We derive
bi(f), including both comparison cells. The hom equivalence induces
an equivalence on arrow spaces at fixed objects. It reflects
invertible arrows by lifting the inverse and both laws through
these equivalences, using the comparison for composition from C.
The map on paths of objects is therefore an equivalence by E's
second row. Each object fibre is a proposition, so mere surjectivity
contracts it. The map on all higher globe spaces is an equivalence
by the hom hypothesis over these object pairs (use suspension at
a variable height). Apply globe detection.

**Dimension of a cylinder.** Keep just this row for finite globes.

```
V:⋆, Tₙ(V), n≥0, j≥0          Tₙ([Dʲ,V]ᵣ)
```

Here is its soundness proof. For n≥0 the two space tests on V
```
M(Dⁿ,V) → M(Dⁿ⁺ʳ,V)     by collapse,   r≥1
M(Dⁿ,V) → M(∂Dⁿ⁺²,V)    by both identities
```
being equivalences characterize Tₙ, by taking fibres n times using C.
At n=0 the first tests give K₀ by globe detection and the second
says the diagonal on paths is an equivalence, exactly sethood.
Work externally, for each numeral r. Put U=Dʲ. In V, a cell
of degree ≥n+1 with fixed boundary is unique if it exists, and
in degree ≥n+2 the filler always exists. This follows for sets
by the constant nerve, and then by taking homs. To compare
Dᵐ⊗U with Dᵐ⁺¹⊗U for m≥n, fix the source diagram. There is
an extension by the collapse. Adjoin the missing target and top
over each generator of U in increasing order. Over a vertex the
space of the two choices together contracts by the globe test
in the display. Over a positive l-generator, the two missing
cells have degrees m+l and m+l+1. The first exists by transporting
the collapse solution along the contraction of previous choices,
and is then unique. The second has contractible choices. C applies
to each attachment. Iterate in m. For ∂Dⁿ⁺²⊗U the boundary is
two (n+1)-globes with common ends. Over a vertex use the second
displayed test, and over a positive generator use the same proof
with both tops. This proves the two tests for the cotensor.
The induction in this soundness proof takes place in the model. Finite pasting right cotensors follow
by pullbacks. W18 below gives that closure without cotensors.

### F. A family judgment and full images

Use `D(A;C)=M(A,C)` for diagrams with small target and a
second judgment `D(A;–)`, written Fam(A), a locally small
large type. The dash is a grammar delimiter. It cannot occupy
an object slot, be a source, be substituted for a variable, or be
used to form a function object. Semantically the second type is
the core of the category of cartesian-enriched functors to Cat_ω.
There are just the following operations on family declarations
besides P and the extension row below.

```
A:⋆                                Fam(A) large
u:B→A, F:Fam(A)                    u*F:Fam(B)
F:Fam(A), x:O(A)                   F_x:⋆
S small                            Fam(iS) ≃ Π(s:S)⋆ by evaluation
```

Restriction has the identity and composite paths, evaluation the
path `(u*F)_x=F_(ux)`. Take the coherent action on composable
strings. Explicitly, in C.1 allow one final family symbol after the
last wire, ending a string of ordinary maps. The comparison
identifies parenthesizations of restrictions and evaluation of the
same word, with all higher parallel comparisons on that word.
This is functorial restriction of diagrams. The last row uses
straightening over a space, or the fact that all its arrows act by
equivalences. At e this identifies a family with an object.

For either target let points be O(C) or ⋆, respectively. For
S small and s:S ⊢ v_s a point of the target, form

```
B:⋆, U:D(B;target)
A:⋆ ⊢ M(A,B) ≃
       Σ(F:D(A;target)) Π(a:O(A)) ∥Σ(s:S) (v_s=F_a)∥
       by h ↦ U h with its membership witnesses.
```

In the small case F_a=Fa. In the large case the local paths
inside ∥ ∥ use E. This row is the small full image. Semantically
take the full enriched category on the indicated objects and
complete it. It is essentially small even for the dash, since it
has a small space of generators and small homs [v_s,v_t].
Completion adds no new equivalence classes. A diagram lands there
exactly by the displayed object condition. The equivalence is of
spaces, so the row includes *all* comparison lifts. This single
rule has genuine size content. An arbitrary predicate on ⋆ in
place of the displayed image condition is forbidden.

Fullness includes the following local data. For X,Y:⋆ let
Edge(X,Y) be Fam(I) with identifications at 0,1 with X,Y.
For X,Y:⋆ give Edge(X,Y) ≃ M(X,Y). For F:Fam(A), x,y:O(A)
give the action

```
act_F : H_A(x,y) → [F_x,F_y]
u:O(H_A(x,y)) ⊢ act_F(u) = Edge(u*F)
v:Z→A, p,q:O(Z) ⊢ act_(v*F) = act_F H_v  at p,q
```

Here O([X,Y]) is converted by L. Give the unit and composable
pair paths for act, with composition in H and [–,–], as paths
of maps on the respective hom objects and products of hom objects.
For the full image give bi on H of U for the small target and
bi(act_U) for the dash. These are the hom identifications of
a full inclusion. Edge and the action use the cartesian-enriched
functor structure of a family. In particular restriction of a
family on a string to its composite agrees with composite action.
One cannot recover the direction of an arrow merely from an
equivalence of the spaces of objects.

For clarity, the hom composition used here is a **cartesian**
map H_A(x,y)×H_A(y,z)→H_A(x,z). Apply C to paste two
transformations on this parameter object, using its projections.
The same argument with universal diagrams gives whiskering on
homs, with the unit, composition and restriction paths by C.
For a cartesian exponential use evaluation on a common parameter.
This is separate from composition of transformations in 𝒦.

**Generators.** For a pushout, the full subobject on the images
of both pieces receives the pieces compatibly, since its mapping
test has propositional fibres. Hence it receives a section over
the pushout. All objects are therefore merely from the pieces.
The same works for sums and reflections whenever the full
subobject stays in the reflected class.

**Working in one full image.** For a small list of diagrams F_i
on small A_i choose v indexed by Σ_i O(A_i), taking v(i,a)=F_i(a).
Use the inverse of the displayed restriction to lift every diagram.
Any map between the lifts means a pseudo transformation, that is
an arrow of [A,B]. This description is independent of enlarging
the list. For inclusion of lists lift the old U to the new B′.
The resulting functor is fully faithful by its action on homs.
For the required comparison on transformations one needs every
object of A×I to be over one of the two ends. This follows from
L and O(I)≃1+1. For higher cells use A×Dʳ. Here is a derivation
of the needed vertex fact which avoids a test for arbitrary
tensors.

**Vertices of a globe.** For I take the full image on its two
endpoints. It contains the generating arrow by fullness, so the
identity factors through it by C. The two endpoints are distinct
by mapping to a family on I with fibres ∅ and e via Edge, and
S at the empty space. To get mere coverage for Dʳ do the same
with its generator, lifting the successive boundary cells through
the equivalences on homs. Mere coverage suffices throughout,
including the assertion about A×I above. Discreteness of O(I)
will follow from its hom calculation. For a product A×Dʳ the
object space is the product by L. Thus a cell between diagrams
in the larger image with endpoints from the smaller lifts
uniquely, since the membership test on all its objects follows
from the endpoints. The same reasoning applies to a parameter
W by replacing A by W×A. For changing lists use their sum.
All changes of chosen lifts live in the same contractible
factorization fibres. This proves the claimed independence,
including for paths between transformations.

We may accordingly write Nat_A(F,G) for the **small object**
`H_[A,B](F′,G′)` computed in the two-diagram list. Its points
are family maps. Its W-points are computed by the
definition of H in [A,B]. At a globe Dʳ these are diagrams
on A×Dʳ⁺¹ with the two specified ends, by suspension. Taking
further boundary fibres gives the pseudo cells. Equivalently
an r-cell in an individual fibre [X,Y] is X×Dʳ→Y, which fixes
the convention on family cells. Path spaces of Fam(A) are small as
promised, represented by paths of the lifts in any common image.
A family map is an equivalence iff its components are, by G.
All the small tests in these definitions use chosen parameters
and small S. No B for all families was formed.

### K. Pointwise left extension

For A,B:⋆, f:A→B and E:Fam(A), give L:Fam(B) and
`η:O(Nat_A(E,f*L))`. Use the following rows.

```
F:Fam(B)
    bi(Nat_B(L,F) → Nat_A(E,f*F)) via u ↦ (f*u)η

A=e, E constant e, f=a:e→B, b:O(B)
    bi(H_B(a,b) → L_b) via v ↦ act_L(v)(η(*)).
```

The last line refers to the canonical choices of unit identifications
given by L. It gives the hom computation of the free family on
one generator. The first is one restriction row on enriched homs,
so also specifies all the comparison lifts on maps and higher
cells. Both follow from enriched
pointwise Kan extension in the cartesian closed self-enrichment.
Explicitly its value at b is the weighted colimit with weight
H_B(f–,b), obtained by the two-sided bar construction with
successive factors E(a₀), H_A(a₀,a₁), …, H_B(fa_m,b) summed
over the space of strings of objects. Products preserve colimits.
Mapping to F gives coherent cones, with the inverse to restriction
obtained by applying F to the last arrow and the proposed map
at a₀. Inserting the identity at the last object contracts the
augmented representable resolution, giving the two inverse
comparisons. For a point the bar is constant with the displayed
value. This is a semantic proof, not a bar construction required
from the checker.

The ordinary total of a family, if wanted, is taken in a small
full image also containing e. Pull back the lax comma from the
point e to the classifying map, using W⊗I. An arrow over v
has fibre component U(v)x→y by the chosen orientation.
Equivalently this is the oriented category of elements [GH2].
For paths of families only its invariance under equivalence is
needed. For space bases use the sum model of S. To identify
the two, decompose the comma over the space by S. Its fibre
at b is H_B(e,F_b)≃[e,F_b]≃F_b, including the given transport
by the action comparison.


### R. The cartesian square

There is one further shape calculation used below, distinct from
the directed square of C. For V:⋆, u:x→y and v:z→t in V
take the canonical map

```
H_[I,V](u,v) → H_V(x,z) ×_(H_V(x,t)) H_V(y,t)
```

with legs postcompose by v and precompose by u. Give its two
end projections by evaluation, the commuting path and bi of
the resulting map. The path is the square of evaluation.
For precision require its restriction on points to be the
comparison of the two walks in I×I obtained by applying
the point square I×I→V to their path in I×I. The latter
path is the pair of unit comparisons. Require compatibility
with postcomposition by a functor and horizontal or vertical
pasting of two squares, as paths between the resulting
comparisons in the common hom, correcting by C's unitors
and associators. These comparisons can equivalently be
computed before specializing a point, on the universal
square with parameter `H_[I,V](u,v)`. For this use paste in
the fixed V direction with the same parameter throughout.
More explicitly, writing a square as (u,v,p,q) with
c:vp=qu, a second square (v,w,p′,q′) gives the comparison
`w p′ p = q′ v p = q′ q u` by whiskering the two c's.
For (p,q) followed horizontally by a square with comparison
v′q=r u′ the path is `v′v p = v′q u = r u′u`.
Postcomposition applies the functor to c. The corresponding
premises are these two composable pairs, or a square and a
functor, in the hom objects just displayed. The paths are
between the image comparison and the indicated paste, with
parentheses and functoriality supplied by C. Use horizontal
composition induced by the map of composable-pair diagrams
to the composite diagram. Its domain is the pullback of
the two arrow objects over the middle evaluation.
This is the enriched end formula at the interval. A coherent
transformation between interval diagrams has the two legs
and the identification on the single nonidentity arrow.
Explicitly the end for the interval is the limit on its
twisted arrows (two identities pointing at the arrow).
In the bar formula for this end all longer strings contain
a unit and are degenerate. This proves the formula as an
equivalence of hom **objects**, and composition of the
comparisons is pasting of the naturality paths. This is
where cartesian enrichment of the diagram category is used.
A lax square would have a directed comparison and this
pullback would be wrong.

### O. Change of orientation

For A:⋆ give Aᵒ:⋆, for f:A→B give fᵒ:Aᵒ→Bᵒ, with
identity and composition comparisons as in C on strings
of maps. Give a natural equivalence (Aᵒ)ᵒ≃A and the
equivalence O(A)≃O(Aᵒ) induced by applying this operation
to points (eᵒ≃e by uniqueness). For r:N give D(r)ᵒ≃D(r), compatible
by paths with collapse and the two face inclusions, exchanging
the two when r=1 and preserving them above 1. Use the equivalence
on e at zero. Faces are iterated suspensions of the two endpoint
maps. No action
on lax cells is stipulated. This is the involution reversing
1-cells, induced on the Segal nerve by reversing the outer
strings. It preserves colimits by its inverse. In particular
it gives the reversed arrow spaces by taking fibres. For
the functorial comparisons allow
the unary bracket o in C.1 on map-only words. Push brackets
through composition, cancel doubles with the specified
equivalence and compare the resulting identical strings,
keeping separate occurrences matched. This is coherent by
the involution on strings. It makes no assertion of a
symmetry on the Gray tensor.

## 4. Cells, objects, recursion and classification

Rule letters refer to the tables above. P and substitution are
understood throughout. Where a row returns contractible choices,
the construction below takes the centre and uses the contraction
for every comparison. The order is by topic. W8, W35–W39 and
W41–W46 are in §5, which also completes W21. The derivations
use the projection and restriction maps, not an external rule
turning mathematical equivalences into terms.

**W1, W2 (C,L).** Curry into [A,B]ₗ and use the tree evaluation
of C. For example the two multiplications on endomorphisms of
an identity have their exchange from the same strict grid value
after the usual CaTT insertion of units (use the CaTT coherence
at the generic pasting before identifying endpoints). This gives
Eckmann–Hilton with its specified boundaries. Across a cut,
precompose evaluation with x⊗z and the top matrix of Dᵖ⊗Dᵏ.
At (1,1) the negative faces are the second edge at the source
and the first at the target, giving exactly α_x then Gf on
the source side. Reversing that pair fails the matrix test.
No path between the two routes was used.

**W3, W4 (C,E).** For inverses l,r use l ≃ l(fr) ≃ (lf)r ≃ r
in conventional composite notation with the matching left and
right laws (l is left inverse, r right inverse). Reverse the order
of inverse factors for a composite. Cancel an invertible factor
by composing the composite with its inverse and transporting.
For structure use the path corresponding to the supplied
bi-equivalence, then J on the *entire* telescope of structure
and preservation. The reflexive case has the original operations
and identity comparisons, including at the laws. The contraction
in E identifies the transported map with the given one.

**W5–W7 (E,G,S,R,F).** W5 is the derived test in G,
using the supplied a_b inside mere inhabitation. For W6 let
J⊂[I,B] be the full subobject on the equivalence arrows.
Source J→B hits every object via the identity section. On
homs R gives a pullback whose leg given by precomposition
with an equivalence is an equivalence, so source is fully
faithful. Apply W5. Consequently any map A→[I,B] whose
values are equivalences factors through J, and there is
a path to the identity section on its source. This makes
the corresponding transformation invertible both in [A,B]
and after restriction along κ, since the latter takes
identity diagrams to identity diagrams. This proof uses
the cartesian square and would fail for a lax square.
W7 is the inverse of the fibre equivalence for spaces,
transported by S. Explicitly project the centres onto the
domain. The second projections and the contractions at
(x,refl) are its inverse laws.

**W9, W10, W13 (C,L,E).** Start with e or the empty sum and add
one leg by a product or sum. Add a path by pullback along a
diagonal, dually by pushout along a fold. For a directed cell
pull back its right cotensor along the prescribed boundary.
Dually attach Y⊗Dʳ along Y⊗∂Dʳ. The two restriction calculations
are exactly L, since ⊗ preserves colimits on either side by
currying. This constructs cones on finite contexts, including
their paths on previous faces, by induction on the entries.
For the comma use r=1 and ends f,g. For the free computad use
Y=e. The two lax cocones use Y=A and the two orders of i,fj.
For the algebra use the arrow from aT to a (diagram order),
then impose the two path laws by equalizers on the parallel
actions. The target is a category, so the laws in fixed homs
are propositions, as also follows from the diagram lemma in §5.
The three evaluations of L are W10, including both transposes
of a tensor input. To invert a cell z attach Y⊗Dᵏ⁻¹ along
Y⊗Dᵏ by 1⊗d and z. A map out has precisely a witness of
the mark in [Y,–]ₗ, a proposition. There is no pointwise
shortcut for lax cells. Form S¹ by coequalizing e⇒e and higher
spheres by the two-cone pushout. These colimits of spaces are
spaces. Indeed for a diagram of groupoids its colimit maps
into the core of that colimit, by the universal property of
the core on each piece and on paths. The retraction is an
equivalence since the inclusion has propositional lifting
fibres on **maps from spaces**, and the reverse composite is
tested on the core itself. This also proves the expected free
groupoid property.

**W14–W16, W18, W19 (D,G,L,S).** Apply D, including the
derived K⁰. For n≥1 take or abstract the hom component of Tₙ.
For finite limits at n=0 use the globe test and the fact that
O preserves limits. The limit of sets in spaces is a set.
For the induction step take the hom between two cones. It
is the limit of the homs between their legs transported along
the specified paths. This is pullback pasting of the two end
fibres because right cotensor preserves limits. Use the
induction hypothesis. Directed legs now use the finite cylinder
row of G and pullbacks for their boundaries. Propositions are
closed under limits as well, by the same set calculation.
For later use, Tₙ of a space iS is exactly space n-truncation
of S by the hom calculation of D. If X is groupoidal then
TⁿX is too. Its core is still Tₙ by the hom description
(the core retains just the equivalences, a union of components
at each hom followed by the lower core). More explicitly the
objects of the core have paths the equivalences in the hom,
an (n−1)-type by induction on Tₙ and E. Hence t lifts to
the core, giving a retraction as for S¹. We may thus use
ordinary space truncations at every finite level. Dependent
elimination into n-types follows by extending into their
total over the truncation, itself an n-type by the formula
for paths of pairs, and correcting the projection by uniqueness.

**W20, W33 (G,D,L).** The contractible fibre in G gives both
directions of W33 on spaces, and all marks are automatic into
a groupoid. Here is the proof for unbounded inputs of W20.
For V=iS, the identity section V→[I,V] is an equivalence
by W6, since every arrow of V is invertible. By W33
[I,V]→[I,V]ᵣ is an equivalence too, tested by mapping
an arbitrary parameter into it. Write R_r(V)=[D(r),V]ᵣ.
By suspension and L there is a pullback
```
R_(r+1)(V) ≃ (V×V) ×_(R_r(V)×R_r(V)) R_r([I,V]ᵣ).
```
The maps to the two factors are the two constants and
the two evaluations. This follows by tensoring the
suspension on the left with the test input and using
associativity. Thus V→R_r(V) by constants is an
equivalence by induction on r. In the last factor replace
[I,V]ᵣ by V using the equivalence just proved. At r=0
use the unit. By W33 the spaces of r-cells for any of
the three function objects are now M(A,R_r(V)) by
restriction to tensor, swapping only cartesian factors.
The constant maps give equivalences in all three cases,
so the globe test gives K₀. For
S a set, M(A,iS) is a set. To see this, i preserves finite
limits by the constant globe test and detection. The diagonal
of a set is monic (its own diagonal is invertible). Hence so
is that of iS, and representable maps preserve these pullbacks.
This gives the required T₀ for all three objects.

**W22, W30 (P,S,L,E).** A⊔B is the sum over the two-element
space of A and B. Compose the proposed map into it with the
index projection. Decompose the domain by S, recovering the
two stated pullbacks by pullback pasting. Distinct summands
have empty intersection by dependent elimination on the index
(use e and ∅ to distinguish the tags). Over iS take Σₛ[A_s,C_s]
and Σₛ iEq(A_s,C_s). For W→iS use S to write its components
W_s. The first formula follows by currying at each s. In the
second, equivalences over W_s are maps W_s→[A_s,C_s] with
inverse data for the whole parameterized functor. This is
factorization into the **space** of equivalences. Here is the check.

Let Q(A,C) represent the inverse data, a finite limit with
coordinates h:[A,C], l,r:[C,A] and paths lh=1, hr=1.
By currying, its W-points are exactly equivalences of products
over W. Its objects are Eq(A,C). We must prove K₀(Q).
If given a vertex, composition with its inverse reduces this
to Q(A,A). This reduction can be made under the binder for a
positive globe in Q, using its first vertex. Q(A,A) has a unit
and multiplication with both shears (x,y)↦(x,xy),(xy,y)
equivalences. On W-points these are composition and division
of equivalences over W. Testing at the source and target
gives the two inverse laws as maps.

Here is a finite proof that a unital object Z with invertible
shears is groupoidal. Both translations are equivalences by
taking fibres. For α:x→y solve α·β=1_x by the first shear
on arrows. Up to the given paths β:1→v with yv≅x. Factor
the product arrow in the two orders using the cartesian
square. One says α is split monic, the other says α translated
on the right by v is split epic. Hence α is invertible.
H_Z(1,1) again has both shears invertible by taking homs
of the shears, with the product on loops induced by the
multiplication. One may avoid any pointed unit coherence
issue here by using **composition of loops** as multiplication.
The two multiplications are related by the interchange square
and their unitors. In detail the induced product p on loops
has p(–,id) and p(id,–) equivalences by translation, and
p(u,v)≃p(u,id) followed by p(id,v) by functoriality.
Thus both shears for composition follow by change of variables
from those for p. Composition has the required unitors by C.

For a globe of height r+1 start at Z. Reduce a cell of height
greater than one to the next hom. Its ends are connected by
an arrow, now invertible. Identify the ends by E and translate
to the unit by a translation equivalence, giving a cell one
degree lower in H_Z(1,1). Repeat. For the internal induction
form the sequence Z₀=Z, Zᵢ₊₁=H_(Zᵢ)(1,1) with unit and
shears by large recursion, then prove by induction on r the
small assertion for **all i:N** that (r+1)-cells in Zᵢ
are marked. Globe detection gives K₀. Consequently
Q(A,C)≃iEq(A,C), as required. This argument uses the whole
equivalence over W, not invertibility at its objects alone.
**W11, W12, W17, W26, W34 (P,S,L,E,D).** The following are
details of the recursion and corecursion algorithms.

* N is iN. Maps into X are functions into O(X) with the stated
  zero and step paths. P contracts those data. For integers take
  the sum of two copies of N, positive including zero and negative
  starting at −1. Shift by the predecessor on the negative side
  with −1 going to zero, and by successor on the other side.
  Its inverse is the reverse case split. For a target with
  invertible step, recursion on the two rays from the chosen
  value at zero uses the step and its inverse. For a negative
  edge replace its law by the equivalent law for the inverse
  before using P. The fibre including the two ray laws contracts.
* N is a set. Compute codes by double recursion into ⋆ with
  values e at (0,0), ∅ at mismatched constructors and the
  previous code at two successors. Their point spaces are
  propositions by induction. Transport the reflexive code along
  a path, and decode by the empty eliminator, reflexivity and
  ap of successor, respectively. Decoding the reflexive code
  is reflexivity by induction (choose the diagonal codes by
  the same recursion). J gives the other paths. This proof
  uses no type-valued recursion. It gives 0≠1. The two-tag
  code with the same diagonal and mismatch gives Bool, and
  the sum path calculation gives the integer result. A term
  of O(∅) eliminates because S identifies it with 0.
* For W26 apply P with U constant ⋆, initial method A and
  successor method X↦Φ(X). Here **any** checked object
  expression in the extended context works. The two β paths
  give equivalences by E. Use F over iN, or S for the total.
  This includes both Gray function objects and all specified
  pullback steps, without having to decide naturality.
* For lists and binary trees iterate respectively
  e⊔(A×–) and e⊔(–×–) from ∅. A sequence with transitions
  is obtained by recursion on the telescope of two stages and
  their arrow, applying the polynomial to that arrow. Form its
  telescope by the coequalizer of identity and shift on Σᵢ Xᵢ.
  Maps out are sequences with one path per step. A product
  with a fixed object preserves this construction. For two
  varying factors, take the two telescopes successively and
  restrict to the diagonal. The inverse extends a cone at
  (i,j) by the two transitions to max(i,j), then the diagonal
  leg. The two edge laws use the corresponding diagonal path
  when max increases, and identity otherwise. The square law
  is the comparison of those two paths by composition of the
  transitions. In the reverse round trip use the given squares
  to slide the horizontal segment past the vertical segment,
  one square at a time by N induction. This is exactly the
  path data of an iterated telescope cone (two edge laws and
  the square between them). Thus the polynomial preserves the
  telescope. Lists also have the formula Σ_(m:N) A^m, by
  splitting off the empty and the first letter and using
  recursion with one law per m. Hence the list endofunctor
  preserves telescopes by the finite product argument and
  interchange of sums. Iterate that functor for finitely
  branching trees.
* To check initiality write i_n:X_n→X for the legs, and
  s:PX→X for the shifted legs by preservation. For a:PZ→Z
  the desired maps with law are h_n:X_n→Z with edge paths
  and paths h_(n+1)=a P(h_n) compatible with the edges.
  First contract the h_n and the latter paths by dependent
  recursion, starting with the unique h₀. Then contract the
  edge paths with their square paths by the same recursion,
  starting at the initial source. This checks the space of
  maps, including the path witnessing the algebra law.
  For induction take the unique algebra map to the total.
  Its projection is the identity by that same contraction.
  Transport along this path of algebra maps gives the section
  with its laws, also for N and the integers. The usual
  arithmetic uses iteration of successor and then of addition.
  For negative iterations use subtraction. Unit, associativity
  and distributivity follow by the same induction on the
  iterated argument, cancelling the step on the negative ray.
* Dually start at e and form the equalizer of identity and
  backward shift on Πᵢ Xᵢ. Use P(X)=A×X or
  Σ_(a:O(A))[iE_a,X]. In the second case A is a set. A point
  of the tower of labels is one label with a contractible
  sequence of repetitions (P), also on mapping spaces with
  maps to A in place of labels. Over a fixed label exponentials
  preserve the limit by currying. More explicitly for a test
  W→A split W by S and take the product over a of the maps
  from W_a×iE_a into the tower. For streams the constant
  factor likewise has constant tower with limit A. Thus
  P preserves this limit. Reverse the two contractions above
  to prove finality. A coalgebra on N with label n and next
  state succ(n) gives the stated stream. Two maps from a
  coalgebra agree by the contraction, including after pulling
  back to a common coalgebra relating their states.

**W29, W31, W32, W40 (F,P,D,E).** A predicate P_x given
as a small proposition or the points of a propositional object
yields S=Σ(x:O(C))P_x. Use the first projection in F.
Membership is equivalent to P by J and elimination into a
proposition. This covers, for instance, the equation of the
two products of a monoid after swapping the factors. The
family version of F with v_k=F_k is W40. Lift v itself to
get j and use local fullness for its hom formula. For W31
use a singleton and take the core. Fullness on paths of
classifying maps follows from the restriction equivalence
and propositional membership, and paths of families over
spaces are equivalences by F and E. For W32 use the same
construction with N and Fin(0)=∅, Fin(n+1)=Fin(n)⊔e
by W26. This allows a varying cardinal and needs no bound
on it. For ordinals replace that succession by adjoining
an interval at the last vertex, starting at e. W24 below
computes the resulting chain. Functors between finite chains
are monotone maps with the pointwise order by the category
calculation in §5. K¹ retains their maps and just the
invertible higher cells, giving the simplex category.

**W23 (F,L,C).** For a finite pushout first put all the
piece families in one full image. Their gluing equivalence
becomes a path of diagrams there. Apply the pushout property
and restrict U. To compare any two answers enlarge the list
by both proposed families, and use uniqueness of the pushout
lift in that image. This gives a contraction over the
original data, since lifting membership proofs are propositions.
For maps, multiply the indexing pushout by I. By closure it
is again a pushout. Fix the two ends by pullback. Repeat with
Dʳ and its boundary for higher cells. Thus the comparisons
along the indexing arrows are invertible **with their given
data**. Iterate over attachments for finite colimits. In
particular an edge is Edge(X,Y), so gluing a finite graph
takes exactly the vertex objects and edge functors. At a
loop made invertible use the path of ⋆ from the inverse data.
This gives the integer family on the circle.

**W27, W28 (K,F).** Extend e at a along a:e→C. Write Y_a
for the result and u for its generator. K identifies Y_a(b)
with H_C(a,b) by action on u. Composition of action identifies
the induced action on a morphism with postcomposition. Thus
this is a definition of the covariant representable, including
its functorial data. K at a identifies Nat(Y_a,F) with F_a
by evaluation at u, since Nat_e(e,X)≃[e,X]. On arrows the
inverse transports the selected element. At arbitrary f use K directly. These are equivalences of objects, so the cells
and preservation of invertibility are included.

**W24, W21 (F,K,L,C,D,P).** Fix a vertex v. Use W23 to make
the path family, starting at v. For a finite graph the fibre
at w is the space of lists of composable edges from v to w,
made discrete by i. More explicitly form the finite set of
vertices and edges by sums of units. Recursively form sets
of length n paths ending at w, with the empty case v=w
and the next set a sum over edges z→w of the preceding set
at z. Sum over N. Append is transport. For any family F,
a map of families to F is a value at each word and a path
for each append edge to its prescribed transport, by W23
and L. Over a value at the empty word this contracts by P,
one independent new value with path for each nonempty word.
Thus the family and Y_v map to each other preserving the
generator. The same contractions and W27 identify the
composites. This only requires the map-space calculation,
since inverse family maps evaluate to inverse functors.
It identifies composition with concatenation by extension
from the generator.

For m circles take lists in the finite signed alphabet with
no adjacent inverse pair. Append cancels the last letter
if necessary. This is a permutation with inverse append of
the opposite sign by the two cases. A family map needs one
path for each positive generator at each word. Reindex these
paths by **nonempty reduced words**. An edge that lengthens
uses the new word. An edge that shortens uses its old word,
and the path is turned around and transported by the inverse
permutation of the target fibre. This is a bijection of edge
indices since the last signed letter records exactly which
case occurred. Over the root the data again contract by
length recursion. Hence the loops are reduced words and
composition is reduced concatenation. At m=1 one can instead
use the integer shift and W11. Translation by an integer
commutes with the shift, so the generator calculation gives
addition.

For a pasting tree it remains to justify the enriched edge
calculation in the suspension. Use the following finite
shape observation. For a string of suspensions of trees
P₁,…,P_l the hom from i to j is empty for i>j and otherwise
P_(i+1)×…×P_j. A way to put this calculation into syntax is
given in §5. Its dimension conclusion then follows by induction
on the tree and W18–W19. The graph calculation already proves
the graph clause, since every object is merely a vertex by
the generator argument and the path sets give T₀ on homs.

**W25 (D,F,P).** Put Q=T⁰(coeq(R⇉X)). To prove the reverse
implication fix x. Form the full image of the family y↦iR(x,y)
and take its core. This core is a set because equivalences
between propositions are propositions, by F and E. The
classifying map on X identifies related elements by symmetry
and transitivity, hence descends to Q. A path qx=qy therefore
transports reflexivity to R(x,y). In the other direction use
the coequalizer path. No object classifying arbitrary
propositions was used. For fractions take positive denominators
and the cross multiplication relation. Reflexivity and
symmetry are immediate and transitivity cancels a positive
factor, by integer induction, giving precisely equality in
this quotient.

## 5. From squares to diagrams

**Finishing W21 (C,F,K,R).** Write a string of suspensions
with vertex objects X_i in a target V. Its maps are exactly the
maps P_i→H_V(X_(i−1),X_i), by C and the pushout property.
This works for families as well. Indeed put all the X_i in
a full image, then use its hom formula and W23. In comparing
with any other diagram enlarge the image. On a finite tree
the vertices suffice for membership. This follows by induction
on its Steiner basis, lifting the entire generating diagram
through a full inclusion on its vertices. A generator of
positive dimension lifts by taking successive hom fibres of
the fullness equivalence, with its already lifted boundary.
Equivalently apply the pushout generator argument to the
globes. This proves the assertion also for P_i⊗I, a finite
Steiner shape.

A map of families consists of maps h_i:X_i→Y_i and paths
`h_i α_i = β_i (1×h_(i−1))` on P_i×X_(i−1). To verify
this, repeat the map calculation with target [I,V], taking
fibres at the two given diagrams. Apply R and curry. This
explains why one path of **maps** on P_i suffices, rather
than one path for each object without naturality. Starting at v give
the earlier vertices ∅, v the point, and each subsequent
vertex the product of the preceding value with the next
P_i. Use the product identity as transition. By the map
formula, the space of maps into any family with prescribed
value at v contracts. Before v maps from ∅ are unique,
and after v each next map comes with its path to a given
one. W27 now gives the hom formula of §4. In particular
O(I) is the discrete two-element space by E, including the
uniqueness of its vertex loops.

**W8 (L,F,R,G,E).** Write f:A→B. In the pullback of [I,B]
along f×1 take the full image of the given triples
(g_b,b,ε_b). Call it P. Include the universal property as
a predicate instead if desired. It is invariant under paths.
The projection P→B hits every object. By R its hom over
u:b→b′ consists of v:g_b→g_b′ and a path
ε_b′ f(v)=u ε_b. More precisely the hom object is the
pullback of H_A(g_b,g_b′)→H_B(fg_b,b′) along precomposition
by ε_b. Its first map into that base is an equivalence by
hypothesis. This proves full faithfulness on the generators,
hence everywhere by elimination into the proposition bi.
W5 gives an inverse. Read g and the pseudo counit ε from
it, with the required path at each given triple.

Here is the promotion to the unit, to ensure coherent
naturality even when A is unbounded. The same square
calculation gives the following equivalence over A×B.
```
( a,b, v:a→gb )  →  ( a,b, w:fa→b ),   v ↦ ε_b f(v).
```
These are pullbacks of the **cartesian** arrow objects.
The map is composition of pseudo transformations. It hits
objects by hypothesis. For two triples the hom over the
two endpoint homs is the path pullback comparing the two
composites, by R. The right comparison diagram is obtained
from the left by the equivalence
H_A(a,gb′)→H_B(fa,b′), with the naturality path of ε
on H_B(b,b′) from R applied to B→[I,B]. Thus it is
an equivalence on homs, by pullback pasting. Apply W5.
Mapping W into this equivalence and fixing the two legs gives
the equivalence of spaces of pseudo cells for any a:W→A
and b:W→B. It commutes with restriction. Lift id_f to
η:1→gf. The comparison is one triangle. The images of
gε followed after ηg and of id_g agree by naturality of ε
and that triangle. Lift this path for the second triangle.
This proves the version with pseudo cells, without assuming
that a choice made at each point is a functor.

**W35 (C,R,L,E).** The inverse transpose is w↦g(w)η.
The triangles and pseudo interchange prove the two inverse
laws. For the hom-object form the maps are composition
with η and ε after applying the functor, with inverse paths
by R on the relevant hom objects. Compose the transposes
for composite adjunctions. Right adjoints represent the same
functor of a, so the transpose of the other counit gives a
pseudo comparison, with inverse the reverse transpose by
the triangles. The comparison g on homs followed by
transposition is precomposition by ε_b. Thus full faithfulness
is equivalent to all ε_b being invertible. In the reverse
Yoneda test take the target first fg b to obtain a left
inverse and then b to cancel and obtain the other law.
Apply W6. For limits transpose a cone
Δa→gD to fΔa→D by these same operations on diagrams. This
works with an extra parameter and fixed boundaries, giving
the universal cone after transposing its apex map. Reverse
for colimits. Finally send α:L′f→gL to
`fU → U′L′fU → U′gLU → U′g` by η′, α and ε. The reverse
is `L′f → L′fUL → L′U′gL → gL` by η, the given cell
and ε′. Pasting cancels one triangle of each adjunction.
All swaps here take place on cartesian products.

**A diagram lemma for categories (C,D,F,G,K,L,R).** For T₁
target V, a pseudo transformation between functors D→V is
a family of arrows commuting with all arrows of D. A functor
is an object function and maps on arrows preserving units
and composition, with transport on object paths equal to
the given arrow action. Here are construction details so that
ordinary elementwise arguments can be used inside the rules.

First [I,V] is T₁ by R, since pullbacks of sets are sets.
For any A the arrow space between functors into V is a set.
One way to check the needed assertion without presupposing
the lemma is to present the **source category** as follows.
We only need the lemma for T₁ sources D (for an arbitrary
source replace it by T¹D when mapping to V or [I,V]).
Form P from iO(D), adjoining an edge for every arrow
indexed by the space Σ(x,y)O(H_D(x,y)), using its product
with I. Impose unit and composition by paths for every
object and composable pair. In detail a relation between
two parallel edges in P is imposed by pushing out their
parallel pair of globes along the fold to a single globe,
using their shared endpoints, with the indexing space
multiplied throughout. The lift identifies the edges
**at those ends**. Then take T¹. There is a map p:P→D
by the indicated data, writing P for the reflected object.
Transport on object paths is automatic from the unit law
and J. Every point is merely a vertex by the generator
argument. For the reflection step the full subobject on
the old vertices stays T₁ by fullness.

By construction maps P→V are exactly the stated data.
Maps P→[I,V] show that transformations between these
diagrams are the stated commuting arrows. Indeed R determines
the arrow on each edge by a square, uniquely if the equation
holds, and the unit and composition laws hold by projection
since the square witnesses are propositions. It remains to
prove p an equivalence. For a vertex x use the set family
at y given by O(H_D(x,y)), with the evident postcomposition.
This is a family on P by the presentation, lifting to the
bounded image of these sets, which is T₁ by F and W20.
Compare it with Y_x on P. That family is also set-valued
because P is T₁, so **both** lift into a common T₁ target.
Maps from the displayed family to either one are determined
by the value at id_x, and every value works. For an arrow
v:x→y the value must be transport on the generating v
of the chosen value. This assignment commutes by the
composition relation, and equality of assignments follows
by function extensionality into sets. Hence it is equivalent
to Y_x, by W27 and the two generator-preserving maps.
The comparison out of Y_x is H_p: it sends id to id and
commutes by functoriality. This proves full faithfulness,
and W5 applies. Here the hom action of Y_x on generators
is identified by K and the action composition law.
The reduction to T¹A in the transformation calculation uses
the pullback of the two endpoint tests on [I,V] and V.

Here is the additional check that [A,V] is T₁. Write
V₀=V and Vᵢ₊₁=[I,Vᵢ]ᵣ. All these are categories by
G's finite cylinder row, and agree with the cartesian
exponentials by W33, since all mixed dimensions are at
least two. In the recurrence in W20 the comparison
R₁(Vᵢ)→R₂(Vᵢ) by collapse is an equivalence. Both are
categories by that same row. To verify it on objects
and arrows use respectively e and I as test objects.
Via W33 the tests compare diagrams out of D² and I
into Vᵢ or [I,Vᵢ], so are equivalences by T₁. This
suffices for W5 since the homs are sets. Now induct on
r≥1 simultaneously for all i:N. In the recurrence compare
r and r+1, using the preceding equivalences on both
Vᵢ and Vᵢ₊₁. This gives collapse equivalences
R_r→R_(r+1) for every positive r. The family Vᵢ with
its T₁ evidence is formed by large recursion. Thus
all positive globe spaces of [A,V] reduce to its arrow
space by W33 and currying. Its homs are groupoidal by
the probe criterion and their points are sets by the
map calculation. This finishes the diagram lemma.

**W36 (W8, W35, diagram lemma).** Apply W8 to the diagonal
into [J,C]. Its universal arrows are exactly the supplied
limit cones. For the Kan formula take the chosen colimit
L_b of (a,u:fa→b)↦d(a). For v:b→b′ the leg at (a,vu)
defines L_v by restriction and the colimit lift. Uniqueness
gives units and composition, so the lemma makes L a functor.
A cell L→h restricts at (a,id) to d→hf. Conversely use
h(u) after the given component at a as the cocone leg.
The comma equations give compatibility, and testing on the
legs gives naturality and both inverse laws.

**W37 (W9, diagram lemma, W5).** Arrows between algebras
are exactly the commuting arrows by the lemma applied to I,
or the same calculation on the action pullback. The free
algebra on x is (Tx,μ_x), the transpose of h:x→y is
a T(h) for action a, and restriction along η_x reverses
it by the two laws. Take W29 on the mere image of these
free objects. The comparison for F ⊣ U is d↦(Ud,Uε_d).
For an action a:Tx→x coequalize
`FTx ⇉ Fx` by F(a) and ε_(Fx). Its image splits with
quotient a, section η_x and extra section η_(Tx) for μ_x,
using Ta η_(Tx)=η_x a. Thus the preserved coequalizer
identifies the underlying object with x. The identification
is algebraic by testing the action equation after T of the
quotient, a split epi. Applying this construction to the
comparison at d gives a map to d by ε_d which becomes
an isomorphism, hence is one. A map of actions induces a
map of the pairs, hence of quotients, with the given
underlying map by the same epi test. These assignments
give inverse functors by the lemma. If existence of the
coequalizers is given merely, their universal data are
contractible when inhabited by uniqueness of representing
objects and E. Conversely forgetful reflects isomorphisms
by conjugating the action law. For a U-split pair take
the split quotient downstairs. It is preserved by T and
T², so the action descends uniquely along the T-image
and its laws can be checked before the corresponding split
epis. This creates the required coequalizer.

**W38 (F,K,L,R).** The pseudo collage is the pushout of
A×I at its target along f. The construction therefore
tests against arbitrary targets. By W23 and common images
a family is P on A, Q on B and a family map `t:P→f*Q`.
Maps are two maps and a commuting path. To see the last
clause curry a map on the cylinder to a square in the
cartesian diagram category and apply R on points.
For source ia use (Y_a,Y_(fa),t) with t corresponding
to id_(fa) by W27. A map out to (P,Q,u) is p in P_a,
q in Q_(fa) and a path u_a p=q, hence just p. For
source jb use (empty,Y_b,unique), giving Q_b. W27 and
the two comparisons fixing the generator identify the four
homs, including the maps on the two diagonal homs induced
by i,j. In particular the empty corner has the stated
orientation. This argument does not truncate the collage.

**W39 (W35, G, L).** Write R for the fully faithful right
adjoint. Extend h by hR. Its restriction compares to h by
hη, invertible by W6 since Lη is. The other comparison is
the counit. These paths act on the spaces of maps, giving
the restriction equivalence. For the product claim curry
into [A,X] and apply W6 there. Thus precisely
the arrows at every parameter object have to be inverted.

**W45 (O, F, K, diagram lemma).** Use Fam(Cᵒ). For a
category the arrow spaces reverse and composition reverses
by the composable pair pushout and reversal of I. Its
opposite is still a category by the tests in G applied
to O's equivalences on globes and their boundaries.
Use W23 on the reversed colimit, preserved since applying
O twice is equivalent to the identity. On a finite
context reverse the generating maps by the globe
comparisons, carrying coherent identifications by the
action on their paths. This works for colimits in Cat_ω
even if a colimit in ordinary categories would differ.
Apply W27 there. For the hom family choose a common
bounded image V of the hom sets. Send c to the lift of
Y_c in [C,V]. An arrow d→c gives the map Y_c→Y_d
by W27. Units and compositions follow by evaluation at
identities, so the diagram lemma supplies Cᵒ→[C,V].
Evaluate and restrict U. This is a single family with
the required actions.

**W41 (F, R, L, W29, diagram lemma).** Let V be the
bounded image of the single set M. Build the category
of M-actions on its fibres.
An explicit construction avoiding any dependent limit over
V uses the following slightly bigger list. Include M and
M×M and M×M×M in a common image B of sets. On V there
are functors into B sending X to X, M×X and M×M×X.
On maps take products. Existence follows by the diagram
lemma, with the maps on homs supplied by F. Use the
pseudo comma with common source V to give a map M×X→X
and impose the two action equations by taking the **full
subcategory on the objects satisfying them**. R gives
exactly the equivariant maps. Take the full image of the
regular right action. Its endomorphisms are left
multiplications, by evaluation at 1, with their correct
composition. This gives BM with mere coverage, and for
a group all arrows are invertible. A category with that
property is a groupoid by G.

For clarity about actions on arbitrary sets, restriction
of functors BM→D, D a category, is equivalent to giving
d with a monoid homomorphism M→End(d). Here is a way to
avoid choosing a path from the regular action to every
object. Form the presentation of the diagram lemma with
one point, M edges, and the unit and multiplication
relations. The identical representable calculation there
gives hom M at the point (the test family is the regular
action by postcomposition). The map from the presentation
to BM is fully faithful by that calculation and hits
every object merely, hence is an equivalence. Apply this
test in the bounded image of the chosen set, or in a
common image for two actions. The map calculation with
[I,D] gives the equivariant maps. Every set family on BG
is covered this way by mere coverage of the basepoint.
This proves the asserted correspondence, also on paths.

**W42–W44 (P,D,E,S,F,W41).** For a connected space X
with point x, every y is merely joined to x. For example
apply the W25 predicate argument to ∥x=y∥ indexed by X,
factoring its classifying map through set truncation.
More generally
```
      ∥x=y∥₀ ≃ (|x|=|y| in ∥X∥₁).
```
To construct the inverse, classify the family y↦∥x=y∥₀
in the core of its bounded image, a 1-type by W20 and
fullness. Extend over ∥X∥₁ and transport the identity
code. Decoding is ap of the unit followed by set
elimination. To make decoding over *all* truncated points,
use dependent elimination there into functions between
sets. One composite is the identity by path induction on
the truncated space, the other by set elimination and J
in X. Composition agrees by J. This proves the loop
identification, including multiplication.

A pointed connected 1-type Z is BG for its loops. For
example use the one-point presentation of W41, mapping
its edges to the loops, and apply W5 with the computed
homs. Thus pointed maps X→BH form the set of group
homomorphisms π₁X→H by truncation and that presentation
(the identification at the point is part of the fibre).
For W42 take a basepoint in the middle space and the
induced points on both sides, including the gluing path.
The pushout is a space by W13 and connected by the
generator argument and connectedness of the pieces.
Pointed maps out form the pullback of the pointed map
spaces: take the fibre of the unpointed cone over the
value at the common point, transporting the other value
along the gluing path. This gives exactly the pushout
test in groups, naturally in H. This is the based
statement. Connectedness alone supplies only mere points,
so no canonical global basepoint is selected.

For W43 a set family factors through ∥X∥₁ by the same
core of its bounded image. Do this for two families in
one image to compare their paths. By W41 it is a G-set
for G=π₁X. With a marked element z, connectedness of
the total says precisely that every element in the
base fibre is merely g·z. Indeed paths in a sum are
a base path and the equation after transport, and
transport into a set factors through set truncation.
Use mere connectedness to reduce the other fibres to
the base fibre. Take the stabilizer of z. Conversely
take G/H with the identity coset, the quotient by
g⁻¹g′∈H. Effectiveness gives the stabilizer H. The
orbit map out of this quotient is injective by the
same calculation, and its fibres are propositions
merely inhabited, hence contractible. Transport gives
the inverse on pointed coverings. A pointed equivariant
automorphism fixes the entire orbit, so there is no
residual automorphism in this classification.

For W44 put T=Σ_(y:Y)∥fib_y(f)∥ₙ as a space, using
the groupoidal instance of D, and send x to the unit
in its fibre. For each space X the unit X→∥X∥ₙ is
n-connected. For a fixed t in the target a map out of
the fibre at t into an n-type Z is a dependent function
on X into (|x|=t)→Z. Extend it uniquely by dependent
truncation elimination. J now identifies it with Z.
Taking Z to be the n-truncated fibre and the point
shows the truncated fibre contractible by the universal
property. Apply this at each y. This includes n=−1
and gives the stated fibres of the second map by S.

**W46 (F,G,L).** The map to the constant terminal
family is induced by the unique arrow to e in every
fibre. To construct it, include e in a common full
image V. It is terminal there by the hom formula.
A simultaneous transformation to it can be constructed
as follows. Take the cartesian comma of the identity
on V with the point e. Its projection hits every
object and is fully faithful by R since the maps
into e form terminal hom objects. Its inverse supplies
a transformation on V, which restricts to the given
diagram. It is pointwise invertible, hence invertible
by W6. Pass to totals by F. For the terminal family
the total is B×[e,e]≃B, and transporting its section
back gives the requested section.


## 6. A rule for the open term, including its side condition

### N. Comparing structures

This rule binds a **term**. Allowing a variable for an arbitrary
choice at each object would be unsound.
Here is a finite way of generating the input telescope of
comparisons, without a coherence test on an infinite family.

A carrier expression is X, a fixed object over Γ, or a finite
product of these. Use the chosen product maps of L. A structure
list S over X consists of maps from carrier expressions to X,
and invertible cells between composites as in §3.5 of the
question. Include a Tₙ(X) entry optionally. In writing the
composites allow identities, fixed maps, projections,
pairing, composition, the structural comparison paths,
previous laws, and their pasting (inverse, concatenation,
whiskering, transport and iteration on paths). Read invertible
cells as paths by E, including iterated ones on parallel
boundaries. For the latter convention use the equivalence
on path spaces of the inclusion of the invertible components.
A directed cell between arbitrary functors that is *invertible
in the lax hom* also gives a path of maps by E and L. Thus
no extra naturality hypothesis on terms using lax cells is
introduced. The restriction is on S only.

Given f:X→Y and structures s,s′, form the telescope Comp as
follows. This description by the arrow category is a finite
product and path algorithm.

1. Replace X by (X,Y,f), a fixed object by its identity
   arrow and a product by the product arrow. An operation
   m:P→X has comparison a path fm=m′P(f). In general a
   square between arrows p and q is the telescope
   `(u,v,c:qu=vp)`. Pair squares by the product
   contractions, project by the projection laws, and
   compose by pasting their paths in order, reassociating
   by C. Identities and fixed maps use the unit laws.
2. For a path law take a path of squares with given
   paths at the two ends. Precisely, for any decorated
   telescope (a,b,c:R(a,b)) the next decoration on
   p:a=a′, q:b=b′ is
   `transport_R((p,q),c)=c′`. Repeat this formula for
   higher laws. The actions of inverse, composition and
   transport of paths are obtained by J, reflexivity case
   reflexivity, with the computation paths of J on the
   two ends. For structural comparisons of composites
   use the same pasting on squares. Equivalently compute
   the path in the telescope of squares and take its
   last component. For associativity this is the two
   orders of concatenating the three whiskered paths,
   joined by path associativity with C's associators.
   For a product comparison map into the contraction
   of the two projections. Thus this procedure requires
   only paths in already formed types.
3. A T entry has no comparison. It is a property at
   both carriers. The syntax in steps 1–2 is a freely
   generated list of operation and law letters. For an
   arbitrary extra path between expressions require
   its own decoration. No test guesses that such a path
   is canonical.

Equivalently one may supply a diagram of structures on
the span with centre X and legs id and f. The first leg
uses the reflexive choices above. The input grammar is
decided by parsing products and these pastes, checking
fixed subtrees over Γ, then checking the resulting finite
telescope. The rule is
```
Γ,X:⋆,s:S(X) ⊢ t:O(X)
Γ ⊢ X,Y:⋆, s:S(X), s′:S(Y), f:M(X,Y), h:Comp(f;s,s′)
─────────────────────────────────────────────────────────
Γ ⊢ nat_(S,t)[X,s,Y,s′,f,h] : f(t[X,s]) = t[Y,s′].
```
In the second line all entries are supplied terms, with
the parameters of Γ understood. Form the head in the
generic parameter context and substitute as in §1.
The binder t ranges over **all** checked terms, including
terms containing N. In particular there is no demand for
covariance of its intermediate types.

## 7. Why N is sound

The following argument is at the same rule-by-rule level
as §1.3 of the question. It is important to check this
rule in a class of models closed under adding a span.
An arbitrary equivariant choice on the space of structures
need not pass this test.

Let J be a product of finitely many copies of
`Λ=(0←*→1)`, including the empty product. Use internal
objects of the diagram category of spaces on J. Concretely
at stage j all data are read over the **future**
J_j={k≥j}, with arrows going forward. A category at j
is a diagram of categories on this future. A family on
A is a diagram of families F_k on A_k with maps
`F_k→A_kl*F_l` over each transition, with coherent
composition. In particular the transition maps of
families need not be equivalences. The space of such
data uses equivalences as paths. Map types are spaces
of maps of diagrams on the future. A term in context
is a compatible section. At a maximal stage this is
exactly the specified model.

We need two compatibilities. Restrict to a future, and
extend by making the data **constant in one new span
coordinate**. The interpretations commute with both,
including their comparisons. Here are the checks. Use
the evident coherent maps of limits and colimits
throughout. These maps are characterized by their
projections or injections. Merely picking unrelated
equivalences of the answers would not suffice.

* P is the dependent calculus of spaces in a diagram
  topos. Σ and paths are computed at a stage. Π is
  sections over the future category of elements. For
  data constant in the new coordinate this adds a
  contractible future with initial object to the
  limit. For a large codomain such as ⋆, a section
  assigns diagrams over futures with **restriction
  equivalences**. With a constant domain this is
  equivalently a diagram indexed by the category of
  elements of the domain. Extension of the given
  section repeats it in the new coordinate. One
  does not assert that *all* large objects on the
  extended future are constant. The same description
  verifies J, and sums and N use the stagewise
  constructors and recursions.
* C uses the tensor pointwise, and shape diagrams
  constant. L uses pointwise colimits, finite limits
  and sums over the space at each stage. The right
  adjoints are **not** pointwise. At j the right
  adjoint has maps from Z given by compatible maps
  from Z times (or tensored with) A_k into B_k
  on J_j. Concretely use the end with terms
  [A_k,B_l] of the appropriate handedness over
  arrows k→l of the future. This formula follows by
  expanding the mapping space of diagrams as an
  end. It commutes with restriction and adding a
  constant coordinate, by contractibility of the
  added indexing category of arrows. When the
  input is a constant shape it gives the pointwise
  cotensor. This proves compatibility of C and R
  by computing their fixed-shape comparisons at
  each stage. Completeness for objects in E uses
  equivalences of diagrams, and for arrows uses
  the pointwise hom and equivalence data.
* S is pointwise total and fibre. The hypotheses
  of G test every stage, because the bound points
  range over every future and D(r) is constant.
  For example a map at k from D(r) to A_k gives a
  map on J_k by following all transition arrows.
  Thus the mixed test gives pointwise factorizations.
  They assemble over arrows and all strings since
  the factorization spaces are contractible, also
  for composites to later target values. D cuts are pointwise by
  the same mapping-space end argument with
  truncated source or target at every stage.
  In particular the recursive predicates and
  the finite cylinder test hold stagewise.
* F over iS is exactly the description of a
  section into ⋆ above. For its large full image
  it would be incorrect just to form the full
  category of the stage fibres. At k take as
  generators the **whole diagrams** v_s on J_k
  for s:S_k. Between v_s and v_t use the end
  of [v_s(l),v_t(m)] over arrows l→m in J_k.
  Compose by composition of compatible maps.
  This is the full subcategory in the cartesian
  enriched diagram category, completed, with
  transitions restriction. It is small by
  smallness of S and of the ends. Evaluation at
  k gives the family there, with the transition
  maps of the generators. A map into this diagram
  gives the prescribed family. Conversely, at
  a:A_k follow a and the family over its whole
  future. This gives a functor from A_k into
  the category of diagrams on J_k by the given
  family transitions. Its values are merely
  equivalent to generators by precisely the
  internal hypothesis at k. Fullness gives
  contractible factorization and hence all
  comparisons on restriction. Evaluation and
  following forward are inverse by the cone
  identities, also on paths. The end formula
  proves internal fullness and compatibility
  with a new constant coordinate. The small
  full image uses the ordinary stagewise full
  image. Edge and act are evaluation and action
  on these same diagrams.
* K extends pointwise on the stages. Along an
  arrow k→l the transition out of Lan_(f_k) E_k
  into the restricted later extension is the
  transpose of the given transition followed
  by the later unit. This prescription composes
  by uniqueness including higher comparisons.
  More explicitly the terms of the mapping end
  are maps at k into restrictions of targets
  from l, to which the stagewise adjunction
  applies. Naturality in these arrows follows
  from the transpose prescription. This verifies
  the internal comparison on enriched homs.
  The free family clause uses the pointwise
  hom of the base. O is pointwise reversal.

Finally argue by induction on syntax **simultaneously
for all J**. For N apply the interpretation of the
strictly smaller body at J×Λ. Extend Γ constantly
along Λ and insert the graph span X←X→Y of f.
Products of the carriers are pointwise. A structure
map on this span consists exactly of the two endpoint
maps, the centre copy and the two squares. Choose the
reflexive first square and use h for the other.
The path-of-pairs formula is precisely the next
matching condition on this span. Hence the laws
also paste, and T holds at every stage. The result
of t is a point of the span. Its two legs identify
the image under f of the left point with the
right point. Restriction to the two maximal
endpoints identifies them with the interpretations
of the two literal substitutions of t. This is
the required path. It is natural in instances.
Restriction to a future commutes with graph
formation, and adding another constant coordinate
commutes by exchanging the two independent span
coordinates. The induction therefore proves the
two compatibilities also for the new term.
This proves N without supposing that every function
of the space of structures has such a path.


## 8. Conditional canonicity

The following is a relative result. I have not proved the two
gluing hypotheses below for this syntax. In particular the
span models of §7 have semantic data at **both** ends. They
do not by themselves prove anything about existence of a
syntactic path.

Here is a precise sufficient pair of hypotheses. They also
specify which version of a syntactic realization would do.

1. **Syntactic realization.** There is a model of the displayed
   rule tables on contexts of syntax with a closed-section
   functor Γ to spaces for types and to Cat_ω for categories.
   At a closed type T the points of ΓT are represented up to
   paths by closed terms, and a path between two represented
   points gives a term of their path type. There is a natural
   comparison O(ΓA)≃ΓO(A) respecting application, and the
   realized map of a compound expression agrees with its
   syntactic action. Require these comparisons in all finite
   span diagrams of contexts, coherent for restriction,
   constant extension and exchange. This asks for a
   presentation by terms and their iterated paths. It makes
   no claim about which components any type has.
2. **Closure of the gluing.** In the comma construction over
   this realization use (T,R,r:R→ΓT) for a small type and
   (A,Z,z:Z→ΓA) for a category. A displayed element over t
   is a point of the fibre at Γt. Use the induced comma
   diagram construction for families (a family over Z,
   with a comparison to the realized family over ΓA).
   Require the following model structures over the syntactic
   projection, stable under adding a span and restricting
   to its ends.
   * Paths are paths upstairs over the given paths. Σ uses
     pairs, Π uses compatible sections, and O uses O(Z).
     Empty, unit, binary sums and N upstairs are the usual
     ones in spaces with structure maps induced by their
     syntactic constructors. In particular the map from the
     ordinary naturals sends m to Γ(succᵐ zero). These
     are specifications of **objects and maps into** the
     realization. No surjectivity is assumed.
   * The categories and families in this comma construction
     admit C, E, L, S, D, G, F, K, R and O over their
     specified syntactic operations, with the indicated
     universal comparisons, and P's dependent elimination
     into these sorts. For S the value of i on a displayed
     space must have the displayed space as its objects by
     the displayed unit. Equivalently check each displayed
     equivalence by contractibility of its relative fibres,
     including the hom action of a bounded image and the
     free-family comparison of K.
   * Graph spans in the comma construction project to the
     graph spans of syntax. Reading their two legs projects
     to the specified syntactic nat path. This last
     compatibility is needed even if there is another
     syntactic path with the same ends.

The difficult inputs here are representability of the syntactic
homs and the second bullet of 2, particularly closure under
bounded full images and the all-height tests. For example, the
ordinary product of two displayed inputs works by the product
comparison into Γ(A×B). For an exponential a mere exponential
of upstairs objects has the wrong projection. One needs maps
of the gluing, including the commuting comparison to the
syntactic evaluation. This is a substantive closure question.

**Proof under 1–2.** Interpret the identity variable assignment
of the initial syntax in the gluing. Equivalently do induction
on the finite derivation with a displayed substitution. Variables
project, P uses dependent sections and path fibres, the heads
use the structures in 2, and at N use the induction hypothesis
on its body at one extra span. The last bullet allows the
result to be taken over precisely the requested head.
Consequently every closed term has a displayed value over
it. For t:O(iN) this value consists of an external m and a
path from the realized numeral to Γt by the displayed unit.
Reflect this path by 1. For t:O(A⊔B), use the construction
as the indexed sum over two tags. S gives an upstairs tag
and a point over it. Its projection is represented by a
closed point a of that summand by 1, and the displayed
comparison gives a path Γ(in a)=Γt. Reflect it by 1.
Both conclusions are invertible cells by E. This proof
does not require normalization, decidable proof search or
a rule reflecting semantic truth.

## 9. Cost and remaining claims

The table separates costs even when the same notation
introduces them. A *syntax* reason means the statement in
this interface loses a type or an introduction form.
It does not exclude a different encoding. An *argument*
gives a specific separation or obstruction. An *estimate*
means I know no derivation after deletion. An estimate leaves
independence open.

| Input | Witness and deletion reason |
|---|---|
| P, paths, J and dependent pairs | W4, W12. Syntax for transporting dependent laws. A comparison between bare carriers has no eliminator on a later law without transport. |
| P, sections and function extensionality | W5, W26 and W43. Syntax for quantified input. Pointwise contractions would otherwise stop short of paths of sections (estimate). |
| P, empty, point and sum data with dependent elimination | W17, W22. The two disjoint cases are used to distinguish the tags. Ordinary universal products and sums alone admit the nontrivial Heyting algebra example of the question. This separates that fragment only. |
| P, N with large methods | W26 and the unbounded test in W33. A step between objects must return an object with comparison at the next index. Small recursion alone only returns points of a fixed small type (estimate). |
| C, planar maps and tensor | W2 and W10. Syntax for independent ordered inputs. Cartesian symmetry applied to the directed square would also give its forbidden reverse. |
| C, finite bases, shape maps and attachments | W1, W2, W13. The boundary of a tensor atom is in general a composite. A table of generators without the restriction equivalence cannot evaluate an input diagram (estimate). |
| E, the two completeness comparisons | W3 and W4. One turns an equivalence into transport at a carrier, the other into a path in a hom. The hom case cannot be instantiated with ⋆ as its target. |
| L, terminal and pullback | W9. Incoming representation including the specified path of the cone, used also to state H (syntax). |
| L, pushout | W13. Outgoing representation with an identified boundary. Sums of independent objects have no attaching path (estimate). |
| L, three evaluations | W10. The two orders impose opposite directed squares, while cartesian evaluation has invertible squares. They are one adjunction schema in the available slots. None of those distinctions supplies representability in another slot (estimate). |
| L and S, indexed sum and fibre comparisons | W22, W30. Formation of a total and recovery on each fibre and on a given total are the two sides of one equivalence. The universal property out of a sum alone need not give disjointness. |
| D, reflection | W14. The fold equations must hold in the result itself. Inverting arrows alone leaves spaces with higher homotopy unchanged. |
| D, right cut | W16. Reflection changes high cells by identifying them, the right cut retains their invertible part. The walking noninvertible (k+1)-cell distinguishes the two outputs. Derivation by another construction remains a possibility. |
| G, atom family and mixed localization | W33. At variable height the hypothesis needs actual probes. A factorization for all inputs without the mark fails on the directed square. The converse is the test on arbitrary domains, beyond naming the finite squares (estimate). |
| G, constant probes and joint detection | W5, W20. Identification of a space nerve and detection of an equivalence by that nerve are different directions. Without detection there is no step assembling equivalences in all dimensions (estimate). |
| G, dimension of the right globe cotensor | W18. Its external finite matrix proof does not bind an arbitrary internal height. This is a possible saving if uniform cellular induction can be derived (estimate). |
| F, family type, evaluation and restriction | W23 and W27. Syntax for a directed diagram with values in the external ambient. Point assignments alone cannot distinguish different monodromies. |
| F, space-index interpretation | W26, W30. A point-indexed construction must give a family over its space. Arbitrary directed domains would invalidate the rule. |
| F, Edge and action | W23 on graphs and W27. The former builds a single edge from a map and the latter acts on homs including their higher cells. A function on objects alone gives neither (estimate). |
| F, bounded full image and its local comparison | W29, W40. This is a single operation for two possible kinds of target, requiring a small parameter space in both. A bare universal diagram without fullness does not identify its homs (estimate). |
| K, enriched extension and value on a point | W28, W27. The former represents compatible maps, the latter identifies the free generator calculation with the specified hom. The general adjoint alone does not obviously compute this comparison (estimate). |
| R, cartesian square | W8, W21, W38. The cylinder restriction must compute an object of squares with its inherited composition. The point test on the walking square would only compute its objects (estimate). |
| O, reversal on objects, maps and globes | W45. Reversing a list of arrows does not transport a Cat_ω colimit against an unbounded target (estimate). |
| N, the open-term operation | The last requirement. Equivariance of a choice on the space of structures does not imply preservation by homomorphisms. For pointed sets one could semantically choose the other point when there are exactly two, and the given point otherwise. This fails on the inclusion into a three-element pointed set. The example concerns semantic choices, not a term in the smaller syntax. |

### What this changes and what remains open

Against the project's kernel summary, the comparison is
by role. The coherence and planar rules of §§2 and 8
become C and the marked comparison G (W1–W2, W33).
Contraction and the two-inverse rule of §4 become P and E
(W3–W4). The first and last structures of §6 are replaced
for the listed examples by L, D and the sequence calculations
(W9–W14, W34). N covers the particular open-term conclusion,
without claiming all the laws of a model binder. The family
and image calculations are carried by S, F, R and K
(W5–W8, W15–W32, W35–W46), with O for the reversed variant.
This comparison is confined to the requested results.
It establishes no interpretation of arbitrary user signatures.

The economy is in replacing signatures for first and last
models, separate gluing of objects and maps, and separate
classifying objects by small-space binding, one full-image
construction and extension of families. The price is real.
The language has dependent paths, external family declarations
and recursion returning declarations. In particular W40
is paid for by F. It would be misleading to count it as a
consequence of finite limits. Likewise K pays for the
existence of the Kan extensions and G for the Gray
localization theorem. This is a different basis, with no
claim that one can delete these operations from another
kernel without also changing its judgments.

The following points delimit the answer.

* This is a hand specification. Strictification of semantic
  substitution is excluded as in the question. The shape
  theorems and the marked tensor identification are imported
  mathematical results. The proofs using them assume the
  orientation fixed in the question.
* Canonicity depends on 1 and 2 of §8, including the
  comparison over the *chosen* nat head. Existence of that
  gluing has not been established here. The proof in §7
  concerns soundness, not those hypotheses.
* The deletion estimates are open as non-derivability
  questions. In particular a finite derivation of the
  dimension row from G's other rows, of the general right
  cuts, or of the hom computation in K would reduce the
  proposed basis. No lower bound across encodings is
  claimed.
* The optional pseudomonad generalization, Freudenthal
  and homotopy groups of higher spheres are outside the
  claims. The nonoptional statements above use the based
  interpretation of W42 and the cartesian interpretation
  of family maps throughout.
