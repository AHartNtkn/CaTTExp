# The split site as a model of the sheet

For [the limit obstruction](directed-universe-family-limit.md). This
note treats the semantic question left in §5 there. I use the
[inductive model and the current rule table of Theorem R](../../theorem-r-proof.md),
including the corrections to H4′ and the change from descent
packages to the single rule (effective). I work at the same
paper level as those results. In particular the result below
is **relative to the old soundness machinery**. I have not
mechanized this transfer or independently established those
earlier results.

**Relative independence theorem.** With the inputs of §1, let
F be the least family for the worked finite list at seed 1.
There is a closed ordinary first expression P′ with membership
proofs for all its fixed inputs such that neither membership of
P′ in F nor its negation is derivable. This remains true when
a proof may adjoin further screened family declarations. See
§8 for the expression and the two model evaluations.

The point of the site is that **every cover refines to a finite
disjoint partition**. This has two different uses. It makes
reflection preserve the finite tests for a lift. It also makes
a mere section lift an actual section locally on the basis and
then on the original basic open. Neither statement about the
kernel is being inferred just from soundness in a topos of sets.

## 1. Inputs and claim

Use the [sheet](../../../spec/kernel-summary.md) and the
[family proposal](directed-universe-family-carriers.md) with
[its finite admissibility checks](directed-universe-family-signatures.md).
For a finite proof take the large cardinal of the
[site](directed-universe-family-limit.md#2-the-site-and-the-jump)
and room for sufficiently many larger inaccessible bounds.
The ambient size includes the entire site. Write C for the
inductive category of ω-categories. Use these earlier results.

* The C results for the Gray product, the finite free shapes,
  the core, full image, cube detection and both sides of
  (effective), including the transition calculation in
  [single-rule soundness §2](../../descent-single-rule-soundness.md).
  Use finite-shape compactness in **C**, as in the
  [ambient calculation](../answered/invertibility-cores-exactness-r6-ambient-2026-12-22.md).
  In the limit description along finite-height cores, filtered
  colimits are computed on finite pasting probes. At finite
  height the Segal tests are finite and the equivalence test
  uses two inverses with witnesses in the preceding height.
  Thus filtered colimits preserve those tests and the core
  transitions. This is where the choice of inductive model
  matters.
* The interpretation and strict choice argument of Theorem R
  from its model hypotheses, including Theorem L, Lemma S,
  the strong diagram construction, the graph argument for
  (nat), and the [updated signature argument](../../s122-s123-metatheory.md).
  Use the [corrected accessibility argument](../../reviews/section-6-and-last-structures-check-2026-12-23.md)
  with parameters. The old presentation and rectification
  results are substantive inputs. It would not suffice to know
  only the truth of closed judgments in C.
* Use the [ordinary classifier theorem](../../directed-classifier.md)
  as a derivation from the sheet, and the small-presentation
  hypotheses in the [universe change argument](directed-universe-gluing.md#size-lemma-for-the-certificates).
  No small-presentation hypothesis about the special limit
  at κ is made here.

I claim that under these inputs the sheaves below meet the
model tests for **all** the rules, including further screened
carrier declarations. The construction is external. For
example an internal classifying family will be an object of
sheaves, whereas a context of the sheet is interpreted by the
usual external space of environments. The passage between
these two readings at generic points is checked in §6.

## 2. Reflection and the oriented category

Use the basis in the limit note, omitting the empty open and
interpreting sections there as terminal. Put

    A = Fun(basisᵒᵖ,C),     V = Sh(basis,C),     a : A → V.

For X in A and basic W the reflector is

    (aX)(W) = colim_R ∏_{U in R} X(U),

over disjoint finite basic splits of W, ordered by refinement.
A common refinement uses nonempty intersections. Refinements
subordinate to a fixed split are cofinal and are products of
the refinement systems on its parts. This proves the sheaf
condition, since filtered colimits commute with finite limits
in C. The arrows to any sheaf extend uniquely by the product
comparisons on each split, proving reflection. In particular a
is left exact, accessible and commutes with cotensors on
either side by a fixed globe. For the last assertion test on
globes. A tensor of two globes is finite cellular and compact.
The same argument works for a finite attachment of globes.
Arbitrary exponentials are **not** needed in this assertion.

The localization is monoidal. Its generating maps are the
coproduct of the representables of the parts to the representable
of W, copowered by generating shapes. Tensor with a representable
copowered by a shape. This intersects the partition with another
open and tensors the two coefficients, and so is still inverted.
Use the empty coproduct on an empty intersection. All coefficients
are allowed by colimit generation. Separate cocontinuity then
gives the assertion for all presheaves and all local equivalences
on either side. Thus tensor in V is reflected pointwise tensor,
the unit the constant sheaf on the point, and both residuals
exist. Products have the same description by left exactness.
The constant sheaf functor, reflection of the constant presheaf,
preserves colimits, finite limits and tensor.

For precision about Theorem R's presentation, use the full
oriented subcategory on the local objects of the strong diagram
category of the basis in C. Between X and Y its cells tested at
a free shape L are the maps of diagrams from X tensored with
constant L to Y, with the stipulated boundaries and gap. This
follows by the end formula for strong transformations, taking
the limit of the corresponding C tests over the twisted arrows
of the basis. Equivalently take that end of C-valued homs, with
composition by composition of compatible transformations.
Testing with L preserves the end. The comparisons for consecutive
insertions are those of the C tensor, and all associativity and
unit diagrams restrict from the diagram category. Reflection
does not change the tests against local Y. This gives the
oriented homs for V, including paths as equivalences, without
claiming that the set of sections at the whole site detects
equivalences. For a further R shape J the same construction
gives V^{(J)} with underlying category Fun(J,V). Interchange
the two ends to obtain the product law. Work one size up for
these large oriented categories. Apply the algebraic fibrant
presentation and compatible diagram replacement of R §§1–3
to this complete oriented category. This uses the general
presentation input in §1, not a choice of strict fillers
independently at each open. Equivalence intervals and their
contractions restrict since locality is invariant under
equivalence. These are the presentation and interval inputs
H1, H2 and H6.

In particular the free shape calculations, including the
relative comparison for (arrow), apply by constant sheafification
of the C comparisons. The planar composition operations use
the same tensor on represented inputs. Invertible cells use
the path spaces of this oriented category. Thus the coherence,
path transport and computation packages use the same fillers
of R, with the finite-shape equivalences just verified.

## 3. First, last and naturality

V and Fun(J,V) are presentable. Limits are computed on opens,
colimits by reflection. Tensor in the J direction is pointwise,
with right adjoints given by the usual diagram ends. A comma
extension X.N is a pullback over the fixed base along the
free fibration or its dual. Its defining walk and endpoint
tests commute with reflection. Before reflection this pullback
preserves colimits in the slice by the C linear-source result
on each open. After reflection it still does. Indeed for a
diagram over a local base, pull back its presheaf colimit first
and reflect, using left exactness with the other leg local.
This is the pullback of the reflected colimit. Tensoring on
either side preserves colimits. These checks also work at
each J vertex. They establish exactly the linear-source lemma,
including its slice qualification.

Here are the remaining inputs to the signature proof. In each
diagram category build partial structures by the successive
map, cell and identification diagrams of the accessibility
argument in §1. Slices and the operations on finite probes
are accessible. Fixed residuals are accessible right adjoints.
At a nested signature retain the projection to partial
parameters. For a nested first problem, an arrow of parameters
pulls a target algebra back by precomposing its sources. For
a nested last problem it pushes a source coalgebra forward by
postcomposing its targets. The cell ends commute by the earlier
term action, with the given boundary comparisons. Hence the
fibrewise initial, respectively terminal, section is left,
respectively right, adjoint to that projection. This supplies
the accessible functor on parameters, as opposed to separate
ranks for separate solutions. At a first entry limits are
created on the carriers, since one maps into a limit of the
targets, using the projections on the sources. For based
sorts use limits in the slice and the prescribed base map.
Dually at a last entry use the linear-source lemma for
colimits and the maps from the targets into the final cone.
For cells the same argument is relative to their specified
ends. Thus the accessible categories of structures have
the required initial or terminal objects, with the full
contractible mapping spaces. This is H3 and H5 for ordinary
signatures. As in R, the accessible diagrams use the *types*
of the entries and the earlier natural terms on their
boundaries. No claim of covariance of arbitrary untyped
operations is involved.

For H4′ use the weak version in R §5.0. Along an end face
(a cosieve) or a projection adding a constant factor, the
restriction has both Kan adjoints. For last structures extend
by the initial object off the face. Linear sources there
are initial, and on the face the shorter expressions commute
with restriction by induction. For the projection take the
colimit along the factor. The map out of the linear source
is the colimit of the entries followed by the comparison to
the target at the colimit. This lifts the left adjoints, so
restriction preserves terminal structures. For first structures
use the right Kan adjoint, relative to the given base for a
based sort. Transpose the composite from the restricted source
through the counit into the given operation. The squares for
the boundaries at that counit are the naturality comparisons
for earlier terms in the simultaneous induction of R. This
lifts the right adjoints, hence restriction preserves initial
structures. The interval factor is an equivalence. In
particular the projections preserve both solutions. No
evaluation at an arbitrary vertex was used for a varying
residual.

These are the inputs to the span and graph proof of R, including
the degeneracy comparison. Thus (lift) uses the indicated
mapping space, (unit) its contraction relative to the lift,
and (nat) the graph argument on strong morphisms with fixed
sources and covariant target. The two beta clauses are the
based choices in the same packages. This is why the proof
requires R and does not follow by evaluating an open body
at all global objects. Definitions may be unfolded by the
old substitution argument.

## 4. The remaining finite tests

**Products.** A multimap of sheaves is a compatible system
of maps out of the pointwise tensors before reflection. The
mixed-cell condition can be tested on all opens. Indeed the
universal arrow probes commute with reflection, and maps
from a reflected block of inputs are tested before reflection.
More explicitly, a section of such a block is locally given
on a refinement by the original sections, and likewise for
a cell, its faces and any fixed finite family of comparison
paths, by compactness of finite probes. Test invertibility
after those refinements. In the other direction restrict the
universal mixed test to the pointwise tensor, using the
canonical map to its reflection. Thus the C localization at
the mixed cells gives exactly the maps from the pointwise
product. Its comparison is natural on restrictions by
uniqueness with the displayed map. The product is already
local. This includes the unit and works with J transitions.
Equivalently use just the binary case, with no reflected
intermediate block, and the sheet's reduction to it.

**Core and image.** The core is sectionwise since it preserves
products, and its inclusion has the required adjunction against
groupoids. The criterion for a groupoid by the cylinder map
also follows from (effective) below, so the ordinary last
presentation agrees. For (img) the given monomorphism into
the core is monic on every open by the diagonal test. Take
the full subcategory there on this locus. It preserves the
split comparisons, since full subcategories on product loci
are products. The universal property is the first one also
for diagrams. A factorization on the given objects into a
fully faithful target extends uniquely with its comparison
on all cells, by full faithfulness. This works on restriction
maps as well, or by taking the end of these relative mapping
equivalences. Hence the resulting core comparison is an
equivalence. For general full images the same description
uses the essential image on each open. A tuple of finitely
many representatives represents the tuple, so it is local.
The inverse witnesses of full faithfulness are the two
one-sided witnesses.

**Filling.** On groupoids a relative image is the sectionwise
image on components, since these images preserve the finite
split comparisons. In particular image coverage gives actual
surjectivity on components on each basic open. The number,
cube and sphere families are constant sheafifications of the
ordinary ones. For the indexed families this follows also
by writing the coproducts of the finite stages over the
constant natural numbers and using the step universal
property. In the fibre at a fixed integer, maps out of its
constant shape over W are exactly maps from the shape into
sections on W, by the constant-section adjunction on the
restricted site. Thus, given a cube over W and a sphere of
lifts of a fixed dimension there, the premise of (fill)
supplies a filling up to identification on W. Use the two
constant integer indices, first for the cube and then for
the sphere. Transport in the relative image keeps the
boundary comparisons. By C filling, the map on W is an
equivalence. These tests suffice for every W and J vertex.
No inference from mere global representatives in an arbitrary
topos is involved. The h-level notation introduces no
additional rule.

## 5. Descent on the specified total

For a sheaf map, the lift telescope of sheet §7 is exactly
sectionwise fibration data compatible on restrictions. The
objects T, L, R and χ are made from pullbacks and the finite
walking-cell cotensors. They are sectionwise. Compatibility
of the action and chosen arrow means that restriction preserves
lifts. Conversely the choices realizing this comparison over
each specified lift are contractible by the lift universal
property. This is the same strong diagram calculation as for
J in [§2 of the descent proof](../../descent-single-rule-soundness.md).
It works for the basis direction too. For example, after
a map preserving lifts, a comparison to the chosen lift at
the destination is an identification between universal lifts
with the source and base arrow fixed. Iterated comparisons
with these boundaries are coherent by contractibility.

First forget the sheaf condition. On every open form the
**prescribed** C pushout G over the prescribed base S, with
its actual comparison legs. At ≡ the transition is the map
of pushouts of the two maps of fibrations and preserves lifts
by C descent for maps. At → pull the destination back along
the base cylinder map. With that identification the transition
is the map of the two pushouts determined by the source-end
map on the pullback cylinder, the target-end map and the
naturality square of h. This is precisely the transition Φ
in the cited calculation. It preserves lifts. The proof uses
the multimap of the cylinder piece, including its mixed cells.
It does not assume that h preserves lifts. Thus these are
fibrations in presheaves, also with additional J transitions.
Both comparisons to the end pullbacks are equivalences.

Now apply a simultaneously to the base, total, structure and
end maps. At ≡ the base becomes the sheaf pushout. At → it
becomes the sheaf Gray cylinder. The pullback cylinder becomes
the required pullback by left exactness, and the reflecting
left adjoint takes the total pushout to the required total
pushout. By §2 the entire diagram defining a lift and its
cocartesian comparison goes to the corresponding diagram for
the reflected map. In particular the inverse to χ goes to
an inverse for the new χ. This gives the required fibration,
and left exactness carries the specific end maps, with their
triangles, to equivalences. The opposite gap uses the C
transition calculation with the other tensor order and the
other residual, both covered by §2. Since these data are
properties the rule packages have their prescribed comparisons.
This proves (effective) without assuming that the sections of
a sheaf pushout are pointwise pushouts.

## 6. Generic points and strict choices

One more step is necessary. A global interpretation of a
derivation at a generic point does not by itself evaluate
that derivation on a section over W. Use the same construction
on all the restricted sites. For an inclusion of basic opens
the restriction functor preserves limits, colimits, reflection
and tensor by the split formula. It has both adjoints. The
right adjoint evaluates on intersections, using terminal
sections on the empty intersection. The left adjoint extends
by the initial category at opens not contained in the smaller
one. This last formula is a sheaf because in a split of such
an open at least one part is not contained, and a product
with the initial category is initial.

It follows by the same induction as for cosieve faces in §3
that restriction preserves the universal solutions. For last
structures use extension by the initial category on the
carriers. Outside the smaller open the source is initial,
including for the comma extension. For first structures use
the right adjoint on carriers, pulled back to the prescribed
base for based sorts. This adjunction lifts by transposing
the entries using the counit as in §3. Boundary naturality
needed here is on structure morphisms inside each model.
Compatibility with restriction of earlier terms is maintained
in the simultaneous induction. All property tests and the
finite comparisons in §§4–5 restrict. These arguments concern
restriction to an **open**, not evaluation of a variable
residual on that open.

Here are details for making those choices together in Theorem
R. The basis need not be a Reedy category. In R §2 replace
the presentation category by diagrams on the opposite basis
with the **injective** model structure, and still use Reedy
replacement in the cube direction. Rectify the joint diagram
of oriented categories first, as in R Lemma 2.1. The restricted
models and their restrictions form this diagram by the hom
tests in §2 and composition of restrictions. Injective weak
equivalences and cofibrations are objectwise. The simplicial
mapping fibration argument of R Lemma 2.3 now works for
presheaves of spaces. For a finite cell inclusion the induced
map to the relative matching object is an injective fibration
by adjunction against objectwise trivial cofibrations.

More explicitly, at a cube degree pull that map back over
the discrete presheaf of data with the already prescribed
face solutions and boundary. Keep the solution components.
The projection to the data is still an injective fibration.
Indeed in a lifting problem against an objectwise trivial
cofibration, first lift without the predicate. Every new
vertex lies in a component meeting the old space on that
open, and the predicate is component invariant. The fibres
are contractible on each open by the matching argument of
Lemma S, since the face diagram is fibrant and the face
solution spaces contractible. Thus the projection is an
injective **trivial** fibration. Extend the section from the
union of degenerate and previously prescribed data by lifting
against that subpresheaf inclusion. Degenerate data are
stable under restriction, though nondegenerate data need
not be. This is why choosing independently on nondegenerate
elements over each open would be wrong. The same argument
works with the extra fixed faces of an enlarged cube. It
gives the indexed version of the strict section lemma,
including its relative form. Consequently the earlier
interpretation recursion supplies compatible evaluations in
all the restricted models. Closed declarations use a single
global solution and its restrictions, with constant diagrams
in the R directions. If a presentation replacement is used,
lift that global point in the equivalent presentation and
restrict it, including the specified comparisons.

In particular a generic point under a groupoid parameter
can now be evaluated on **every** section of that groupoid.
This is all the size and occurrence proofs require. There
is no new syntax for generalized elements.

## 7. Later carrier declarations

Fix a fresh inaccessible λ above the **whole** site, presentation
data, fixed coefficients and previous heads. This is a different
bound from κ of the limit test. Call a value on an open small
if it has a λ-small presentation on the restricted site. It
suffices to check every section category there, since the site
and its simplicial indexing data have size below λ. On a diagram
of small representatives all comparison data live in small
mapping spaces.

There is a separated family S. On W take the space of small
sheaves of categories on the restricted site and equivalences.
Its total at W is the category of pairs of such a sheaf X and
a point of X(W), with transport along equivalences. Use
representatives in the larger size. Both are sheaves because
a site restricted to a disjoint union gives a product of sheaf
categories, by the split formula. A family over a sheaf of
groupoids I with small fibres gives a map to S. At i over W
take the sheaf on the restricted site whose sections over U
are the fibre at i restricted to U. This commutes with further
restriction and its pullback recovers the original family by
the groupoid-base Grothendieck construction on each W. The
same formula on equivalences proves uniqueness with comparison.
The generic fibre at X is X itself. This proves separation
internally, including at parameters. No claim that S(W) is
the classifier of bare categories at W is needed.

For the directed total graph use the given-family theorem in
the interpreted sheet. Its fibration data have the sectionwise
meaning of §5. Pullback to a generalized vertex is precisely
the sheaf of fibres just described. For a λ-small base and
λ-small fibres the total is λ-small by sectionwise straightening
and the size of the site. At the **smaller** bound κ, continuity
of a total instead uses the finite probe argument in
[the limit test §4](directed-universe-family-limit.md#4-checking-the-worked-list-including-leastness).
Over a constant finite probe in the restricted site, evaluation
on a section category gives the pullback over that probe by
the constant-section adjunction. More explicitly use the map
from the ordinary probe L to the sections of the constant
sheaf on L, at each stage. Pull back the section fibration
along this map. A section of this ordinary pullback is the
required lift of the map from L. There is no assertion that
all sections of the constant sheaf form L.

**Bound trees.** At λ use the
[parameterized enlargement proof](directed-universe-canonicity-review.md#1-the-size-test-with-nested-signatures).
Here are the checks for its application. The presheaf presentation,
the split reflector with its indexing diagrams, the slice bases
at fixed slots, finite probes and the localization and tensor
data are all below λ. The residual with a fixed small argument
on a small target stays small by evaluation on representable
probes, using the small mapping diagrams on the site. The
partial-structure presentations in §3 are consequently small
presentations at some regular rank below λ. On adding an entry,
increase the rank below λ so that the finite list of functors
preserves compact objects of that rank. Even an end mentioning
large auxiliary data is a natural comparison on the earlier
structures by R. Its restriction to the small generators has
small values and determines the comparison by filtered extension.
In the inserter and pullback steps one closes small diagrams
of compact pieces under factorization of the operation, boundary
and comparison simplices and cones on diagrams below the rank,
as in the cited proof. The number of demands and the length
of the closure are below λ. Thus the larger structures are
λ-directed unions in the sense of colimits of smaller ones.
Mapping into a smaller terminal object gives a limit of
contractible spaces. Mapping out of a smaller initial object
commutes with these unions by the compactness estimate on its
operation and boundary data. The adjunctions over parameters
of §3 give the induction for nested expressions. This checks
universe change in each restricted site, including a fixed
extension or a based sort.

By §6 evaluate the bound proof at each generalized position.
Occurrence gives a small value by the image calculation,
ordinary expressions use the preceding estimate, and totals
use the sectionwise size argument. For size detection, components
of the core are sectionwise since components preserve finite
products. A cover also bounds those components by §4. At
each pair of sections the hom is small or occurs among the
successors. Adjoin the small values and iterate on finite
homs in C. This bounds each section category by the old
finite hom detection lemma, hence the whole value at λ.
The bound argument concerns *values*. The label object of
S need not fit.

We can therefore classify the three graphs on S and run
the [two restriction lemmas](directed-universe-family-gluing.md#1-two-internal-restriction-lemmas).
For a standalone last problem use the greatest predicate in S
observing the given bound and recurring inside itself. For a
mixed problem use the ordinary first predicate T on S. The
restriction lemmas give (gen) and (first) for the restriction.
For either outside test, size detection gives a comparison
into S, even when the test was declared much later. Its image
observes the required bound and recurs in itself by descent
of the two conditions along the pulled-back state cover.
Hence it factors through the last predicate or through
Run_S(T) = T. Separation gives the required inverse data
on Cart. This argument supplies both mandatory initial tests
as well. The old operations defining the tests commute with
open restriction by §6, so global proof entries restrict to
the required local ones. This completes the induction on
finite tables. A small bound for later heads was never imposed
on the earlier solution.

## 8. One specific independent judgment

It is possible to improve on the finite list of hypothetical
closure requests in [the original test](directed-universe-family-limit.md#1-the-test-expression).
Here is a spelling with **actual** finite-rule membership at
the last two fixed objects. It is enough that the spelling
have the required truth semantics in the separating model.
We need no new internal theorem identifying all image
presentations.

Write F for the worked finite solution with seed 1. Use the
following recipes on closed classified groupoids. Classification
includes its comparison and follows by the two initial tests
of (last) whenever we have occurrence.

1. Ordinary finite diagrams of classified objects with given
   maps use their corresponding rows. Products use pullback
   over 1. Take Core when a groupoid is wanted. The same is
   true for actual diagrams on a groupoid of parameters with
   classifications of their values. Transport the given maps
   by the classifications to obtain a map to the instance
   groupoid. No code for that parameter groupoid is required
   in this step.
2. For classified groupoids V → W → B the groupoid of
   sections of V over W **relative to B**, as a total over
   B, is classified. First classify W_b and V_b as diagrams
   on B by pulling back the cospan production, using the
   variable point of B. They carry the given map. Take the
   two function rows and the fibre of postcomposition

       Fun(W_b,V_b) → Fun(W_b,W_b)

   at the identity, all over B. Postcomposition is supplied
   by evaluation and currying with parameters. In detail,
   on the function family for maps from W_b to V_b, pull
   back W and evaluate into V over B, then compose into W.
   This gives the map to the function family for endomorphisms
   of W_b by the same relative universal property. The
   identity section is the transpose of the projection
   to W. Use the diagram of these two maps as the parameter
   of the pullback row. The relative section description follows by testing
   on groupoids over B, as in the
   [relative product calculation](directed-universe-row-guard.md#1-the-slice-calculations).
   Use the total row and the given-family theorem for the
   resulting classified family on B. This builds dependent
   products, including implication between predicates on B.
3. For a map H → B to a set use the following object over B
   in place of the relative image. Form

       Z = components of Core(B ⊔_H B).

   Take the equalizer of the two maps B → Z, by pulling
   back the diagonal. The finite list classifies this result.
   In the sheaf interpretation it is exactly the truth of
   mere occurrence over B. Indeed use groupoid H and B.
   Groupoids are closed under these colimits in C. On an
   open the components of the presheaf pushout identify the
   two copies of b precisely for b in the image, since no
   edge changes the label b. Reflection and components give
   the sheaf version by §2 and the finite split calculation.
   For disjunction take the coproduct of the two domains.
   Use Core of that coproduct if needed. It is enough that B
   be a set in the interpretation. The syntax of the recipe
   only uses its groupoid structure.

Start with the natural numbers, 2 and their function groupoid
of streams. Use pullbacks for equality, recipe 2 for the
universal quantifiers and implication, and recipe 3 for
existence and disjunction in q and C of the original test.
Contexts of the variables are products or the displayed
totals already constructed. Their bases at recipe 3 are sets
in sheaves. Use the actual maps of addition, evaluation and
projection. Call the resulting total of C over streams D′
and pull q back to it to obtain E′ → D′. This gives **closed**
memberships for D′ and E′ independently of any new closure
scheme. In the sheaf model their map has the interpretation
of e in the test.

Now take P′ to be the first proposition of that test with
E′ → D′ as the fixed extension. Its source is the nested
last carrier with leg to D′ and evaluation into the bound
sort on extension by E′. Use just the relative
diagonal entry over 1, as in the sheet's Im. Its witness
identifies the projections of P′ × P′, so pairing that
identification with the identity shows the diagonal and
first projection are inverse. The groupoid condition follows
since the carrier is subterminal. Thus the only further
fixed object needed in this spelling is 1. No separate
membership for an auxiliary shape is assumed.

Let M be the relative representation image of P′ over 1 in
F. All data are now in one fixed table. The finite mixed
rules prove neither

    Inv(M → 1)              nor              a map M → 0.

Indeed in the split model P′ is the punctured truth of the
[stage calculation](directed-universe-family-limit.md#2-the-site-and-the-jump).
By the [tower lemma and operation checks](directed-universe-family-limit.md#3-the-limit-invariant)
every value of F extends from the punctured basis across
the top, and this holds locally after any finite deletion.
That predicate on the auxiliary classifier is an algebra,
so genuine firstness puts F inside it. P′ fails the comparison
even after finite deletion. Hence there is no image cover
at the top. On every earlier stage P′ is terminal, which
is represented. In fact **M itself is the punctured truth**.
It follows already in this model that no map from M to 0
exists. In the full classical model M is true, since P′
is a proposition and both 0 and 1 are represented. Thus
there is also a positive interpretation. Both models allow
later declarations by §7 and the full-model construction.
One may refute a proposed derivation in whatever finite
extension it uses.

This is independence of a specified judgment and its internal
negation, relative to the inputs of §1 and the limit calculation.
It implies nonadmissibility of the uniform ordinary expression
rule, even with the base 1. Indeed its instance on P′ has
the fixed-slot witnesses above and would give the first of
the two judgments. The same applies to literal S139 by taking
the identity over P′. This result does not preclude another
finite signature or prove independence of an assertion
quantifying over syntax inside the theory.
