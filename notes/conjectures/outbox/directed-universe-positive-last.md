# A positive rule for coinduction on families

[S139](directed-universe.md). Proposed improvement to [the last construction](directed-universe-coinduction.md).
Here is a version in which the object being classified needs **no
independent size certificate**. Certify components at the current
state. Recur at the homs. The distinction matters even when all
components at the root fit in a singleton.

The price is a change to the universal property available in syntax.
Corecursion takes a *certified* source. It does not take an arbitrary
proof of a negative row test. In particular this addresses the
[three-state counterexample](directed-universe-last-gluing.md#3-three-states-over-one).
The original terminal coalgebra can still interpret the rule.

This is a relative paper argument using the same old size, classification
and gluing inputs as S139, identified below. No change to the sheet or
the Rocq table is proposed for adoption yet.

## 1. Two judgments with different substitution behaviour

Fix a previously formed closed A. Introduce a family F → K over a
groupoid, by the ordinary raw block. Give the block a name i and retain
A as its argument. No seed comparison or closure is put in this block.
A declaration language can of course emit the derived seed instance
immediately. The following annotations are finite proof trees checked
against the old typing rules. They are **not types of terms**.

Write L(X) for a bound at i in the current context. Use the following
leaves and operations.

* A. Also any X with an old witness of M_F(X), the inverse of the
  relative representation image over 1 in this context. Use only the
  preceding declaration table.
* Transport along a specified old object identification.
* An ordinary first or last expression with L at its external object
  positions, using exactly the [presentation grammar](directed-universe-closure.md#the-proposed-sheet).
  This includes nullary expressions. The old check of all the terms,
  including maps between fixed coefficients, remains. Run the bound
  checks at the indicated shorter contexts. In particular a variable
  carrier inside a signature does not acquire a bound as an external
  coefficient.
* For a map q from X to Y give Fib(q), L(Y), and L of its fibre in
  the context extended by y in Y. Conclude L(X). A point variable
  throughout means a map from 1. This clause can be restricted to the
  generic fibres of the old closure diagrams if desired.

A finite derivation in this judgment proves smallness in a full
interpretation with small seed and fibres of F. In gluing it will prove
smallness of the semantic part in every glued environment. **It makes
no assertion of a code in the open context.** Even the leaf M_F(X)
asks for an actual old term. There is no operation turning L into this
leaf. Bound derivations can be weakened and instantiated by carrying
along their trees and ordinary substitutions. When substituting into
a certified expression keep the expression with its certified
parameters as the presentation, using the substituted equality.
Only outer parameters are substituted, with fresh bound carriers
retained. At generic fibres reindex the tree along the pullback
comparison and use transport, without a conversion. No invariant requires a new traversal to stop at exactly the same
positions in a fully expanded substitute.

The second judgment is a closed test on an old family t : T → P,
P a groupoid. Write X for its fibre at the generic p in P.
Give

    p                  ⊢ L(B(X))                B(X) = τ₀ Core(X)
    p, x in X, y in X  ⊢ Step_t(Hom_X(x,y)).

Use the old [set reflection](directed-universe-row-guard.md#1-the-slice-calculations).
As an alternative to the first
line supply a groupoid Y with L(Y), a map to Core(X), and inverse
data for its image inclusion there. A connected object with a pointed
cover can use Y = 1 even when the loop spaces are unknown. The
component-set option needs no uniformly chosen representatives.

In the second line accept either

    End      L(H)
    Again    M_t(H).

Here H is the very hom requested. M_t is the same old relative
image construction as M_F with t in place of F. **No call back
into the checker** occurs at Again. The witness gives mere occurrence
among the states, including the identification of the hom. One
need not define a uniform successor function.

For mixed branches use the following single optional form of Step.
Supply a family d : D → J over a groupoid in the indicated context,
an L proof for its fibre at a generic j, and M_{t ⊔ d}(H).
This says that every occurrence leads either back to a state or to
a bounded exit. A closed version with d fixed in advance suffices
for finite lists of exit families. End and Again work directly
without this extension. In a model one can take d empty for Again
and the constant family H over 1 for End.

The only output for the test on t is the closed block

    Inv(Im_P R_F(t) → P).                                    (L)

It consists of ordinary proof entries with the indicated dependencies.
In particular t is fixed **before** this block. No output of this
test can be used to validate its own bound. Generic p, x, y and j
never become arguments of new operations. For the mixed case the
coproduct is over the disjoint sum of the indices. All choices of
trees, maps, witnesses and exits are supplied. The extra check is
a finite recursion over supplied data, relative to the old checker.

## 2. Why this generates the seed and literal closure

Here is the useful syntactic lemma. If p proves L(X) in the generic
point context of t, there is a test on t. Indeed the core and set
reflection are old signatures with X as coefficient, so one can put
that tree under both. In the context with two points the ordinary
hom is a last structure with the arrow between the two constant legs.
It uses the same coefficient. Put the weakened tree under that
signature and use End. All comparisons with a chosen spelling of the
fibre use old transport. This is an algorithm on presentations.

For the seed take A → 1. The generic fibre is identified with A
by the unitor and the point contraction. The lemma gives (L).
For [literal closure](directed-universe-mere-closure.md#one-change-to-the-closure-rule)
use t = q followed by b. At p the base B_p has an L tree by
putting its input membership proofs at the slots. Over a point of
B_p instantiate the second tree at its image in B. Restrict q to
B_p. It is a fibration by pullback, with fibres identified by
pasting pullbacks. The total clause and the same pasting identify
its bound with one for X. Apply the lemma. Equivalently make the
total clause read this displayed pair of original generic premises
directly, avoiding any change in their signature checks. The
conclusion is literally the old pair of image inverses.

Thus any old program translates in order, including later uses of the
proofs, the [one-seed hierarchy](directed-universe-hierarchy.md) and
the old directed classifier. The translation needs no internal cardinal
arithmetic. The *size estimates for the constructors* are retained
in the finite proof judgment. They have not been deduced from the
negative row formula. This distinction is essential to the result.

Conversely the generating family itself passes the new test. At
k in K use the diagonal representation by k to supply M_F(F_k).
Apply the lemma. More informatively form the hom family over the
groupoid of k,x,y and apply the lemma there with those same generic
bounds. Its image inverse supplies Again for the original family.
The object of triples uses the pair of points in each fibre,
with equivalences of triples. The hom family is the relative last
structure with a leg to the triples, a directed cell at the two
specified endpoints in F, and the fixed vertical comparison in K.
Equivalently pull back the family of arrows of F over the two
points and the identity of their common image, using the fibre
identifications. Use the lax arrow cotensor in the gap representing
the hom, as in [chapter 6](../../../spec/06-limits-representables.md).
By the pullback property its fibre is Hom in F_k. One may also use
the [indexed construction](directed-universe-indexed-signatures.md).
The image inverse is uniform even if K admits no section from its
completion.

## 3. Soundness and scope of the last property

Interpret the generative block by the family of all objects of size
below an adequate inaccessible κ. It can in particular be the
[original last solution](directed-universe-coinduction.md#4-the-last-structure-generates-the-qualifying-family)
at the first such bound. One can also use a cover of its core.
For a different choice of bound use the same hom endofunctor with
guard cardinality less than κ. No κ appears as an argument of the
syntax. The assertion that these last solutions exist with small
total is still the size assumption.

First prove the L estimate by induction. Use the image calculation
on earlier proofs, the [size lemma for signatures](directed-universe-gluing.md#size-lemma-for-the-certificates)
and straightening of a small family on a small base for totals.
For the closed test on t, take the class consisting of its fibres
up to equivalence **together with all κ-small objects**. Every
member has fewer than κ components and every hom is a member.
For the new states this is exactly the first premise and Step.
For the old small states it follows by forming the hom in the
smaller size. We can use mere occurrence because these are properties.
It follows by finite iteration and [size detection](directed-universe-coinduction.md#2-the-observation-and-the-seed)
that every member is κ-small. This proves (L), without an assumption
on the size of P or the size of the path tree. Adding the small
states in the proof justifies End, often called coinduction up to
a known invariant.

For the converse check in the **full model**, allow actual parameters
and all maps as data, take F full at κ, and consider *all* families
with κ-small fibres. At the first premise their component sets have
membership. At the second all homs have membership. Such a family
passes using End. With Again alone it must itself be closed under
homs. Any missing successors can be added using the finite path
construction. Hence the tests with exits recover precisely the
domain of the cartesian classifier in that model. This completeness
calculation uses F to recognize existing members. It is not a
definition of the bound by a circular test, or a claim that every
semantic certificate is expressible by a closed term.

In syntax, after completion, for **each certified closed source**
there is a contractible space of classifying maps with the decoding
identification. Use the [image comparison](directed-universe-mere-closure.md#the-comparison)
over P. For a directed cocartesian family run the test on its
restriction to the core and apply the [classifier theorem](../../directed-classifier.md).
If successor data are specified, the two comparisons classify the
same hom family and agree uniquely over it. These are the derived
lift and uniqueness statements. They are relative to supplied tests.
The raw K still has no corresponding uniqueness assertion.

## 4. The relative gluing argument

Use the [old assumptions and scope](directed-universe-proof-audit.md#1-where-the-raw-gluing-proof-could-fail),
including the relative signature lemma for the same presentation
grammar and the open-term theorem with fixed closed heads. We spell
out what the new recursive premise costs. Let c denote semantic
projection in the comma C ↓ G. A point at which a generic derivation
is instantiated includes the syntactic point and its comparison.
A point of the semantic object supplies such data via its map to G,
choosing a term representative and path as in the old proof.

**Components.** We need only an upper bound on |π₀ Core(X_c)|
by the size of the semantic part of the glued B(X). Here is a
one-sided argument. Write Y for the glued core. Its semantic part
maps onto the components of Core(X_c). Indeed every semantic point
supplies a glued point as above, and this very point factors through
the glued core by the last property, since the terminal object is a
groupoid. For the cover option the one-way relative image result
then suffices. A small semantic Y hits every component.

For the set-reflection option put N = π₀(Y_c) in the semantic
category, here again writing Y for the glued core. Use as competitor
for the glued first set reflection B the very same syntactic B_s
and semantic part N × B_c. Take the second projection followed by
the existing comparison. This is a glued set. Indeed it is the
product with the glued set (N,1,!), whose diagonal test holds
componentwise. Give the old syntactic unit and pair its semantic
lift with the component map on Y_c. The first property gives
a map B_c → N whose composite on Y_c is the component map. Hence
all components are hit. In particular if B_c is κ-small so is
the number of components of X_c. This uses neither preservation
of set reflection by G nor full faithfulness of the core comparison.

**Homs.** The hom at supplied glued points has semantic projection
the actual hom between their semantic parts. Use the endpoint
pullback of the walking-arrow cotensor. G preserves this cotensor
in the specified gap and the finite limits by the [old gluing inputs](directed-universe-gluing.md#inputs-and-scope).
At s in P_c, any pair of points of the semantic fibre gives an
environment for p,x,y. Interpret Again there. The [one-way image
calculation](directed-universe-proof-audit.md#1-where-the-raw-gluing-proof-could-fail)
gives an actual semantic occurrence up to mere equivalence in a
fibre of t_c. For mixed exits the same calculation gives a fibre
of the disjoint sum. Coproducts in the comma have the coproduct
of semantic parts, with comparison induced by the two injections,
by the mapping-out property. Thus one gets either a successor or
a semantic exit point at which the bound proof can be instantiated.
No assertion that a semantic representative extends to a section
in syntax is involved.

**Bounds.** In every glued environment the L estimate follows by
induction as in §3, using the relative signature lemma at the
syntactic coefficients, the one-way image result at membership
leaves, and componentwise fibres of a glued fibration. For the
seed use a bound accommodating the already interpreted A. This
is possible at a fresh generation using the old hierarchy estimate.
Consequently the semantic fibres of t_c satisfy exactly the argument
of §3, using the two preceding paragraphs. In particular the
three-state example with an arbitrarily large discrete L would
have to bound at least |L| components at r. Its negative proof
cannot supply this datum.

**Output and readout.** Use the [raw saturation and triples](directed-universe-raw.md#1-adjoin-witnesses-on-the-syntactic-side-only)
for the new (L) blocks too. Include the instance for 1 before
saturation wherever the readout uses it. Each has precisely the old output form.
For each syntactic representation over the compared parameter the
semantic copy with its map and triangle has contractible choices,
now by the bound just proved. The enlargement adjoins points only
in fibres of *output* representation problems, never a chosen
successor or an exit for an input. This lifts the prescribed
syntactic image inverse by the same cover argument. The syntax
being interpreted is still the original one. Earlier semantic
bounds can be chosen above the small presentation of all syntactic
points and increasing along the declarations. No leastness premise
is used.

The resulting comparison with a numeral or canonical cell uses
finitely many temporary points in the enlargement. Their types
and pulled-back image witnesses are unchanged. The [literal readout](directed-universe-dependent.md#1-reduction-to-one-variable)
therefore applies under its visible-term dependent interpretation
hypotheses. It uses only old terms with earlier closed heads and
additional literal closure instances, all translated by §2.
Alternatively with the [local convention](directed-universe-raw.md#4-a-raw-rule-with-local-presentations)
allow a list at a finite bound node when its conclusion object is
independent of the list. Require old mere inhabitation of each groupoid
in the preceding context. The lists are discharged before leaving the
node and never scope over t or the output. Instantiate them successively
at the chosen point by the one-way image calculation. Use the direct
local readout instead. In either case the final comparison may require
additional closed declarations after gluing. These two relative statements have different
inputs. No correctness of the dependent interpretation is inferred
from the new argument.

## 5. Why the restrictions matter

* Never give a code operation from an open bound derivation. Even
  if finite expressions admit such derivations for all values of
  some parameter, the surrounding signature may move the parameter
  noncartesianly. See the [two-state test](directed-universe-last-gluing.md#1-a-varying-proposition-already-tests-naturality).
  In this proposal only previously closed terms appear as new
  heads in (nat). The old constant-cylinder proof applies. There
  is no new (nat) on arbitrary cartesian signatures.
* Never put recursive occurrence in the proof of the component
  bound. With a discrete state L its own components would qualify
  by identity. Adding 0 and 1 for the homs would then admit every
  ambient set. Also do not allow arbitrary L constructors *around*
  a recursive successor. For example a large group G can occur
  as a one-object groupoid with small components and large loops.
  If the proposed up-to operation includes taking Hom of a state,
  the successor obligation is justified for every state by the very
  operation being tested. The large groupoid would pass.
* Testing only the root admits that same example. A depth cap n
  misses failure one suspension beyond the cap. Conversely an
  infinite computation returning to a connected state is legal.
  For example in spaces take the product over n ≥ 0 of K(M,n)
  for a nonzero small abelian group M. It has component set M.
  Translation identifies based loops with the product again, while
  paths between different components are empty. With 0 and 1 added,
  the class is closed under homs. This is a full-model example of
  recurrence with nontrivial homotopy in every dimension, not a
  claim of a closed construction of that product in the old syntax.
* A declaration of F with its seed alone does not make any of
  these bounds true. Conversely the finite tree by itself gives
  no reason to reject larger full universes. What is generated
  by the signature is the last family for the allowed observations
  in the chosen size interpretation. The minimal full interpretation
  is available, but its minimality is not a theorem of these rules.
