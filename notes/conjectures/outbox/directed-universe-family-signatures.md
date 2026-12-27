# Which family signatures are allowed?

For [family carriers](directed-universe-family-carriers.md). Here is
a finite proof format. The point is to avoid a semantic side condition
such as “this operation respects all sufficiently large universes”.
Proofs in a generic context below are old derivations checked with
the previous closed heads. They supply data to the proposed rule,
not oracles used by the checker.

## 1. Bounds relative to inputs

Given a family V over a groupoid, use a finite tree for “Y bounded
from V”. This is the [positive bound judgment](directed-universe-positive-last.md#1-two-judgments-with-different-substitution-behaviour)
with a **local** set of resources.

* Leaves are the finite list of fixed closed coefficients of this
  signature and occurrences among V with an old relative image
  witness. A specified position and identification suffice.
* Close under specified identifications and the ordinary first
  and last expression grammar with trees at all external object
  inputs. Use only the earlier context allowed at each fixed slot.
* Allow a total over a bounded base with fibration data and a
  tree for the fibre at a generic point of the base.

A fixed coefficient cannot mention any variable of the problem.
The index groupoid of V and the total of V are **not** leaves.
There is no rule from membership of the fibres to a bound on
their total without a bound on the base. A tree is a check on
a supplied expression, never an open code assignment.

The bound lemma has two readings. At an adequate inaccessible
in the full model, small values of V give a small Y. In the
ordinary comma, small semantic values of V and small semantic
fixed coefficients give a small semantic Y. Interpret the old
proof at the given environment. The [input direction of images](directed-universe-proof-audit.md#the-two-image-arguments)
handles occurrence, the [relative size lemma](directed-universe-gluing.md#size-lemma-for-the-certificates)
handles the ordinary grammar, and the semantic fibration gives
a small sum over a small base. These are the only three cases
apart from transport. This is a relative theorem with exactly
the size assumptions on the old grammar. In particular smallness
of a formula as a string is insufficient.

## 2. Productions

In the context of an arbitrary old family Y over J₀ give actual
old constructions

    J_Y             groupoid of instances
    I_Y → J_Y       groupoid of input positions over instances
    V_Y → I_Y       input values, with V_Y ≤ Y
    B_Y → J_Y       output values.

Γ(Y) denotes B_Y. At a generic j require a bound for its output
from the input family over j, not from the whole Y. States,
positions and values vary over the groupoids indicated. All
maps and lifting assertions used here are old terms.

For another family Z, form J_Y[Z] over J_Y by the proposition
that the inputs occur in Z. This is the relative product along
I_Y → J_Y of the representation image over I_Y. Write B_Y[Z]
for restriction there. Require the following two proofs with
both families variable, the second under an additional old
hypothesis of support inclusion.

    B_Y[Z] ≤ B_Z
    Z ≤ Y     ⊢     B_Z ≤ B_Y[Z].

Only the outputs have to agree in support. One need not compare
parameterizations of redundant inputs. A finite coproduct of
such graphs is also allowed. In the first signature after §3 of
the [proposal](directed-universe-family-carriers.md#3-why-the-last-comparison-suffices)
the input map to labels is obtained by separation. In a subobject
T of those labels Prem(T) over J_Y is precisely J_Y[Y restricted
to T], since the labels are unique with comparison. These two
proofs are what justify the two directions of changing the ambient
family in the [gluing proof](directed-universe-family-gluing.md).
They exclude an operation whose output changes upon discovering
that a *different* value has been added somewhere in the carrier.

Examples of compiling the proofs are as follows.

* A constant coefficient uses one instance with no input. For
  products, functions or the Gray tensor take the two input labels
  and the corresponding relative construction. The first proof
  pulls back two representation covers and transports the operation.
  The second does the same in reverse using the inclusion. Neither
  asks the Gray tensor to act on arbitrary noninvertible maps.
* For pushouts take triples of values with the two maps, using
  groupoids of maps and equivalences over the triples. Transport
  the maps by conjugation on a cover of the three objects. The
  pushout comparison follows by the universal property. The same
  argument gives fibres, subsets by maps to 2, and other fixed
  finite diagrams with their specified cells. At an arbitrary
  nested signature one must actually supply the indexed construction,
  its fibre comparison and the restriction proofs.
* For dependent totals take a label y in J₀ and a diagram from
  Y_y to the **derived** directed classifier of Y. The total
  parameter groupoid is obtained by the core of the last structure
  with leg to J₀ and evaluation on extension by Y. Call the
  pulled-back base L and the family pulled back by evaluation
  N → L. Take positions J_Y ⊔ Core(L). Inputs are the base at
  the first position and the evaluated fibres at the others.
  Those fibres have mere Y-membership by the given-family theorem.
  The output N over J_Y has the required total tree. At a generic
  point of the base, factor that point through its core.

  On J_Y[Z] pass to the cover representing the base in Z. Transport
  N to that base and classify the resulting family by the old
  directed classifier of Z using the image premises on the points.
  This gives an entire diagram with its comparison, hence the
  required Z-instance on the cover. Descend output occurrence
  as a proposition. For the reverse implication use Z ≤ Y to
  represent the base locally in Y and classify the diagram in Y.
  The resulting inputs are in Z by the original family and the
  identifications. This proves both laws. Choosing raw labels
  pointwise without the classification step would not produce
  a diagram on a directed base.

A useful change of presentation is to work directly with the
completed core of the given family for the input labels. Then
conjugation over the representation covers is replaced by the
unique classifying map. This is a derived operation on the supplied
family alone. It needs no classifier for all possible inputs.

## 3. Observations and successors

In the context of any X over a groupoid J give two position
groupoids P_X,Q_X over J and families O_X,D_X there. Require old
comparisons under restriction: given f : I → J and identification
Y ≃ f*X, give equivalences of the position spaces over I with
the pulled-back ones, and of their value families over those
equivalences. Supply the comparisons in that generic context.
This includes ordinary substitution and equivalence of a displayed
value. No coherence between distinct choices of such comparisons
is needed for the support inclusions, which are propositions.
For the actual fixed graph in the first test choose its maps once
with their decoding comparisons.

Use the bounds of §1 to check:

1. At a generic position each observation and successor value is
   bounded from the single parent value.
2. At a generic state the set of components of its core is bounded
   from the family of observations there. One may instead bound
   a groupoid covering the core, with map and inverse data on
   the relative image.
3. At two points of that state the hom is either bounded from
   the same observations or merely occurs among the successor
   values there. The second test uses the old representation
   image of D, not another derivation of this rule.

The last two checks imply size detection. With bounded observations,
add the small values to the values of the given coalgebra. Each
member has few components and all its homs remain members. Apply
[finite hom detection](directed-universe-coinduction.md#2-the-observation-and-the-seed).
In the comma use the [one-sided component argument](directed-universe-positive-last.md#4-the-relative-gluing-argument)
and the old endpoint cotensor calculation. The first check instead
ensures that taking observations of already bounded objects stays
within the bound. Keeping these directions separate prevents a
circular use of a successor in the component test.

One also needs the **indexed** maps O,D themselves to satisfy the
relative size estimate for their values at every semantic position.
The generic proofs in (1) do this by instantiating at that position
with its comparison. They impose no bound on how many positions
there are. All position objects built in an ambient model still
have to be objects of that model.

The minimal recursive example takes one observation Core(X) and
successors Hom_X(x,y) on pairs. Check (1) by ordinary signatures,
(2) by the identity cover and (3) by the indicated position. One
can use components instead of the core by the old set reflection.
The rules also include an observation X itself and no successors,
with (3) discharged by forming the hom. For a fixed family this
last problem is exactly its univalent completion, so the last
rule in this instance is independently derivable. With observations
X and Fun(X,B) for fixed B and no successors the solution instead
selects those members whose B-valued function object belongs too.
These examples make the operation on families independent of
a particular closed universe hierarchy.

The grammar is deliberately asymmetric. The hom test reflects
the underlying objects of this theory, just as the old size proof
uses their cells. It is not a primitive test of membership in
some hierarchy. One could replace (2) and (3) by other proved
criteria detecting size in both the model and the comma. An
arbitrary negative guard alone fails those requirements.

## 4. First without a recursive observation

For a pure generating problem take observation X and no successors.
Then Run(T) = T. The leastness comparison reduces to ordinary
induction on the stated productions. For example close a seed A
under binary coproduct and include the empty object. The answer
is the support of finite sums of copies of A. One can check this
example without a size extension. Index the finite copowers by ℕ
using the first family over ℕ with an empty fibre at zero and
one new copy at successor (carry all previous elements forward).
The comparison of the successor fibre with the coproduct follows
by unfolding the first algebra, or by testing maps out of its
family over ℕ. Concatenation gives closure and induction on ℕ
with the representation proposition shows containment in every
closed family. Complete by the old given-family construction.
Likewise nil and ordered binary pairing with cartesian product on
the values give a different fixed operation on supports. Nothing
in the general rule requires a terminal seed, dependent totals,
powers or a hierarchy.

At the opposite extreme an operation returning the label groupoid
itself with no bounded inputs is inadmissible. In a context with
a variable family its whole label sort has no such bound. For example, on the full universe instance the
component set of the labels has at least κ elements, since the
cardinals below the inaccessible κ are cofinal. If the labels
themselves were admitted, component closure and subsets would
admit the first missing cardinal κ. More directly, allowing arbitrary
object variables as nullary outputs would require a single
ambient-small total to dominate every ambient set. The restrictions
on coefficients and observation proofs are substantive.

## 5. Scope of the syntax

Every template is closed over the preceding table except for its
displayed generic binders. A checker need only verify old data
and finite trees. The cartesian comparisons, including their
higher entries, use the ordinary equivalence and section
constructions. No new raw cells or definitional equations are
needed. The grammar does not rely on a decision procedure for
the truth of arbitrary closure or cardinality claims. It makes
no separate promise about unbounded search for old typing
derivations.

This is a proposed extension by family carriers, not a documented
feature of the current checker. A presentation with arbitrary old
terms in signature boundaries is eligible only with the indicated
uniform graph and proof data. In particular an individual
membership proof about a closed family cannot be silently
generalized into such a graph.
