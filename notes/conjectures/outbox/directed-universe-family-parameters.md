# Put the comparison in its proper context

For the [unified proposal](directed-universe-family-unified.md).
I recommend a relative (lift) judgment, with a **rigid algebra
parameter** at the level of a declaration table. There is a
simple conservativity theorem for this choice. It explains
exactly what extra demand is made on models, and why the
[missing cuts](directed-universe-family-spectrum.md) do not
require a syntactic oracle for all algebras.

## 1. Separate the two substitutions

Keep old object contexts Γ and their substitutions, naturality
and equality unchanged. A presentation Θ is a finite prefix of
declarations before Γ. Its ordinary constants are fixed for the
whole of Γ. An algebra parameter for a checked first problem R
extends Θ by a **fresh** separated carrier Z of the indicated
kind with the actions of R. At a fixed diagram entry it supplies
the entry, at a written telescope its instances, and at a variable
entry its introduction on a supplied derivation. These are rules
of a hypothesis, with finite actual uses. They grant no induction
on Z. A parameter for a last problem supplies the coalgebra data.
Use only problems meeting the same bound checks as for formation.

This is a parameter of the theory presentation, as in
[the earlier distinction about tests](directed-universe-family-tests.md#6-where-the-quantifier-lives).
It is never a sort variable in Γ. The restricted version needed
here takes the problem and its universal answer from the prior
prefix. One may always form the answer before adjoining its
competitor. A subsequent parameter may be for a new problem
over the earlier presentation, once its answer has been made.

In this notation write the rules schematically as

    Θ                       ⊢ F first for R
    Θ, Z structure for R    ⊢ F ≤ Z
    Θ                       ⊢ L last for S
    Θ, W structure for S    ⊢ W ≤ L.

Use the relative comparisons of the proposal. At a pointwise
index restriction the target parameter is for the restricted
problem, over that index. The pullback of the answer has the
required actions. For general connected diagrams restrict all
parameters together. Keep displayed preservation of the index
and identification on decoding. Since actions are membership
assertions, the comparison is unique with its triangles by
separation. No separate law quantifying over proofs of action
is needed.

This is enough for an actual constructive theorem under an
arbitrary algebra hypothesis. For example, in the presentation
with an arbitrary formation algebra Z and a chosen occurrence
of A in it, take Z with that entry as a structure for the
one-generator signature. The comparison and evaluation at A
give inverse implications, with uniqueness of the map by
separation. There is no negation step. It is simplest to
bundle the seed proof into the structure parameter from the
start if it is later to be discharged automatically.

## 2. Substitution and a retraction

A specialization of a parameter gives a checked implementation
of its actions in a preceding presentation. Forwarding the same
entries of an earlier solution is the basic implementation.
For a fixed entry one supplies its ordinary witness. For a
written entry one can use the checked proof over fresh data.
For equivalences of supports store the two comparison terms
and compose occurrence proofs at use. In each case also check
that the intended specialized comparison is licensed by the
closed comparison rule. One may implement relative applications
by expansion into that rule. No principle of deciding whether
an arbitrary family satisfies a scheme is involved.

Here is a direct proof of the substitution property for the
basic implementation, sufficient for conservativity.

1. Replace the fresh carrier by the earlier answer with its
   ordinary data. Map each use of an assumed action to the
   matching introduction on the substituted diagram. Carry
   the actual comparisons, annotations and proof references.
   At a required instance in a fresh proof telescope use
   forwarding as a rule, never an unlicensed new head under Γ.
2. Replace the parameter comparison by the identity on the
   answer, or the closed self-comparison if a head is required.
   A copied action in another comparison still has an earlier
   source with the same action. Check each later declaration
   over its already translated prefix. For a newly made family
   keep a fresh translated block and reuse it at all its
   references. Translate its derivation before allocating its
   name.
3. At ordinary terms and contexts use ordinary simultaneous
   substitution of fixed constants, with weakening through
   binders. All new instances have been made in the table.
   The external slots and variance tests still refer to the
   same surrounding bound variables. No formerly fixed datum
   has acquired a dependence on one of them.

Equivalently index the source table by distinct references
and keep a map from each reference to its translated proof.
Translate every dependent suffix with this map, including
cell boundaries. Rebuilding two occurrences independently
with arbitrary different witnesses and then asking for raw
equality would be invalid. This translation requires neither
a completion substitution on raw object syntax nor reflection
of equivalence into equality. Composition is substitution of
the chosen implementations, with fresh references renamed.

**Retraction.** The inclusion of the old closed prefix into
the presentation with one fresh competitor has a left inverse
on derivations, by the implementation just given. For a chain
of such hypotheses use the retractions in reverse order,
translating the suffix each time. For a sliced parameter use
the pulled back solution. Thus an old closed judgment proved
under these fresh competitors has a derivation without them,
allowing the same convention on subsequent legal declarations.
If the proof introduced no later blocks one still might need
later introduction instances. This is conservativity over
the **extendible closed calculus of first judgments**, not
over the eleven old assumptions or a frozen table. There is
no retraction theorem for an assumption that a *specified*
earlier family Z has new actions, arbitrary fresh equalities
or a parameter with additional undesignated properties.

This is a translation producing a new term. It is not a
strengthening rule that retains a term containing a missing
constant. A free parameter can carry data of its own. For
example, a fresh algebra with an additional chosen Boolean
can return either numeral according to the assignment. A
uniform canonicity claim for such an open proof is unwarranted.
For an actual closed specialization, expand first and use the
[closed lift](directed-universe-family-unified.md#6-existence-and-the-conditional-intersection-proof).

## 3. Exactly which semantics follows?

Interpret Θ extended by a fresh algebra as the family of
**all** assignments of an algebra for the indicated problem
over the given interpretation of Θ. In particular weakening
keeps earlier solutions fixed. Quantification is in the
metatheory over a fixed ambient model. For ordinary first
judgments require the displayed relative comparison at this
generic algebra. Then every algebra receives the fixed
answer, so it is least. Conversely if the answer is least,
each requested map exists uniquely with comparison. This
gives the interpretation of the generic comparison, compatible
with change of assignment along identifications by uniqueness.
For the last direction reverse the arrow. No object of all
algebras is built. With parameters on groupoids apply this
interpretation in the slice. Use the intersection and bounded
last constructions for existence. For uniformity in further
declarations choose their proof supplies above the actual
earlier data at each assignment, as in the full argument.
We claim no strict new object-language substitution law.

For the short universe, the full family at the least adequate
cut containing the seed is a legal assignment. It follows
that a solution skipping that cut cannot interpret the displayed
comparison context. Conversely the least full solution can.
This is an exact way of excluding the shifted interpretations.

There is no contradiction with the retraction. Existence of
one substitution is sufficient for conservativity of closed
proofs. It is entirely insufficient for validity at **every**
assignment. If one interprets a context by only a designated
class of targets, the omitted-cut models survive. Fullness
of the interpretation of the new parameter context is an
explicit semantic commitment. The theorem does not derive
absolute leastness from closed comparisons alone. If arbitrary
test parameters are to be avoided even at the level of model
semantics, use the closed version and accept its weaker
specification. The displayed rule is the version I would use
when stating the universal property.

## 4. The boundary with ordinary §6

There is no new (nat) on this binder. Even an assignment on
objects invariant under equivalence need not be invariant
along noninvertible morphisms. A uniform map from a varying
ordinary object W to a fixed groupoid of codes, in the sense
of a term c(W) : 1 → K, would yield c(0) ≡ c(W) by old
(nat) on the one-sort signature and the map out of 0. It
cannot decode W at both 0 and 1. The [two-state example](directed-universe-last-gluing.md#1-a-varying-proposition-already-tests-naturality)
gives a bounded version. In particular changing the declared
morphisms of the new carriers to cartesian ones is insufficient
if the surrounding rule still permits open quotation. All uses
here are relative to a fixed presentation or ordinary maps
over actual groupoids of parameters.

I would put (form) and the relative (lift) together on the
page. Keep (unit) as the derived contraction of the comparison
space, with its identification on decoding. A literally new
raw (unit-β) syntax or an arbitrary (nat) extension does not
follow from this proposal. The theorem concerns the monic
fragment and its ordinary interpretation.
