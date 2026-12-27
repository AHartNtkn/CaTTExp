# First and last over context extensions — current proposal

> **Corrections, 2026-12-27** (from the [reading](../../reviews/universe-split-and-table-reading-2026-12-27.md)).
> 1. Several inputs of an operation are combined by the relative tensor of [indexed signatures](directed-universe-indexed-signatures.md) §2, not by a product. With the product, the rule over the empty telescope would not agree with the present first structures.
> 2. The derivations of an inherited formation entry range over the language before the family with any finite list of fresh constants, at arbitrary values. Later constants are renamed to these (§3 of the reading).
> 3. Only the pure family is an assumption. A mixed declaration is a derived form, by the [split](directed-universe-family-splitting.md).
>
> From the [reading of the rules](../../reviews/directed-universe-family-current-check-2026-12-27.md):
>
> 4. "First" means first among carriers declared in the table, not among structures in a context. An inherited formation entry binds a derivation, and no term implements it. So leastness gives comparisons with other closed families, and no induction over the admitted objects.
> 5. No old signature has a membership entry over its own carrier, because the carrier would occur in it contravariantly. This is why (nat) does not reach memberships.
> 6. The directed universe is Theorem C of [the classifier note](../../directed-classifier.md) applied to the declared family F → K.
> 7. Every finite table has a model in C if there are enough inaccessibles for it, one for each nested family. For a rule with an assumed object as seed, every ambient object needs an inaccessible above it. The transfer to C is in §4 of the [reading of the inputs](../../reviews/universe-table-inputs-reading-2026-12-27.md).
> 8. The literal form of the input, with exchange resolved, is a requirement on what the checker is given. Hidden definitions are sound by expansion. A checker that never expands them needs their indexed comparisons exported.

For [S139](directed-universe.md), paper design for review.
This is the reading order and the scope I would implement.
It replaces the earlier choice between ordinary and monic
declarations, the retained telescope test, and the
intermediate construction using a classifier of subobjects.
No change of kernel status is intended.

## 1. The change on the page

A carrier can lie over substitutions into a parameter
telescope. An entry specifies the substitution over which
its result lies. Keep the ordinary triangles and the
identifications of the terms in the boundary. In the new
parameter places changes are identifications. Ordinary
directed bases of §6 continue to have their directed maps.

For a written first operation over a fresh telescope:

1. Bound the object fields of the result grade from the
   input grades and fixed data.
2. Do the same for the object fields of the fresh
   telescope, unless the result has the identification
   of the two projections over their match.

A bound uses a fixed place, an input field at a specified
position, identification, old formation at its external
places, or the [comma step](directed-universe-family-contexts.md#4-use-as-a-general-bound).
Use the existing shorter prefixes and gaps. The input
positions can vary with the parameters. Supply all
their arguments. In particular a family of inhabitants
is stronger than separate proofs of mere inhabitation.

An entry may also range over an old first or last
formation derivation with its external membership
premises. Such an entry needs the identification
at its result and the membership sorts in the
[formation pattern](directed-universe-family-places.md#5-binding-a-formation).
A single application records a single derivation.
The new rule has no cases for inspecting its syntax.

Keep ordinary first and last signatures unchanged.
For last over substitution grades use the
[observation and branch translation](directed-universe-family-localization.md#2-last-include-even-the-proposed-successors).
Large final identification requirements on an ordinary
prefix use the [fixed parameter slot](directed-universe-family-places.md#4-cells-and-last-structures)
with the two displayed contractions. Check the ordinary
variance condition on the actual translation in all cases.

The first condition above applies to independent grade
diagrams, including dependent telescopes and position
families. It does not license arbitrary use of an earlier
witness operation to define the grade of a later operation.
An ordinary implementation can always use the ordinary
rules directly. The examples with dependent terms use
[matching and image descent](directed-universe-family-matching.md).

## 2. The universe

    First W over (A : ⋆)
        pr₁ ≡ pr₂ over the match on W ×_(A : ⋆) W
        W(A₀)
        inherit first formation
        inherit last formation
        for a : E → B, from W(B) and (b in B ⊢ W(a ↓ b)) give W(E)

The first entry is the ordinary image cell on the new
base. A match includes the equivalence of decoded
objects. The cell must lift that equivalence. A path
ignoring it would not suffice. The diagonal argument
gives uniqueness with its match. A₀ is previously fixed.
The two formation entries use the cell. The comma line
even passes the stronger bound on all parameters:
B is given, E is bounded by the comma step, and a is
a map. No test on the kind of B occurs.

By [exactness](directed-universe-family-contexts.md#2-exactness)
and the [given-family calculation](directed-universe-family-composition.md)
this gives the former closure class under the indicated
library hypotheses. The point in the comma premise ranges
over identifications, implemented by the old Core expression.
The family of names of a previous answer can be used as
the next fixed object. There is no numerical hierarchy,
operator for classification, or directed-universe-specific
term former. Binding a formation is substantive additional
strength. A finite list of earlier shapes would not serve.

## 3. Minimal implementation

The only genuinely new generative step is first with
the projection identification. Use one schema on
(i,A) with i in a fixed space I and A an object.
A presentation consists of names K → I, decoding F → K,
and the projection identification over I. Use ordinary
expressions for all these data, including the condition
on names as in [relative representation](directed-universe-family-carriers.md#1-old-data-used-by-the-rule).
I can always be given by Core of an old object.
There is no syntactic judgment sorting objects into
groupoids. The interpretation still uses the ordinary
theorem about Core.

For the object case take I terminal. For a predicate
on D take I = D and put the fixed terminal object in
every object field of its requests, including inputs.
Read out the part at (d,1) by ordinary matching. It
is monic by separation. Conversely a subobject of D
gives a separated family with constant terminal decoding,
since the equivalences of the terminal object contract.
Every predicate comparison over D translates along these
two constructions. In particular the working answer has
no extra values away from 1 in the full model: compare
to all of D with constant terminal decoding. The same
comparison can be registered in the table by the
constant output and its identity match. For induction
into a subpart of the readout use the same constant
family on that subpart. On a generated output the
assumed name is already over (d,1). Thus the two
cases of [the table proof](directed-universe-family-table.md)
need no independent formation assumptions. For the
indexed case keep the triangle to I in the supply
of triples and in every representation. The
[indexed proof](directed-universe-family-unified.md#6-existence-and-the-conditional-intersection-proof)
gives precisely this version.

For mixed first problems apply
[the split construction](directed-universe-family-splitting.md)
in the following order.

1. Generate bounds on grade fields. Use the choice
   towers for the grades and the bounded witness
   parameter diagrams. Only §§2–3 of
   [the auxiliary construction](directed-universe-family-reduction.md#2-bounding-grades-without-solving-for-witnesses)
   are needed here.
2. With a *variable ordinary family* T of parts, form
   the ordinary first expression A(T) for the remaining
   operations. The fixed inputs from T are given before
   the signature.
3. Generate the parts M. At each probe T use the actual
   arguments in T and A(T). The only recursive premise
   is inclusion of T in M.
4. Return M and the ordinary A(M).

The decomposition is by the structural cells already
written. It introduces no second surface sort. Step 3
quantifies over actual diagrams by a rule with a fresh
telescope. It neither forms their total nor presupposes
a space of all T. The old proposal to name an image
of all sets of positions would have needed an extra
bound. The split proof removes it. In the pure universe
case use the direct declaration and omit all four
auxiliary steps.

## 4. Evidence and limits

| Question | Result and dependency |
| --- | --- |
| Why is the answer first against outside models? | [Restriction to the grades and ordinary initiality at each probe](directed-universe-family-splitting.md#5-simultaneous-universal-property). Uses the full interpretation and room for the working size bounds. |
| Why do the terms over a telescope match? | [One display per field](directed-universe-family-matching.md#6-raw-syntax). Uses the paper indexed interpretation on visible derivations. Hidden parameterized heads need their indexed comparisons or expansion of the problem. |
| What may the checker accept as a comparison? | [Ordinary proofs and substitutions of premises](directed-universe-family-implementation.md#1-forwarding-as-a-substitution), with all witness squares. No inference from sampled instances. |
| What happens to substitution and computation? | [Fixed closed heads](directed-universe-family-table.md#3-structural-checks) and the [comparison contraction](directed-universe-family-implementation.md#4-the-comparison-telescope-and-its-contraction). Computation is propositional. The rule does not extend (nat) to a varying object being named. |
| Why does gluing work for mutual dependence? | [Conditional closure inside the actual syntax](directed-universe-family-table.md#4-relative-lifting-of-the-table) and [the probe argument](directed-universe-family-splitting.md#6-structural-and-gluing-consequences). Relative to ordinary gluing, syntactic point and readout hypotheses. |
| What was run? | [Structural and finite tests](directed-universe-family-implementation.md#6-executable-checks). The post-typing pass takes the old judgments as inputs. The proofs are on paper. |

There is a deliberate difference between absolute comparison
in the full model and the syntax of closed applications.
Use [rigid competitors](directed-universe-family-parameters.md)
when stating validity at every assignment. Merely satisfying
all finite closed comparisons permits the
[missing cuts](directed-universe-family-spectrum.md).
The new proof does not reverse that result. Canonicity
is for the closed table, or after a checked specialization.
A free competitor may itself contain undecided data.

This proposal supplies sufficient rules, without a
completeness claim for all semantically admissible
signatures. The remaining work for adoption is independent
checking of the paper inputs and the new arguments, followed
by mechanization of the table and translations. In particular
no Rocq theorem about the enlarged calculus follows from
the executable examples.
