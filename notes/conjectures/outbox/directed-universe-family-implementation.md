# Comparison data for the split construction

This supplies the interface used in
[the simultaneous proof](directed-universe-family-splitting.md).
The issue is most visible when the target is itself a
generated solution. A target clause can be used under
a fresh telescope by **translating its premises**.
Invoking its introduction head on a free object variable
would be unsound.

## 1. Forwarding as a substitution

Write a generated clause as a telescope of old data,
a diagram of positive premises, and one output over a
specified grade. When checking closure of a target
part N, use the source telescope with the premises
read in N (or in its restriction). Permit two leaves.

* Give ordinary terms exhibiting the required output
  in N, checked under these hypotheses.
* Name a clause of the earlier generated target.
  Give an ordinary substitution to its data context,
  proofs of its premises in the target, and an
  identification of its requested output with the
  source request, including the comparison of grades.
  For a diagram give the substitution on its actual
  restriction. A pullback along parameter maps or an
  explicitly checked cover with descent of the monic
  conclusion is allowed. The minimal test can require
  the same parameter diagram.

In the second case the checker stops at this data.
It never invokes a new operation under the hypothetical
parameters. Each supplied proof is checked by the old
checker in the generic context. No new comparison can
be cited in those terms. For formation forwarding
match kind and external-slot discipline, with a single
specified inclusion of the supplying families that
acts on membership at every slot. At use compose at
the actual shorter prefixes. Do not compare a list
of sample signatures.

This extends literal copying by a substitution. The
full-model proof uses the target action on the translated
data. In the [relative proof](directed-universe-family-table.md#4-relative-lifting-of-the-table)
interpret the substitution and premise terms on the
given glued assignment. Supply the syntactic output
label of the target using the current syntactic comparison
on the source output, transported across the supplied
identifications. Apply conditional closure of the
already lifted target. This gives the required lift over
the same syntax. For a cover use the image test in the
ordinary calculus with its comparison, or omit the
cover option. In particular no comparison is assumed
to exist at all hypothetical data in the syntax.

## 2. What a target supplies

Fix the computed grades R and the position diagrams J
for the witness operations. A target restricted to R
has parts N, witness carriers V and the ordinary
operations of a witness algebra at N. For each generated
implication supply a leaf of §1 at the fresh probe
T ≤ N. This is the precise finite certificate used by
the comparison. It can prove closure using the actual
composite

    A(T) → i*V,    i : T → N

from the ordinary first rule. For a candidate presented
only by its displays, any such certificate gives the
comparison. It need not provide the original operations
on arbitrary inputs in order to receive that map.
If calling the candidate a **model**, require its
actions too. In the full interpretation a genuine
model supplies the closure condition by
[the split proof](directed-universe-family-splitting.md#5-simultaneous-universal-property).
An ordinary implementation of a model can give the
corresponding generic term with arbitrary V inputs,
then precompose by the displayed lift. A target with
only rules for closed instances must use forwarding
or supply the uniform proof separately.

For the comparison to a larger generated solution
here are the data in more detail. Suppose the grades
and diagrams have maps

    r : R → R′,     j : J → J′

over the underlying grades and operations, preserving
the position diagrams by pullback with the specified
identifications. For example use a comparison of the
two bound families, constructed by §1, and the maps
of choice towers and matches induced by it. In syntax
supply the actual ordinary maps and comparisons.
Put N equal to the pullback of the target parts M′
along r and V equal to the pulled-back witness algebra
at N. The latter uses j on instances and the position
matches on arguments. Over T ≤ N the ordinary lift
into V sends every supplied source witness argument
into the target witness family. Compose the T inputs
into M′. Use **the whole M′** as the probe of the
target implication. The target witness expression is
then A′(M′), its actual earlier solution. Its recursive
premise is identity. These are precisely ordinary
terms for the substitution of §1. The only outstanding
conclusion is the forwarded output. In particular the
argument does not assume the inclusion M → N that
is being constructed.

For a family of parameters use the pulled-back whole
M′ and the indexed comparison to the constant solution.
For an inherited action compose slot membership with
the supplied T → M′. Neither case needs an operation
mapping a varying ordinary object to a choice of code.

## 3. Actual use of a constructor

At a closed diagram name the input grades from its
arguments. Use the field implications for the
auxiliary bound as needed, then name the retained
instance by matching. For an output in a witness sort
apply the ordinary operation over J. For an output in
a part take T = M, its identity inclusion and the
actual arguments in A(M). Use the corresponding
closed introduction. If a target is fixed first and
many instances are wanted, name the whole parameter
diagram once wherever its presentation is available.

Here is the promised step from points to a directed
argument object. Given f : E → R into a space and
a monic M → R, suppose f restricted to Core(E)
factors through M with the triangle. Then f factors
through M. A monic map between spaces is fully faithful:
its diagonal is invertible and the arrow objects of
both spaces are equivalent to the respective identity
sections. Substitution in the full-faithfulness square
reduces its comparison to the diagonal. Full faithfulness
is preserved by pullback since the arrow object preserves
pullbacks. Thus E ×_R M → E is fully faithful and the
given lift supplies its section on Core(E). Apply (E′)
of [chapter 6](../../../spec/06-limits-representables.md).
Uniqueness with the triangle follows by the pulled-back
diagonal. The premise is one actual map on Core(E),
never a list of separate answers at closed points.

## 4. The comparison telescope and its contraction

Over the fixed restricted target record successively

1. the maps i : M → N with their triangles,
2. the ordinary §6 comparison of A(M) to i*V,
3. any requested finite list of preservation cells at
   the other output operations, with the matches.

The first line is inhabited by the certified comparison
and contractible by the monic diagonal. At a variable i
the second is inhabited and contracted by the old
(lift) and (unit). Its boundary includes i on arguments
from M. The third is automatic by the target projection
cell. For example the two composites on a common source
give a map into the pullback of the target with itself
over the grade. Apply the cell over that match. Any
two such comparisons agree over the boundary by the
diagonal equivalence. This applies successively to
higher preservation identifications.

For a dependent motive first move i to its centre
using cylinder induction, transporting the remaining
data. Use ordinary (unit) on the witness comparison
there and then contract the final cells. Equivalently
contract the tail first with the earlier data variable.
At the chosen comparison the paths on the first and
last blocks are identified with reflexivity since
their path spaces are contractible. Use (ind) with
its computation comparison there and (unit-β) in the
middle. This proves propositional computation for
ordinary motives on the displayed finite data.
The infinite collection of potential uses of a binder
is never made into a raw telescope.

Composition uses composition on the parts, and the
composite of the two ordinary comparisons after
restricting the latter along the first part map.
The comparison at an input is the composite of
its two triangles, as follows by the evaluation
of the relative product. Unit and associativity at
maps **out of the first answer** follow by the
preceding contraction. For arbitrary old witness
structures use the existing §6 composition rules.
This is a statement about the represented comparison
data. There is no additional (nat) on the indices of
a large rule.

## 5. Checking and specialization

All decisions in §1 are on supplied syntax. In
particular the compiler never searches for r or j.
The actual block for an unrestricted competitor can
be used as a rigid hypothesis with its specified
witness data and action interfaces. To discharge
the generic self-test use N = M and V = A(M).
The witnesses are those of the answer and each
positive clause forwards to itself with the given
probe. The comparison can be the closed self-map
or the identity with its ordinary comparison.
This gives the [prefix retraction](directed-universe-family-parameters.md#2-substitution-and-a-retraction)
on these interfaces. Make one replacement per
reference and translate dependent suffixes once.
Only implementations preserving the types and
forwarding certificates can be substituted.

For a change of fixed prefix the construction of the
old operation telescope at T commutes with ordinary
substitution by recursion on its displayed fields.
A(T) means the old head at that telescope. Its
substitution is the head at the substituted telescope.
No search for another initial object is involved.
After substitution through the table use the
[old structural argument](directed-universe-family-table.md#3-structural-checks).
Equivalent implementations require explicit transport
and remain distinct expressions.

## 6. Executable checks

The [new structural pass](directed-universe-family-splitting-check.js)
uses the entire telescope for a witness conclusion and
only the result bound for a conclusion with the projection
cell. It tests 23 examples, including a family of
nonunique inputs on an unbounded parameter, scope of
nested fixed places and transport at a supplied boundary.
It takes handles to old typed data as input. It does
not implement the old checker or verify the translation
into Rocq.

A second test ranges over 65,536 systems of monotone
implications on two part bits and two witness-support
bits. Each of four outputs takes an arbitrary subset of
four specified guards. Simultaneous closure, intersection
of all closed subsets, and solving the witness bits at
each probe then the part bits agree in every case.
These calculations test support only. The script
also checks the counterexample to dropping an argument
section. For the two-element set over the one-object
groupoid whose loop acts by swapping the elements,
the fibre is inhabited but there is no invariant
element. The true operation cannot be activated by
that family of points. A test on the mere support
would activate it.

A third test checks witness maps directly. Start with P₀,
two constructors a,b into W₀ from P₀, P₁ from W₀, a
constructor c into W₁ from P₁ and W₀, P₂ from W₁,
and a further constructor d into W₀ from P₂. Thus a
new W₀ witness becomes available after the cycle has
been traversed. Every model has all three predicates.
At that tuple of predicates the ordinary answer has
W₀ = {a,b,d} and W₁ = {c(a),c(b),c(d)}. For all
target sets of sizes one through three with all choices
of the constants and c, exactly one pair of functions
out of these sets preserves the constructors. The
script checks 596,588 pairs in 1,090 labelled targets.
Identifying a and b would lose the comparison to
704 of the targets. This checks actual preservation
in sets. Higher preservation uses the §6 argument.
