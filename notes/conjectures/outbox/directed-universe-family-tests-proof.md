# Semantics and relative canonicity of induction with tests

For the [proposed change](directed-universe-family-tests.md).
The two proofs are quite different. In the full model intersect
closed supports **externally**. In the comma we need a first
predicate with the prescribed syntactic projection. There use
one finite graph involving all the tests of the proof. Its
semantic condition just preserves a finite list of size cuts.
There is no common bound function b and no cardinal estimate
for the family of all results of a definition.

## 1. Least full solution

Use the old [size, classifier and model hypotheses](directed-universe-family-gluing.md#2-full-model-existence).
Take classical choice externally, and an auxiliary inaccessible
λ above the data as there. Work on the support S of λ-small
values up to equivalence. In the ambient model read ordinary
trees with arbitrary assignments to their ordinary parameters,
including the terms on earlier boundaries. Closed heads used
as parameters may be abstracted as ordinary data of their
types. This gives one fixed notion of closure, independent
of the later choice of names. In the full model an occurrence
of a family is fibrewise existence over its parameter, so
closure under these single-value operations is equivalent
to E₁ on all the indicated diagrams. Use the point diagram
in one direction and evaluate at each parameter in the
other. No choice of representatives inside the calculus is
being asserted.

Intersect the subobjects of S closed under

* the ordinary finite production, observation and successor
  graphs on S and the relative run operation,
* every output of an ordinary tree from any one retained
  input, in the above reading.

This is separation on a set of components in the metatheory.
For example use a skeleton in an ambient universe with the
set of finite derivations and the sets of their interpretations.
The whole S satisfies the clauses by the old individual size
lemma. There is no need for an internal classifier for all
trees. Every clause persists under intersection, for runs
by monotonicity. Write T for the intersection. The old
[restriction lemmas](directed-universe-family-gluing.md#1-two-internal-restriction-lemmas)
give (gen) on T. For an outside coalgebra use size detection
and classification in S. Its image is a run observing T
and hence lies in T. This is the outside (last).

Take **any** finite list L of formation-closed tests in the
ambient model. They need not fit below λ. Compute T_L inside
T. The restriction lemmas put its old closure steps back
on S. It is closed under ordinary trees by the
[converse](directed-universe-family-tests.md#4-the-universal-property).
In detail, if an input lies in T_L, the output is in T
and occurs in each test in which the input occurs. So it
is reached by the edge constructor on T. Thus T_L is one
of the subobjects intersected and equals T. This proves
all induction instances, without predetermining the tests.

Against any other eligible algebra Z, including one outside
S, take the singleton test Z and the membership predicate.
This proves comparison as in §4 of the proposal. In particular
two choices of λ give the same support and a unique comparison
over decoding. Equivalently intersect Z with S and use
the one-way graph restriction and run argument directly.
For the universe problem this gives the first adequate cut
by the old finite lower bound and the ordinary size lemma
at that cut. No upper bound needs to dominate a chosen row.

## 2. Finite preparation for the comma

Use the [old relative assumptions](directed-universe-family-gluing.md#3-inputs-to-the-relative-proof),
including the model of finite syntax, ordinary first predicates
over a fixed graph, the triple lemma and readout. We prove
canonicity for a finite **closed** derivation. List all its
formation answers F₁,…,Fₙ, also those not used as tests.
There may be arbitrary interleaved old declarations, finite
problems with no ordinary formation option and standalone
last declarations. Prepare the following additional closed
instances **at the end**.

1. For each Fᵢ take induction at the complete list L* of
   these n answers. All answers already exist and this adds
   no family.
2. For each original E₁ use from A to X over P and each j,
   take the same use for Fⱼ on the subobject Pⱼ where A
   occurs in Fⱼ. Pull back the given identification and
   tree. Membership of A over Pⱼ is tautological by stability
   of the representation image. Nothing claims that X
   already belongs to Fⱼ there.

These are legal applications of the very rules being proved
sound. They are used as facts in the **syntax**, before
assigning their lifts. This preparation terminates. An
application added in step 2 over Pⱼ restricted once more
to Fₖ has the needed consequence by pulling back the
application over Pₖ to the intersection. Only the conclusion
as a proposition is needed. The two reindexings of X agree
with the corresponding pullbacks by the ordinary comparisons.
No new tree or family is needed for step 1.

One convention about the conclusion matters here. This
proves readout by a derivation with admissible further
instances. It does not erase those instances from a frozen
table. One may take the system of closed heads indexed by
their finite earlier data with uses expanded in dependency
order. The preparation then just selects more such heads.
If a fixed finite theory with no further instances is the
object of study, this proof does not apply as stated.

## 3. One graph for the whole proof

Fix the term model of that enlarged finite list. Denote
syntactic projections by a subscript s. For each i take the
**syntactic** relation

    dᵢ = D_{L*} on the labels of Fᵢ,s.

It has a useful change of labels law. Given a pair related
by dᵢ and a representation of its first value in Fⱼ,s,
evaluation at the j-th test gives membership of its second
value there. Separation gives the representation with
identification. The resulting pair is related by dⱼ.
Indeed at every test both memberships transport along the
two value identifications. These are old terms with the
pair and the identification as parameters. There is no
hypothesis about the two label spaces being equal.

Choose the proof bounds λᵢ in declaration order as for the
mixed lift, all above the syntactic data. They need not
all be known at the first step. To avoid a forward reference
in the proof below use at stage i the relation on semantic
sizes

    L ⪯ N    iff    at each adequate inaccessible ρ above
                     the fixed syntactic background,
                     L small at ρ implies N small at ρ.

The fixed background includes the data for the ordinary
relative size lemma. It is chosen once for the proof.
Every λᵢ is among these cuts. One can bound the quantifier
by the ambient universe. The condition is invariant under
equivalence. Every finite ordinary tree from L gives such
an N by the ordinary size lemma **at each cut**, without
a uniform enumeration of outputs. The direction in the
display is from input to output. For a set-sized
version use the inaccessible cuts up to and including an
ambient inaccessible above all the working cutoffs. The
predicate selects a union of components of each small space
of pairs. One could use just the finite list of actual cuts
if fixed in advance.

On the [supply Sᵢ of triples](directed-universe-family-gluing.md#4-a-supply-of-relative-values)
use the following glued graph Qᵢ.

* Its syntactic projection is dᵢ.
* Its semantic part is the pullback of G(dᵢ) on pairs of
  labels, restricted to L ⪯ N for their semantic values.

Keep the comparisons of the triples. G preserves the diagonal
test for monicity. **Do not** identify G of a syntactic
implication with the implication between its semantic
interpretations. In particular Qᵢ is an auxiliary graph,
not yet the interpretation of a graph of tests.

Use the old construction of Γ,O,D on Sᵢ. Add Qᵢ with its
two projections as input and output and take the ordinary
mixed first predicate Uᵢ in the comma. It uses a fixed
graph, so no new comma rule is required. By preparation
step 1 its projection to syntax is equivalent to Fᵢ,s
over decoding. Transport to this projection as in
[the original lift](directed-universe-family-gluing.md#5-lifting-the-mixed-problem).
The old restriction proof supplies (gen), closure under
Qᵢ and absorption of runs. The mandatory separation tests
and later outside tests lift as in that proof. The only
use so far of later answers is their **syntactic** occurrence
in dᵢ. There is no dependence on later glued interpretations.

## 4. Two inclusions, in opposite directions

**Actual formations go into Q.** At an E₁ use for Fᵢ
the input occurs in Uᵢ by the lifted premise. Use separation
to label it. The syntactic output label exists by the new
syntactic head. By preparation step 2 the pair has a
syntactic map to dᵢ over P. For every test the premise of
the implication is exactly the pullback to Pⱼ. This also
works at the added formation uses by the intersection
calculation in §2.

At each semantic parameter with its comparison, the given
tree proves L ⪯ N. In particular N fits at λᵢ. The
triple lemma classifies the output in Sᵢ over the whole
parameter with the specified syntactic comparison. Pair
this with the input. Its comparison to G of the syntactic
pair lifts to G(dᵢ) by the displayed syntactic map,
transporting along the comparison triangles. The remaining
semantic condition has just been checked. This is a map
to Qᵢ. Its constructor now puts the output in Uᵢ and
lifts the image inverse with the prescribed syntactic
witness. This is the direction needed for introduction.

**Q goes into each actual induction graph.** Restrict Qᵢ
to pairs in Uᵢ. For any test Fⱼ already interpreted, pull
back to the locus where the input occurs in Uⱼ. There
we have a representation by separation, hence an actual
identification of the two input values. On the syntactic
side use the change of labels law of §3. At each semantic
parameter L fits at λⱼ because it is identified with the
value in Uⱼ. The relation L ⪯ N makes N fit at λⱼ too.
The triple lemma therefore puts the output in Sⱼ with
the indicated syntactic comparison. The pair lies in Qⱼ
by the syntactic change of labels and invariance of ⪯.
Its input is in Uⱼ. Closure under Qⱼ gives the output in
Uⱼ. This gives a glued membership over the whole locus
and proves the required implication by the relative product
adjunction. We have proved, for every requested list L₀,

    Qᵢ restricted to Uᵢ  ⊆  D_{L₀} computed on Uᵢ.

The proof uses only the generating edge constructor of the
other restriction. It does **not** use the induction inverse
that is being lifted, nor any earlier conclusion about the
interpretation of an implication. In particular j = i is
harmless.

Compute the actual ordinary first predicate B for L₀ in Uᵢ.
It is closed under Qᵢ by the inclusion. As a subobject of
Sᵢ it is still closed for that graph, since Uᵢ already
contains every Qᵢ output at a retained input. The old
production and run restriction lemmas supply its other
steps on Sᵢ. The first recursor defining Uᵢ gives Uᵢ ≤ B.
This lifts the requested inverse. These arguments work in
table order, since every test of an actual induction use is
earlier than that use. They also lift the maximal tests added
at the end. Properties lift with the required comparisons
and all new entries are closed. Apply the old readout.

The two inclusions are deliberately asymmetric. An auxiliary
edge can carry more information than a displayed implication,
and a syntactic implication alone cannot change a size bound.
Neither a classifier of all families nor a relation chosen
by an answer occurs in the new syntax.

## 5. Scope

This is a relative paper proof for the closed rule, with
the old inputs in §§1–2. The full interpretation supports
arbitrary test parameters because the proof of §1 applies
to every such list with the earlier answers unchanged.
For readout of a specialization expand it to the closed
proof first. I claim no canonicity for a new arbitrary
constant satisfying unspecified hypotheses. The reviews of
collection predate this argument. The two points I would ask
a reader to audit first are the simultaneous syntactic
preparation and the inclusion into the actual implication
graph in §4.
