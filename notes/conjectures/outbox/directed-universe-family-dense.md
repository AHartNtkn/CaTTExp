# Failure of positive leastness under the closed negative rule

For [the negative assertion](directed-universe-family-closed.md).
Here is a countermodel under the same [split-site inputs](directed-universe-family-sheaves.md#1-inputs-and-claim)
and the classical cut calculation of the negative proposal.
It concerns the older system with all closed induction lists,
ordinary formation, and all permitted guarded negative assertions.
It does **not** interpret a new elimination into arbitrary test
parameters.

There are two conclusions.

1. Even the positive finite first test on the worked universe
   is underivable. There is a *closed* finite competitor for
   which actual comparison fails.
2. In the same model the answer need not be least among families
   closed under **all** ordinary formations. This time the smaller
   competitor is semantic. It has no designated test interface.

The second point requires an extra construction. The finite
competitor in the first point really does lack ordinary closure.

## 1. An output invisible on a dense open

Use the [stage site](directed-universe-family-limit.md#2-the-site-and-the-jump)
of height κ. Every nonempty basic open contains an isolated
singleton. Fix an inaccessible λ above the entire site and
background, with further room for the finite table. Take the
sheaf X whose sections on an open containing the greatest stage
are the discrete set λ, and whose sections elsewhere are 1.
Use identity transitions between top neighbourhoods and the
unique restrictions to 1. This is a sheaf. In a cover of a
top neighbourhood some member contains the top, and any two
such members agree on an intersection containing the top.
Equivalently use the direct image from that point.

X restricts to the point on every isolated singleton. It has
no λ-small presentation on any neighbourhood of the top.
The value on that very neighbourhood already forbids one.
In particular it cannot even locally be represented there by
a λ-small sheaf.

## 2. Interpret every formation answer

For each such problem take an auxiliary supply S as in
[split-site §7](directed-universe-family-sheaves.md#7-later-carrier-declarations),
above λ, X, the earlier coefficients and the required fixed
data. In the sheaf of labels of S take the least subobject
closed under the old finite graphs, the relative run operation,
every ordinary diagram at a retained input, and

    whenever 1 occurs, X occurs.

Read the last two clauses on every restricted site. In the
last clause both objects are restricted to that site. In the
ordinary clause allow all ordinary parameter assignments on
that site. In particular the clauses are stable under further
restriction. The individual bound theorem in split-site §7
makes S itself eligible. Intersect all eligible subobjects.
These are subobjects of a fixed small sheaf in a larger ambient
presentation. Membership in their meet is simultaneous
membership. The clauses persist under meets, using monotonicity
of Run. Alternatively use the ordinary first predicate on S
with two additional graphs. Take the union of the input-output
images of the diagrams in S × S, including all restrictions,
and the graph of the one extra pair. Membership in the first
union means local representation by actual diagrams. Closure
for this graph is equivalent to the stated diagram clause by
descent of membership. The ordinary predicate is least by
recursion. The [restriction lemmas](directed-universe-family-gluing.md#1-two-internal-restriction-lemmas)
and the outside proof of split-site §7 apply unchanged.
Interpret blocks without formation by their original rules.

Every named formation answer preserves the extra implication,
including answers with very different seeds. For any permitted
list its ordinary test predicate in the answer therefore inherits
the extra step. Indeed over a retained point input the X output
exists in the answer and the pair passes every implication on
the list, also on all smaller opens. For the analogous ordinary
step restrict the given diagram to each test's input membership
locus. The [usual converse](directed-universe-family-tests.md#4-the-universal-property)
then gives closure. The old restriction lemmas put this predicate
among the subobjects intersected, so the requested inverse
exists. The argument allows later lists and supplementary
closed declarations. X is a semantic choice common to the
interpretation, never a fresh syntax parameter.

## 3. All the guarded assertions hold

Here is a useful locality check. At an isolated singleton the
answer is the least classical support for its ordinary diagrams
and old steps. To see minimality, let B be any eligible subobject
of the restricted supply there. The extra implication is identity
there. On S impose only the condition that the section restrict
into B whenever the singleton lies in its domain. This defines
a subobject by descent. It is closed under all the clauses of §2.
For runs use commutation of the ordinary relative last predicate
with restriction from [split-site §6](directed-universe-family-sheaves.md#6-generic-points-and-strict-choices).
All ordinary diagrams restrict and X becomes 1. Hence the answer
restricts into B. For eligibility of the restriction itself one
can use the fixed graph description. Over a singleton its union
contains every local diagram by construction, and every section
of that union comes locally from a diagram. The ordinary first
predicate restricts by the same §6. This avoids assuming that
restriction generally preserves an external intersection.

Consider any [guarded instance](directed-universe-family-closed.md#4-a-finite-guard-for-other-signatures)
in the table. At each isolated singleton the finite criterion
holds by restriction of its supplied proofs. There the finite
restriction of the answer is a full cut by the classical
presentation argument. It is therefore closed under all local
ordinary diagrams, and inherits the old steps. Minimality just
proved forces it to be the entire answer at that singleton.
In particular the proposition P of a **whole section** has a
section there. A section of P → 0 over any nonempty open
would restrict to a contradiction at an isolated singleton.
Thus P → 0 is initial and the required map to 0 exists. This
checks even the global double negation used in the proposal.
No claim about preservation of double negation by stalks
is involved.

## 4. Two failed comparisons

Take the short formation universe at seed 1, with the worked
finite graphs supplied and the guarded assertion. It contains
X by construction. A genuine competitor Z for all ordinary
formations is the full family of λ-small sheaves from split-site
§7. Its total and ordinary closure use λ above the site.
Its outside property follows by size detection, classification
and separation in that same supply. It cannot represent X on
a top neighbourhood. Therefore F ≤ Z fails. Even the extra
negative assertion on F does not entail this semantic comparison.

For a closed comparison declare W by the worked **finite** rule
at seed 1. It is interpreted as before. The generating graphs
on F and W use the same comparisons up to separation. If P
held, [ordinary finite comparison](directed-universe-family-carriers.md#5-absolute-first-comparison)
would put F in W. But W lies in Z by that same comparison
applied to W with target Z. Hence P fails, as does F ≤ W.
All the positive and negative entries checked above are still
available. In particular failure here means absence of a global
section, not a proof of negation.

For a version independent of the extra output, omit that step
throughout §2. The verification of §3 is identical. F contains
the [specific ordinary proposition](directed-universe-family-sheaves.md#8-one-specific-independent-judgment)
P′ by ordinary formation and packing at seed 1. W misses P′
at the top. Thus even the intended least diagram interpretation
cannot generally satisfy positive **finite** firstness. Its
positive firstness must include a constructor for formation.
This is exactly the distinction made by the
[schematic image proposal](directed-universe-family-image.md).
