# Independent check of induction with tests

I read [the rule](directed-universe-family-tests.md), [the proof](directed-universe-family-tests-proof.md)
and [the comparison](directed-universe-family-common.md) at `2d794890f`.
**The simultaneous lift works for the closed scheme, relative to the
stated old inputs.** The important distinction is between computing
the auxiliary relation in the final syntax and interpreting an
actual induction entry in the comma. They have different dependencies.
I found no need for an agreement axiom in the pure scheme.

I take [family gluing §§3–6](directed-universe-family-gluing.md#3-inputs-to-the-relative-proof)
as hypotheses, including relative classification with its triangles,
the ordinary mixed predicate with prescribed projection, and old readout.
I also use the parameterized ordinary size result at **each** adequate
cut, including its treatment of nested signatures and boundary terms.
This is a check of the extension at paper level. I have no independent
proof here of those inputs or of the visible generic-point interpretation
needed for literal packing.

## Dependencies of the lift

With n formation answers and r original formation uses it suffices
to add n maximal inductions and at most nr formation entries, apart
from ordinary definitions and proofs. For one use write Mⱼ for the
pullback to P of input membership in answer j. In the final syntax
the new entry on Mⱼ gives output membership there. For the use
on Mₖ, the j-th implication asks for exactly this conclusion pulled
back along Mₖ ×_P Mⱼ → Mⱼ. Stability of images and the identifications
of the two reindexed outputs suffice. No equality between chosen
witnesses on the intersection is needed. Thus even the *added* entries
can be interpreted without another round of preparation. If n is zero
the original finite lift suffices.

There are three stages.

1. Form the enlarged term model. The syntactic first predicate on
   answer i with the maximal graph covers that answer by the appended
   inverse. This fact is available even when its proof head has no
   assigned semantic component yet.
2. At declaration i use that syntactic graph and the already lifted
   coefficients. The semantic restriction on pairs refers only to
   semantic decodings and a fixed class of cuts. Take the mixed first
   predicate on the supply Sᵢ and transport its projection by step 1.
   Keep the inclusion Uᵢ → Sᵢ and its decoding comparison. Its closure
   says **every** Qᵢ edge with input in Uᵢ has output there, even if
   the output was initially known only in Sᵢ.
3. Interpret each requested proof head when its actual parameters
   have been lifted. Later tests in the maximal syntactic graph do
   not occur as semantic parameters of step 2. For an early formation
   entry their syntactic implications already exist by preparation.
   For an early induction entry only the tests named in that entry
   require semantic interpretations.

This uses a single term model throughout. Replacing it by a growing
sequence of prefix models would require compatibility results for
the successive point functors. The proof avoids that obligation.
The phrase “a finite list of size cuts” in the proof's opening is
accurate for preselected bounds. With successive choices the actual
construction tests all adequate cuts in a fixed ambient range.
Only finitely many are used to transfer labels. The background for
that range must cover the enlarged syntactic presentation. It need
not contain all later semantic coefficients. Those coefficients are
allowed in the old finite graphs at their own stages. The single-input
tree rule must still check **all** external object slots, including
bases and fixed extensions. An unrestricted later coefficient as a
nullary tree could violate the implication at an earlier cut.

## The two maps involving Q

For formation the lifted premise and separation label the input.
In syntax the requested head labels the output and the prepared
entries give a map to dᵢ over the whole parameter. The size lemma
at every cut gives the semantic implication and in particular the
bound for classification at i. The output triple has the indicated
syntactic comparison. Consequently the two label comparisons carry
the semantic pair to G of the pair underlying the syntactic map.
Composing with G of that map gives the required point of the pullback
of G(dᵢ), including its triangle. Closure from step 2 gives the output
in Uᵢ. At no stage do the prepared formation heads have to supply
semantic proofs before their own turn.

For induction fix a test j. Let E be Qᵢ restricted to Uᵢ on both
ends and let R → E be the representation of its input in Uⱼ.
By separation R represents the antecedent of the desired implication.
Over R keep the actual j-label c and equivalence at the input. In
syntax evaluate the j conjunct of dᵢ. Separate the output to get a
label e with its decoding equivalence. Transport every conjunct
along both equivalences. This gives a **map**

    R_s → dⱼ   over (c_s, e).

The semantic output on R fits the j bound by the input equivalence
and the cut condition on E. The triple lemma now provides a label
in Sⱼ over R with projection e and comparison. Pair it with c mapped
into Sⱼ. The displayed map supplies the G(dⱼ) part of Qⱼ by the
same pullback calculation as for formation. The cut condition is
invariant under the two equivalences. This is why merely checking
a truth implication between semantic supports would be insufficient.
The Qⱼ constructor, with c already retained, puts the output in Uⱼ.
Transposing output membership along R → E proves the actual glued
implication. The argument also works for j = i. It never applies
the requested induction inverse or assumes that G preserves implication.

Finally let B be the actual first predicate on Uᵢ for the requested
list. Given a Qᵢ edge in Sᵢ with input in B, first retain its output
in Uᵢ by step 2. Only **then** is it an edge of E, so the preceding
inclusion and B's constructor apply. The two old restriction lemmas
give the other steps, using absorption of runs by Uᵢ. Recursion on
Sᵢ gives Uᵢ ≤ B. Monicity identifies this with the required inverse,
and proof irrelevance gives the prescribed syntactic witness. For
an empty list the implication step is vacuous. An old finite block
without the formation option must keep its original graph.

## Leastness and ambient comparison

In the full proof the intersection uses a fixed interpretation of
ordinary trees with arbitrary legal parameter assignments. This is
essential for the point-diagram argument. Restricting that interpretation
to parameters denoted by a given closed table would lose the inference
from a semantic point to a formation instance. With the full reading,
each retained input sends every tree output into every test containing
that input. Thus the first restriction for any list is again closed
under trees. The old restriction lemmas put it among the subobjects
intersected. For an outside competitor its singleton test suffices
for comparison, regardless of its size relative to the auxiliary cut.

In [common §1](directed-universe-family-common.md#1-compute-in-either-family)
listing the *other ambient family* provides exactly the missing output
label for transfer. Membership in a listed test depends only on the
decoding, so all conjuncts transfer. The intersection description
needs a retained input or an appropriate local existence proof. For
example with no productions, identity observation and no successors,
the run operation is identity. The empty predicate is closed under
every one-input edge, even on a nonempty listed ambient family closed
under formation. Here the one-family intersection can be nonempty
while the calculated restriction is empty.

I reran `python3 notes/conjectures/outbox/directed-universe-family-tests-check.py`.
It returned 92,736 problems, 58,832 ambient pairs, 32,640 proper
upper approximations and 50,880 strict decreases. This checks discrete
supports with a seed. The proof over R above addresses the extra
comparison data absent from that experiment.

The optional collector extension in common §3 requires its own
stronger maximal induction instance. Ordinary occurrence in C gives
no row witness. With the stronger syntactic test, form the prepared
entry over the groupoid of input representations in C. The old
formation rule then has an actual input label. The common semantic
estimate and the old row constructor supply row membership on that
groupoid, which transposes to the stronger test. This part inherits
the [old uniform estimate](directed-universe-family-rows-proof.md#1-a-uniform-version-of-the-ordinary-size-lemma)
and uses no agreement across independent blocks.

## What follows

Readout may use further legal closed instances in the same scheme.
The argument gives no elimination of these instances from a frozen
prefix. A free test parameter needs specialization before this readout.
Finally, the larger common-row interpretation can forget its rows
and still pass all named tests. At a shared input agreement transports
the row and both packaged outputs. An unnamed smaller adequate cut
can still reject the larger answer. Absolute leastness therefore
uses the requirement that every eligible parameter be admitted while
keeping the answer fixed. The closed lift does not imply that requirement.
