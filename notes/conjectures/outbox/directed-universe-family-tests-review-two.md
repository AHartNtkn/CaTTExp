# Independent review of induction with tests

I read [the proposal](directed-universe-family-tests.md),
[its proof](directed-universe-family-tests-proof.md) and
[the comparison](directed-universe-family-common.md) at
`2d794890f`. I would use the pure test rule for the stated
purpose. The full-model proof and the relative closed readout
look sound under the inherited hypotheses. The most important
qualification concerns **which families can serve as tests**.
Even a previously declared family can witness failure of absolute
leastness in a model of the closed rules. There is a short example
below that needs no collection estimate.

## 1. What induction determines

For a fixed separated F with (gen), outside (last) and E₁,
the singleton test at Z gives comparison by evaluation on
membership in Z. The ordinary steps need the production restriction
proofs and inclusion of the run family in Z. Separation of Z is
needed only for the upgrade from support to contractible cartesian
comparison. The proof works over the whole representation image.
Choosing a label of a possibly unseparated test at each point
would be unjustified.

Conversely let B be the ordinary first predicate for a list.
Represent the input of a formation in F restricted to B and the
output in F. Over the **subobject** where the input occurs in H,
the restricted formation gives output membership in H. By the
relative product adjunction this supplies one conjunct of the
edge. The constructor retains the output in B. This argument uses
stability under restriction of the tree, the image and E₁.
The old restriction laws give the other generators. For (last)
classify in F and take the image of the resulting state map.
Its observations lie in B and successors stay in that image, so
the run constructor retains it. Leastness against this restriction
therefore suffices. Separation of F identifies the resulting
support inclusion with coverage of B over the original labels.

Thus in the full reading, even **singleton induction for every
eligible test** implies finite-list induction. Apply comparison
to the restriction just proved eligible. In the closed calculus
that argument has a missing premise if the restriction lacks a
test declaration. I would retain lists there. The comparison
with a free H is a theorem of an extended presentation. The
assertion that every eligible H can be interpreted with F fixed
is a further requirement on models. Neither follows merely from
having a substitution procedure for named instances.

## 2. A closed model with a smaller named competitor

In the classical setting of the proof take successive adequate
inaccessibles μ and ν for the point seed and small background,
with sufficient room above. First declare the old **finite**
universe problem without the ordinary option, with the full
worked finite list. Its answer W has the cut μ by the old cut
calculation. In this model it satisfies E₁ by the ordinary size
lemma. Its finite declaration gives it no test interface.

Interpret every problem **with** the ordinary option by the
intersection in proof §1 with one extra semantic closure condition

    if the point occurs, the discrete set of cardinality μ occurs.

Take the auxiliary inaccessible above μ and all required
coefficients. Keep every ordinary tree and every old closure
condition. The extra condition is invariant under equivalence,
persists under intersections and holds on the whole supply.
The previous (gen) and outside arguments apply without change.

Every named formation answer preserves the extra implication.
For any permitted list, its first predicate in the answer therefore
inherits the extra condition by the graph constructor, just as it
inherits E₁. By the defining intersection it covers the answer.
This validates **all** closed lists, including later tests and
problems with other seeds. It uses no special convention about
which finite proof will be inspected. The option without formation
still has the old interpretation.

Now declare the same worked universe problem with formation.
It contains the discrete μ, so it cannot map over decoding into
W. In fact its cut is ν by the same lower bound and closure at ν.
W itself is a family named in the table, semantically satisfying
every competitor condition. Interpreting a fresh test parameter
by W while retaining the larger answer would contradict singleton
comparison. This illustrates why “unnamed” should mean **unavailable
as a test**, even when the underlying family has a closed name.
The example concerns the stipulated closed grammar. A rule admitting
every semantically eligible named family would change that grammar.

## 3. Full soundness and the universe instance

For the intended full interpretation omit the extra condition.
Fix the universe of ambient interpretations of ordinary data
before taking the intersection. In particular the admissible
terms in boundaries must act as in the ordinary size theorem.
One cannot replace natural boundary data by arbitrary assignments
depending on the carrier. The reading with ordinary parameters
and the old grammar in proof §1 suffices. With that convention
the family of closed supports is a subset of the powerset of
the components of the supply. The full supply qualifies by the
individual size theorem. For runs use monotonicity into each
member of the intersection. The outside argument uses size
detection before classifying, and so imposes no bound on the
outside base. Applying §1 of this review to the first predicate
inside the intersection shows it is again a qualifying support
in the supply, even for tests that do not fit there.

The universe reduction uses a seed to start the nullary tree.
Over the two-point base the dependent total gives a sum of two
classified fibres, also with parameters. A finite tagged sum
then gives an actual single input, with pullbacks recovering its
slots. This checks the passage to arbitrary finite arity. The
literal point-context version still needs the cited visible term
interpretation for a map on the parameter groupoid. Once this
is granted, the two ordinary instances and the total graph apply
to one and the same family. None of this gives an enumeration
of results or closure of an empty test under nullary operations.

## 4. Audit of the relative proof

I checked the two possible dependency problems as follows.

* **Preparation.** Index the original formation uses by u and
  the answers by j. Write M(u,j) for the input membership
  subobject of the original parameter P. Add one use per pair
  on M(u,j). Its input is supplied by the defining pullback of
  the image, independently of the output. For this added use,
  a further test k has locus M(u,j) ×_P M(u,k). Pull back the
  output assertion from the (u,k) entry there. Transport along
  the two comparison triangles for the pulled back family.
  This gives the desired implication even if the (u,k) entry
  occurs later in the enlarged syntax. Only its syntactic
  assertion is used. No semantic lift depends on a future
  semantic lift. The maximal lists introduce no formation
  uses. With n answers and r original uses this requires at
  most n maximal induction entries and nr additional formation
  entries, apart from ordinary diagrams and proofs.
* **Transfer.** Over a Qᵢ pair of retained labels pull back to
  input membership in Uⱼ. Separation supplies an actual glued
  input representation there. On the syntactic projection,
  dᵢ gives output membership in the j-th answer. Separation
  gives a label and identification. Transport of both values
  gives dⱼ for the new pair. Semantically the input fits λⱼ,
  hence the output fits λⱼ by preservation of cuts. The triple
  lemma now classifies the output in Sⱼ with this syntactic
  comparison. The map to dⱼ supplies the triangle for the
  pullback of G(dⱼ), and equivalence invariance supplies the
  size condition. Closure under Qⱼ retains the output. Taking
  the relative product gives the actual glued implication.
  No preservation of implication or images by G is needed.

In the opposite direction actual formations satisfy the syntactic
graph by preparation and the semantic graph by applying the
relative size theorem at **each** qualifying cut. The common
background must bound all the required syntactic data after
preparation. Later semantic parameters can exceed a given cut.
This is precisely where the old theorem for ordinary trees with
bounded external slots and well-typed ends is required.

Finally, to use firstness on Sᵢ, a predicate closed for the
actual graph on Uᵢ must handle a Qᵢ edge with only its input
known retained. First retain its output by closure of Uᵢ.
Now the transfer just checked applies to the pair. The old
restriction lemmas cover productions and runs. This completes
the recursor argument including self-tests. The conclusion
is relative canonicity in the calculus permitting later closed
instances. It gives no proof that comparison terms live in
the original frozen finite table, or that arbitrary free test
parameters have canonical readout.

## 5. A derived way to admit more tests

The ambient comparison in [common §1](directed-universe-family-common.md#1-compute-in-either-family)
works by transporting the edge on the representation locus in
the other ambient answer. The intersection description requires
a retained input as stated. I reran the finite check and obtained
the four reported counts. It checks the support calculation only.

There is also a useful closed consequence. Let W belong to a
permitted list L and suppose the hypotheses for V = V_L(W).
On **any** answer F one has

    D_L(a,b)  ⇒  (F_a occurs in V ⇒ F_b occurs in V).

Indeed, represent the input in V, hence in W. The W conjunct
puts the output in W. Transport D_L to those W labels and use
the edge constructor defining V. Descend membership if needed.
This proof requires no firstness of F. Consequently induction
at a list M extended by V follows from induction at M concatenated
with L by the ordinary recursor. Formation for V is already
derived in common §1. Both uses of V as a test can therefore
be expanded in the closed calculus. More generally a supplied
ordinary proof of this implication for some admitted list, along
with the required formation instances, suffices for such an
expansion. This gives a practical criterion for some derived
tests without deciding whether an arbitrary scheme holds.

I would keep the collector adapter separate. Its stronger row
conjunct is justified by actual formation and its transfer needs
the common semantic estimate in the joint lift. The weak
membership graph alone gives no row witness. The pure proposal
avoids that estimate and fits the closed inverse style of the
original question. It still adds an ordinary formation scheme
and a choice of full model semantics. It is a result about
generation and comparison of the family, with the directed
classifier and the remaining applications relying on separate
arguments.
