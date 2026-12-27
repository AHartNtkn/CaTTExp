# Taking the image of a scheme of diagrams

For [S139](directed-universe.md). There is a constructive solution
if we generalize **image** as well as the carrier of first. It puts
the extra strength at a different place from
[negative induction](directed-universe-family-closed.md). It works
for the one-point example too. No particular finite operations have
to be present, no membership proposition has to be stable, and
there are no test parameters.

The price is worth spelling out. The universal property of this
image takes a **proof for each diagram**. A proof-producing rule
checked uniformly is enough. The distinction between having this
rule and being able to solve any particular finite batch of problems
is essential. See [proof checking and limitations](directed-universe-family-image-checking.md)
and the [model and lift](directed-universe-family-image-proof.md).
This is a proposal for the mathematics of the rule. I would keep
the extra proof language out of the kernel pending a cost comparison.

**Simpler proof formats.** [Substitution of trees](directed-universe-family-splicing.md)
covers the universe application and has a precise limit.
[Sections in the old calculus](directed-universe-family-sections.md)
can replace the separate arithmetic proof language for general
certificates, at the cost of representing the case verifier.

## 1. Start with just one input family

Fix a closed family A on a groupoid I. No separation or bound
on the size of its values is given. A diagram from A consists of

    P a groupoid,   i : P → I,   X over P,
    an ordinary tree from A_i to X at the generic point.

Use the [one-input trees](directed-universe-family-tests.md#2-a-property-of-families),
including identifications. A diagram can be pulled back and its
input and output transported. An ordinary expression here cannot
itself form the new image. Earlier closed data can be parameters
under the usual external-slot check.

Ask for a family H over J with a map p : J → I. It is separated
**over I**. Thus two labels over the same input with an equivalence
of outputs have a unique identification over the input realizing
that equivalence. Separation across different inputs would be wrong.
Write this answer as H(A). Use two rules.

* Introduce every diagram by relative occurrence of X in H over i.
* Given any g : D → I and family Z of possible outputs over D
  (labels L → D with decoding on L), give the inclusion

      g*H(A) ≤_D Z

  on supplying the following cases. In every diagram from A
  with a lift d : P → D of i, give occurrence of X in Z over d.

Here inclusions are the ordinary representation images taken
with the indicated triangle. In particular the conclusion is
one ordinary map on the groupoid D ×_I J. It covers variable
parameters simultaneously. The cases may use a specified
identification g d ≃ i. They have to work over the whole P.
The new entries are closed. No operation quotes an object or
inspects the body of a previously classified value.

A **case** is checked on a diagram template with arbitrary ordinary
data. Abstract the finite previous constants used to write the
diagram as fresh fixed data of their declared types, in dependency
order, retaining the ordinary typing proofs. This includes auxiliary
equalities, terms in boundaries and arbitrary large parameters.
One can equivalently take a template on an independent input C
and supply an identification C ≃ A_i separately. This convention
will be useful for changing inputs. The case produces an ordinary
proof in this extended table. It may use introduction at earlier
images, including on a restriction of the diagram. It cannot
invoke the elimination being proved. No new operator is available
in an open object context. See the companion for precise choices
of proof format.

This is precisely a least family receiving the diagrams, also after
change of base. For instance H(g*A) and g*H(A) compare both ways
by the two rules, moving the chosen map to D between the diagram
and its lift. Identified inputs give equivalent images by transport
of the leaf. Comparisons between separated answers are unique with
their triangles, by relative representation. This proves coherence
for iterated base change. It also compares two implementations
whose introductions have different witnesses, provided their
eliminations accept the cases furnished by those introductions.
A family containing extra results cannot justify its elimination
just by agreeing with other copies of itself.

## 2. A single ordinary graph

At a supplied family Y over K use H(Y) as follows.

    instances J,    one input p(j),    output H_j.

For a closed target Z the single ordinary inclusion H(Y) ≤ Z,
forgetting the input in the target, is equivalent to providing
all the cases of formation from labels of Y into Z. In the
forward direction introduce and compose. In the reverse take
D = K and the constant family of possible outputs Z. For Y = Z
this is exactly uniform E₁. If the input was given by mere
membership, pull back to its representation cover and descend
the resulting output membership. Separation of Y is unnecessary.

Here are both [restriction laws](directed-universe-family-signatures.md#2-productions).
Over the groupoid of a Y-label, a Z-label and an identification
of their decodings, the two images are equivalent by §1. If the
input of a Y-instance occurs in Z, pull back to this representation
cover, transfer the output and descend occurrence in H(Z).
Conversely if Z ≤ Y, represent a Z-input in Y locally, transfer
its output and remember that this Y-input occurs in Z. Descend
again. This proves

    H(Y)[Z] ≤ H(Z),     Z ≤ Y  ⊢  H(Z) ≤ H(Y)[Z].

The output bound has a different proof from a finite graph.
At a variable j there need be no syntactic tree for H_j.
The required **semantic** bound follows by the image calculation
in the companion. Claiming a finite tree at j would beg the
question. This is a new source admitted with its own proof of
the two graph requirements.

## 3. Positive leastness

In the [finite family rule](directed-universe-family-carriers.md)
use §2 beside any other productions. After declaring F form H(F),
give the one generating inclusion H(F) ≤ F and label its outputs
by separation. Use the ordinary first predicate on the resulting
finite graphs, including the single graph of §2, and the old run
constructor. Require its actual inverse. Keep outside (last).
Nothing needs to be added to this predicate at a later use.

Let Z be any supplied family with the old steps and outside
comparison, and give H(Z) ≤ Z. Induct on F at occurrence in Z.
At a new instance whose input occurs in Z the first restriction
law gives occurrence of the output in H(Z), hence in Z.
The [other steps](directed-universe-family-carriers.md#5-absolute-first-comparison)
are unchanged. Consequently

    F ≤ Z,      and for separated Z,    Inv(Cart(F,Z) → 1).

This is constructive. The proof uses one closed map for Z,
with no test list, agreement about a bound, or double negation.
It works as well for a Z assembled by an unrelated construction
as for another first answer. One can eliminate H(Z) from the
premises by providing its cases as in §2.

Conversely given leastness against these competitors, restrict F
to its ordinary first predicate T. By the second restriction law
H(F|T) is included in the outputs on F with inputs in T. The
constructor therefore gives formation on F|T. The old restriction
and run lemmas give the other steps and outside comparison.
Leastness gives F ≤ F|T, hence T covers F by separation. Thus
positive firstness and comparison really are equivalent here.

Use the seed, total, Core and Hom as in the
[short universe problem](directed-universe-family-tests.md#5-the-universe).
The seed starts nullary diagrams. Totals over 2 give packing.
The two ordinary presentations and one total recover literal S139
under the same visible-term assumptions. Comparison between two
such answers still asks the user only for occurrence of the seed.
With identity observation, no successors and seed 1, the graph
now puts 0 in the first predicate by its own constructor. The
[unguarded negative rule](directed-universe-family-closed.md#4-a-finite-guard-for-other-signatures)
on the original graphs would have ruled this answer out.

## 4. What has changed?

This construction generalizes the source of first to an indexed
image of a scheme. More generally one can use any specified class
of ordinary diagram templates stable under reindexing and endpoint
transport with the same individual size theorem in both settings.
The proof never asks whether the remaining signature contains
powers, totals, or particular observations. For a single represented
diagram J₀ → I with values B, the image is just relative completion
of B, by the two maps on representatives. A finite list of such
diagrams uses a coproduct. This recovers ordinary productions.

Unlike [collection](directed-universe-family-rows.md), there is no
demand that the index of results or its total occur among the
answers. Unlike the [closed tests](directed-universe-family-tests.md),
the step in a constructive comparison is an ordinary map out of
a fixed source. Its force depends on the elimination rule for that
source. We have removed a separate formation rule **for universe
answers**. We have not implemented a universal evaluator for
signatures in the old calculus, nor derived ordinary formation
from unchanged finite carriers. The [split site](directed-universe-family-sheaves.md)
still rules out the latter argument under its hypotheses.
