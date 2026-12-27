# Which last structure gives a universe?

**Follow-up.** The [family carrier proposal](directed-universe-family-carriers.md)
removes the ambient classifier by extending the sort of carriers.
It has a new existence assumption and a [relative proof](directed-universe-family-gluing.md).
The construction below keeps the existing sorts.

[S139](directed-universe.md). **Use the ordinary last rule inside
an ambient classifier.** A first structure can generate the family
from one seed and specified operations, and a nested last structure
makes it closed under coinduction. There is no need to add a
general mode of cartesian morphisms to the sheet for this purpose.

The size assumption survives. In particular do **not** expose the
classical test for the least inaccessible as a sufficient condition
for admitting a family. That rule fails numeral canonicity already
for closed declarations. These are paper results for review.
No change has been made to the sheet or the Rocq branch.

## The construction to read first

[Ordinary last structures, §§4–5](directed-universe-relative-last.md#4-start-with-a-seed-instead-of-a-lower-family)
gives the construction from scratch relative to a larger classifier.
Its only pre-existing codes are ambient ones. Let S be their groupoid.
Work with a monic carrier T over S. There are two operations into T.

* **Prem(T) → T.** Admit the output of an instance whose inputs
  occur in T. Include the seed as an instance without inputs.
  Include the core and the homs of a member. The input positions
  can vary, as for a dependent total.
* **Run(T) → T.** Admit an ambient object when its core belongs
  to T and the same condition holds recursively at every hom.
  This source is itself an ordinary last structure. Its next
  operation takes a pair of points to a state for their hom.

Use a first structure for these operations. Core and hom closure
give the reverse map T → Run(T). Monicity identifies the two
composites with the identities. Thus the least family closed
under the operations is itself the last family for its core
observations. Restrict the ambient decoding, then take the
[given-family directed classifier](../../directed-classifier.md).
This recovers cartesian classification, not just a space of labels.

The construction works for the supplied finite templates. In full
classical models a short list already selects the first adequate
inaccessible below the ambient bound, if there is one. Otherwise
it can give the entire ambient class. The proof does not identify
the generated family with an element of itself or even of the
ambient classifier. It does not turn an arbitrary later signature
into a template of the original finite list. Extending that list
is a change of first problem.

## Three questions about the existing proposal

**Is an existing S139 universe already a last structure?**
Yes in the hierarchy under the [finite-core argument](directed-universe-core-size.md).
Use the lower *groupoids* as the observation class. In the next
classifier take the last structure of all objects whose core is
in that class, recursively at homs. The lower categories map
into it by closure. For the converse reconstruct the finite cores
uniformly, then take their sequential colimit. This uses the
existing parameterized tower, Segal reconstruction and Kan
arguments. These are substantial paper inputs. The proof needs
the core of each state, not only its set of components.

**What if we want to start with only a seed and no ambient object?**
[First arities, §§1–2](directed-universe-first-arities.md#1-the-two-orders)
gives the external construction. The least arity class and greatest
family of categories are related by an adjunction. Existence of
a small answer requires additional size strength. A small ambient
family cannot cover arbitrarily large discrete sets. The original
[one-step row test](directed-universe-coinduction.md#3-a-local-test-that-needs-no-given-family)
selects exactly this bound in full classical spaces. The
[probe argument](directed-universe-last-review.md) explains why a
smaller terminal family cannot leave out any accepted objects.
This is coinduction on decoded values, compatible with the inductive
model of ω-categories. It does not assert terminality for enrichment
or change which higher cells are invertible.

**Can we use that classical test directly as the rule?**
No. The [guard](directed-universe-row-guard.md) can be written
over given families in the old syntax. The problem is elimination.
A set contractible under a proposition P passes under ¬¬P.
The [set diagonal](directed-universe-last-diagonal.md) uses this
to derive P, and yields a particular closed natural number taking
different values for two presentations of the same support.
Even with univalent labels one obtains an undecidability
contradiction. [Resizing the negative last locus](directed-universe-last-diagonal.md#5-why-taking-the-last-structure-in-an-ambient-universe-is-safe)
back into its own ambient family has the same problem. The
[two-state naturality test](directed-universe-last-gluing.md)
and the [one-generation gluing example](directed-universe-last-closed.md)
identify separate failures. Closing the rule fixes the open
naturality example but does not fix the diagonal.

## Recommendation for the kernel

Keep [literal mere closure](directed-universe-mere-closure.md)
and [one closed seed](directed-universe-hierarchy.md) as the
baseline under review. Use the whole-core last theorem as derived
mathematics. It has the strongest justification for avoiding
additional kernel machinery.

If the intended interface specifically needs recursion from
**component bounds**, there are two alternatives.

1. The [positive rule](directed-universe-positive-last.md) checks
   a finite bound at the current state and allows recurrence only
   at the actual hom. It derives seed membership and literal
   closure, with a relative gluing proof under the stated S139
   hypotheses. Unrestricted operations around a recursive call
   invalidate the bound.
2. For the narrower uniform membership version use the
   [comparison between two ordinary objects](directed-universe-relative-last.md#6-a-single-comparison-for-a-pre-existing-family)
   with inverse data as the only added assertion. This expresses
   precisely the corresponding closed recurrence principle up
   to extension of the declaration list.

I would add neither yet. The component rule has not been derived
from literal closure or separated from it. [The analysis of
components](directed-universe-component-limit.md) explains why
Whitehead alone does not justify the proposed Postnikov proof
and gives a different size argument on small sites. In the full
classical presentation even [literal closure already forces
fullness](directed-universe-first-arities.md#4-how-much-already-follows-from-closure)
when quantified over all semantic instances. That does not answer
the syntactic question.

For a requirement of **minimality** in full models there is a
separate [Boolean induction condition](directed-universe-first-arities.md#3-separating-minimality-from-admission).
It constrains the generated family. It does not classify every
family for which one can refute a bad witness. Minimality is
unnecessary for the usual directed-universe applications.

## Checks and scope

The independent readings covered the terminal probes, the
relative guard, the comma obstruction, the set diagonal, the
positive rule and the places of the mixed signature. The
[finite calculation](directed-universe-last-check.py) checks
the order calculations on three-state graphs. These checks
do not verify all dependent constructions in Rocq. The relative
canonicity claims retain the [old gluing inputs](directed-universe-gluing.md#inputs-and-scope)
and, for the literal readout, the [dependent translation](directed-universe-dependent.md).
The mixed signature itself requires none of the new admission
rules and its monicity proof does not require tower convergence.
