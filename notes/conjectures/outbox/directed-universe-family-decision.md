# First judgments, after the design audit

For [S139](directed-universe.md). My recommendation is to
prototype the monic extension of §6 in [first and last for a
judgment](directed-universe-family-unified.md), with rigid
comparison contexts and the longer spelling of its entries.
Keep the ordinary object rules. Use one canonical declaration
for each signature, with ordinary constructions as the tests.

The smallest library example I would aim for is

    First X on objects
        X(1,A)
        inherit first formation
        inherit last formation
        X(P,G), X(G,T) imply X(P,T)    for G a groupoid.

Here P is a groupoid and T → G → P are actual maps. A stands
for one earlier object. The notation X(P,T) uses the composite
as its family over P. The last line is a written diagram
entry. Substitution along groupoids is already present.
This line lets admitted families compose over an admitted
index. The kernel never has to recognize a universe seed,
a graph of all functors, a hidden collection operation or
a proof program on syntax.

## 1. What the rules buy

There is one change of viewpoint. The base of a monic
signature and the parameter of an entry can be judgments.
In the object case the answer represents membership by a
family separated over the index. In the parameter case the
old formation derivation tells us which positions are
external and what the result is. Its instantiated arity
can be handed to another algebra with the same action.
No expression evaluates an unknown derivation. For fixed
groupoid bases and represented arities the construction
reduces to ordinary predicates. It does not eliminate the
old rules for nonmonic carriers.

This is a substantive new existence principle. In the full
classical interpretation even the one-generator example
requires inaccessible size. Ordinary finite graphs alone
still face the [split-site obstruction](directed-universe-family-sheaves.md).
A binder that accepts an actual old derivation has more
instances than a finite enumeration of operations.

The examples beyond this declaration include the
[free diagram and change of base calculations](directed-universe-family-unified.md#7-other-examples-and-change-of-base),
and ordinary formation closure with composition omitted.
The latter can be strictly smaller even in the intended
classical model, under the additional uniform estimate in
[the separation argument](directed-universe-family-composition.md#4-why-the-remaining-composition-line-matters).
The earlier row identity and substitution rules become
comparisons for a first problem over the input index.
These are reasons to keep the principle independent of
the particular library signature.

## 2. Where the directed step lives

There are three choices for the final written entries.
Use the same comparison discipline for all of them.

| Entries beside the seed and inherited formations | How to obtain directed totals | Extra inputs to that derivation |
| --- | --- | --- |
| Cocartesian total | Direct instance | Ordinary fibration and size checks |
| Composition over groupoids | Pull back the classifier of the core restriction | The given-family theorem and the fixed library indexing step for single-head formation |
| Composition of groupoids and a Core/Hom run | Factor the hom by the lift comparison and use the run | The old cocartesian comparison, including its parameterized meaning, and the mixed last rule |

[The second proof](directed-universe-family-composition.md)
uses the actual directed action in a classifying map. That
map enters a term boundary. Its source and target are the
objects requiring membership. With finite tree introductions
one can dispense with the fixed library indexing step, but
one should then state that grammar and its separate converse
obligation. With single-head formation, check the indexed
expansion of that particular classifier before deleting the
explicit total line from an implementation.

[The third proof](directed-universe-family-hom-total.md)
does not use that expansion. It needs only sums of groupoids
at the inductive part and gives a genuinely coinductive
example. The price is the extra run clause. The converse
for the run uses the separate [core reconstruction](directed-universe-core-size.md).
In particular do not count that converse as part of the
kernel soundness proof. Arbitrary maps over directed bases
cannot replace fibrations, even for the walking arrow.

For a first executable milestone I would use the first row
and the single-head grammar. Then check the second row as
a derived library construction. This order allows the key
rule to be tested without gating basic closure on a long
library theorem. The third row is an independent target
for testing the last rule. No additional primitive rule
is needed to have all three as separate examples.

## 3. Leastness and the two meanings of a model

Use the [rigid comparison context](directed-universe-family-parameters.md)
to state the universal property. In a model interpreting
that context by all actual structures, the result is least
against every algebra. A relative comparison specializes
to a checked comparison, and the canonical answer itself
discharges a fresh competitor hypothesis. This gives a
retraction on proofs over extendible tables. No (nat) on
the new parameter, no strengthening that leaves a dangling
constant, and no new term equality are justified.

For named applications, initiality gives the exact positive
comparison of two same-signature universe answers by
membership of one seed in the other. At any independently
built target with a checked algebra action, use the same
comparison. A bare claim of closure on closed objects
does not provide that action.

The [classification of closed models](directed-universe-family-spectrum.md)
shows exactly why the semantic convention matters. In
the stated classical setting pure answers round up to
the least qualifying cut in a common realized collection.
The finite instructions can skip even an intermediate cut
while preserving the bottom one, all pairwise comparisons
and the usual hierarchy construction. An arbitrary target
in the full comparison context rules this out. That is
an explicit quantifier in the semantics, not a theorem
that follows from the bare closed instructions. If such
a quantifier is disallowed, I would state the weaker
universal property honestly. I would not restore the
[guarded negative assertion](directed-universe-family-dense.md).

## 4. Proof and checker boundary

The [conditional intersection](directed-universe-family-unified.md#6-existence-and-the-conditional-intersection-proof)
keeps the entire syntactic answer in each candidate.
At a copied action the prescribed syntactic comparison
puts the output in the target syntax. The target's own
conditional closure puts it in its semantic support at
its own size. This is the central reason the argument
does not require a uniform collection function. For a
fresh algebra proof use closed expansion before readout.
The result is relative to the old comma, formation-size
and ordinary term results. It is not a full normalization
or conservativity theorem over the original calculus.

The [checking interface](directed-universe-family-interface.md)
makes one qualification to the original wording essential.
A written entry proof applies over its active locus,
including after every restriction. Checking only a single
implication on the entire parameter can accept false
comparisons. The examples there also test scope, identity
of fixed data, transport, and the ban on circular references.

The [audit check](directed-universe-family-audit-check.js)
found 846 false positives for the whole-parameter shortcut
in 4,608 small instances. It checks both adjunctions on
6,451 examples and 67 partial comparison tables. The
[hom calculation check](directed-universe-family-hom-check.js)
tests 4,095 monotone transport diagrams with 12,285 target
choices. Restricting the base hom to its core loses cells
in 5,616 choices. A parallel-pair test checks that only
the two correct triangles remain. These are finite
diagnostics. They do not verify the higher-dimensional
derivations.

## 5. Decision

The design is ready for a small formalization experiment.
It leaves the univalent classifier, directed structure and
hierarchy to mathematics. It avoids level arithmetic,
special comparison tests, collection, and an encoded
proof checker. Its costs are an admissible judgment
binder, a real size assumption, and a distinction between
ordinary contexts and rigid presentation parameters.

I would keep the original [mere closure](directed-universe-mere-closure.md)
as the simpler baseline for comparison. If the only
application wanted is one family closed under the supplied
presentations, it remains cheaper. The case for the
generalization is the positive universal property, reuse
at arbitrary indices, and the common first/last account.
Before adoption the concrete open checks are the old
relative metatheory at the exact syntactic representations,
the forwarding and substitution proofs for actual names,
and the fixed indexed library construction if the second
row is used. These notes give paper proofs and tests, not
a change to the spec or the Rocq implementation.
