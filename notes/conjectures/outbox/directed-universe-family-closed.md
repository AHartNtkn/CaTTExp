# How much leastness can one closed map give?

For [S139](directed-universe.md), following the
[first](directed-universe-family-tests-review-one.md) and
[second](directed-universe-family-tests-review-two.md) reviews of
[induction with tests](directed-universe-family-tests.md).

**For the universe, the closed rules can force genuine leastness
in the full classical models of §3.** Add one negative assertion
about an ordinary first structure. There is no quantification over
possible interpretations of new names. Even a competitor that cannot
be named in any extension of the table has to contain the answer.

In the calculus the same assertion gives a uniform double negation
of comparison with *every* ordinary finite competitor. It gives the
actual map for stable comparison propositions. Keep the positive
induction tests for constructive comparisons. I do not have unrestricted
positive induction in the closed constructive calculus.

**Subsequent result.** The [dense-open model](directed-universe-family-dense.md)
refutes the stronger constructive conclusion for this rule.
[Images of diagrams](directed-universe-family-image.md) change
the positive predicate and the notion of an algebra.

## 1. The one map

Use the [worked finite graphs](directed-universe-family-example.md#1-a-finite-signature)
on the formation answer F over K. Let T be the
[ordinary first predicate](directed-universe-family-carriers.md#4-the-first-test-uses-only-the-candidate)
on K with these graphs, Core, Hom and Run. **Omit the implication
edge entirely.** The empty test list would add every edge.

Write P for the object of sections of T → K. It is a proposition
since T is monic. This is an ordinary relative product, equivalently
the inverse assertion of the old finite first test. Append

    (P → 0) → 0.

Here and below an assertion means a closed head inhabiting the
displayed type. Equivalently append a map from the function object
Fun(P,0) to 0. There is no operation on an open object variable.

For the [short declaration](directed-universe-family-tests.md#5-the-universe)
one need not repeat the graphs as user premises. After separation,
the seed and ordinary formation supply the constants. Totals over
2 supply binary sums. Packing and the ordinary instances supply
the remaining graphs with comparisons on their instance groupoids.
Use those actual maps in T. Alternatively include the finite rows
explicitly at declaration. The new head comes **after** this finite
work. Its type mentions no later test.

The difference from [Boolean induction](directed-universe-first-arities.md#3-separating-minimality-from-admission)
is that the object being tested already exists by ordinary first.
We can negate failure of the **whole section**, without enumerating
Boolean predicates, encoding cardinals or deciding membership in T.

## 2. What follows inside the calculus

For any subobject B of K carrying the finite steps, recursion gives
T → B over K. Put Q = sections(B → K). Thus P → Q. Precompose
a refutation of Q with this map and use the new head. We obtain

    ¬¬Q.

Conversely this induction principle applied to T gives the head.
The same proof works for any stable consequence of P. For example
if ¬¬Q → Q is given we obtain a section. Fibrewise stability of B
suffices by evaluation at k, followed by the given stability map
over K. Decidable membership is one example. Pointwise double
negation alone would have required double-negation shift to recover
the displayed general conclusion.

Take B to be the relative image of representations by Z. The
[finite comparison proof](directed-universe-family-carriers.md#5-absolute-first-comparison)
gives exactly its constructors from the finite rows in Z and the
one outside run comparison there. Therefore

    ¬¬(F ≤ Z),     and for separated Z,    ¬¬Inv(Cart(F,Z) → 1).

No formation scheme for Z is needed here. For separated Z the
upgrade from support is made *inside* the implication out of P.
Separation makes the comparison a proposition. It does not supply
stability. For a designated formation answer use the positive
singleton induction of the previous proposal as before.

A useful check is to take W = F restricted to T. It has the finite
steps and positive finite firstness by the
[restriction lemmas](directed-universe-family-gluing.md#1-two-internal-restriction-lemmas).
For an outside W-coalgebra classify it in F and take the image of
its state map. It observes T and recurs in that image, hence lies
in Run(T) and therefore in T. This supplies the outside comparison
in W by separation. Now F ≤ W is equivalent to P by separation of F.
Thus the assertion can also be read as double-negated agreement with
the independently characterized finite solution. In particular it
applies to a separately declared finite solution with the same data.

## 3. Exactness with only closed names

Fix **any** interpretation of this closed block in the full classical
category model of the [finite proof](directed-universe-family-gluing.md#2-full-model-existence).
Ordinary first and last structures and diagram groupoids must have
their full meanings. Require only the closed heads, without assuming
the model extends along arbitrary test declarations. If P has no
point then Fun(P,0) has a point, contradicting the new map. Thus T
covers K. For an external competitor use its membership subobject
and the finite comparison argument in this very model. The ordinary
recursor applies to that subobject whether or not it is definable.

Every genuine formation competitor for the short universe problem
has these finite steps by packing. Hence F is below every such
competitor. In fact it is below every finite competitor. The full
family at the first adequate inaccessible μ for the seed and fixed
background is one of them. So F has no extra values.

There is a subtlety in the **reverse** bound. If outside (last)
is interpreted on arbitrary coalgebras the
[old cut argument](directed-universe-relative-last.md#5-instantiating-the-requirements)
applies. But if even (last) is read only at closed instances,
we cannot silently classify the family of paths from an arbitrary
semantic X. Here is a way to avoid that use altogether.

First get the walking arrow I in T without adding a graph.
Use (last) in F just on the closed family with three values
0, 1, I. Their cores are 0, 1, 2 and their homs are 0 or 1
where defined. Thus they are classified in F. The same diagram
on these labels is a run observing T since 0, 1, 2 are generated
in T. So the run constructor retains I. This is the
[three-state test](directed-universe-family-review-two.md)
used positively. Include this one instance in the finite block.

Use the usual complete Segal
Θ-space presentation hypotheses of the
[realization argument](directed-universe-first-arities.md#4-how-much-already-follows-from-closure).
In this presentation the following finite criterion works for
**any** separated family Y, with no first or last rule on Y.

* Require 0, 1, ℕ, I, sums, cartesian functions, pullbacks,
  pushouts, Gray tensor, components of the core, homs and
  dependent totals, on the full instance groupoids of the
  [finite rows](directed-universe-family-signatures.md#2-productions).
  Include any fixed background sizes needed for the presentation
  as discrete constants if they do not already fit.
* The first missing discrete cardinal κ exists by ambient
  smallness of Y. Every subset of a supported set is supported
  by a characteristic map to 2 and pullback. Powers by 2 give
  strong limit. A shorter cofinal family would have a supported
  disjoint sum of size at least κ, by the total row over a
  discrete set and external choice. Hence κ is inaccessible.
  Components and iterated homs give the upper bound κ on each
  member by finite hom detection.
* For the lower bound the finite shapes already belong. Start
  at 1. Form a suspension by pushing out the two ends of
  X ⊗ I along X ⊔ X → 1 ⊔ 1. Glue strings of suspensions by
  pushouts at vertices. This generates the Θ shapes. The total
  row gives every sum of fewer than κ members. In particular
  these operations realize simplicial diagrams of members by
  the linked skeletal construction and countable telescope.
  Apply this twice to the bar resolution of a κ-small simplicial
  presheaf by representables. Localization preserves the colimits.
  Thus **every** κ-small category belongs.

All the maps used as coefficients here are available semantically
in the domains of a finite number of closed graphs. In particular
the argument would fail for a list of pushouts at named spans.
Taking Y = F gives κ ≥ μ by the seed. Combined with the upper
bound this determines F exactly and even recovers semantic
qualification for the outside and formation schemes. This stronger
reading of the result uses the indicated presentation theorem.

## 4. A finite guard for other signatures

One can avoid recognizing a universe declaration by name. In any
formation problem allow a finite supplement of graphs **already
realized** on F by ordinary formation, with the same restriction
laws, and compute T from the original finite problem and supplement.
For existence the supplement need only act on F. For comparison
against a class of competitors one must also prove its steps there.
In the example use the packed rows above and the three-state argument for I.

Permit the negative head when the restricted family Y = F|T
has the finite criterion of §3. Check ordinary witnesses for
these finitely many inclusions, all in the preceding table.
For the example the constructors and graph restrictions give
the graph steps, with the Hom step coming from successors.
The criterion can also be used with extra productions or different
observations. It is a substantive additional condition on this
option. No semantic test for inaccessible cardinals occurs in
the checker.

**Existence proof.** Interpret the original formation problem by
the [least full intersection](directed-universe-family-tests-proof.md#1-least-full-solution).
The two restriction lemmas give the old steps on Y and absorption
of runs in the ambient supply, by restriction first to F and then
to T. By the criterion Y is a full cut. Hence it is closed under
every ordinary one-input tree by the individual size theorem at
that cut. So it belongs to the intersection diagram defining F.
This gives F ≤ Y, hence P, which validates the new assertion.
This argument uses no estimate on all outputs taken together.
It also works if the guard proofs use earlier negative assertions,
by induction on declarations.

**Why guard it?** Take only a point seed, identity observation
and no successors. Run is identity. Without any supplement T
picks out just the point, while ordinary formation also gives
the empty category. A blanket negative assertion on the original
finite predicate would already fail in the intended full model.

## 5. Relative canonicity and the remaining gap

Use the [simultaneous lift](directed-universe-family-tests-proof.md#2-finite-preparation-for-the-comma)
unchanged. In particular do not try to classify ordinary outputs
in the glued finite T. At a new entry let N = Fun(P,0). The
ordinary construction gives N_c → G(N_s). Compose with G of
the syntactic head N_s → 0. The independent existence proof
above gives G0 empty, also for the old saturation by representatives
of covers as in the [negative lifting lemma](directed-universe-last-gluing.md#2-negative-assertions-lift-too-easily).
Thus N_c is empty and the map and comparison triangle lift uniquely.
No preservation of negation by G is needed. These closed heads
introduce no formation uses beyond their preceding data. The old
preparation includes those uses. This is relative to the very same
ordinary gluing and readout assumptions, plus the presentation
assumptions used for existence.

The guard buys an exact classical result at the price of singling
out a finite collection of sufficient operations. For an economical
sheet I would keep it separate from the general positive rule.
If positive finite firstness were imposed instead, W of §2 would
receive every formation output in the comma. That is precisely the
missing lifting argument. Even in the three-element Heyting chain
0 < u < 1 we have ¬¬u = 1 and u ≠ 1. This only refutes the
logical shortcut from stability of negations to arbitrary sections.
It is no independence theorem for the strengthened calculus.
Neither the reviews nor this argument establish positive comparison
for every closed Z with a metatheoretic formation scheme.
