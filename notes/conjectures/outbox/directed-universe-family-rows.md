# Collecting ordinary constructions in a first signature

[S139](directed-universe.md), after the
[finite-list obstruction](directed-universe-family-sheaves.md#8-one-specific-independent-judgment).
Here is a way to keep the **same** family for induction and for
later instances. It changes what the signature can ask for.
It does not append a new operation to an old least answer.

Suppose the values of a family are to be closed under our
ordinary constructions. Given a value A, ask for **one family
of results from A**, with its object of labels and its total
again among the values. Later on, when we write an ordinary
definition from A, we may show that its value occurs in this
family of results. In an induction we must handle the family
of results as a whole. This is the price of having a finite
induction principle.

There is a choice here, like the choice of a bound. We ask for
a family containing the results, not for an enumeration of
the definable objects. The distinction is important enough
to affect what the word “first” means. See §4.

## 1. What to add to a family problem

Use [family carriers](directed-universe-family-carriers.md).
We can keep the finite productions Γ and the last problem O,D
unchanged. The extra option in a first signature is to **collect
ordinary constructions**. Use it consistently in the following
rules. No change is made to an ordinary first or last signature.
In particular a family problem cannot occur nested inside an
ordinary expression.

Let F on K be the answer. In addition to the old entries take
a subobject R of K × K. Write

    R_a       = { b in K | R(a,b) }
    H_a       = F restricted to R_a
    E_a       = total of H_a.

The first projection of R and the total over that projection
give two actual families on K. Add the following productions
to the ordinary first test, with their output inclusions in
(gen).

| instance | input | output |
| --- | --- | --- |
| (a,b) in R | a | F_b |
| a in K | a | R_a |
| a in K | a | E_a |

The first output inclusion is automatic. Its **constructor**
in the first test is essential in the general rule. There is
no assumption that K or the total of F is a value. The relation
is given with the carrier, before the ordinary first predicate
is computed. One can order the block as before, using the two
initial last tests to derive separation before labelling the
graphs. R uses only a subobject of a groupoid and needs no
separation to be declared.

Two uses of R complete the proposal.

**An ordinary definition.** In the preceding closed table give
a groupoid P, a map a from P to K and a family X on P. At
the generic p present X_p, up to a given identification, by
ordinary constructions from F_{a(p)}. Conclude

    X occurs in H_a over P.                              (formation)

This means inverse data for the relative representation image,
with the label required to be in the indicated row. Form it
with the old fixed extensions over P. The premise is a finite
tree. A leaf is the indicated value, up to an old identification.
An ordinary expression takes the trees at its external object
slots, including bases and fixed extensions. Use the usual
shorter contexts. Nullary expressions are allowed. There is
**no** leaf for a member of F at some other label, no leaf
for an arbitrary member of this row, and no dependent-total
clause. In particular the rule does not recursively inspect
the terms in a cell end. There is one ambient fixed object
for the tree. It may have any size.

**Two presentations of an input.** For any two answers using
this option take the old groupoid of a label of each and an
equivalence of their values. Require inclusion of the first
row in the second over this groupoid, in both orders.        (agreement)

Check once per pair of declarations. The diagonal case is
automatic by separation. There is no comparison of unrelated
inputs. A witness is a property. It gives an equivalence with
decoding over the whole overlap by separation, so all further
comparisons of the rows with that identification agree.
In particular it compares both R_a and E_a. Without agreement,
two fresh answers to the same problem could be using unrelated
bounds.

Both rules are **closed** entries. Pulling them back along
an old map does not create a new entry. There is no rule that
returns a label from an arbitrary variable of object type.

## 2. Why this is first

Compute the [ordinary first predicate](directed-universe-family-carriers.md#4-the-first-test-uses-only-the-candidate)
on K with the three extra rows of §1. All positions, inputs,
outputs and projections are fixed during this computation.
Use the same inverse for its inclusion. In particular, for
a predicate B on K, the extra induction step at a is

    B(a)  ⊢  (∀ b in R_a. B(b)),  B(label R_a),  B(label E_a).

All three are old diagrams. No induction premise ranges over
typing derivations. In contrast with a rule taking free later
productions, we know exactly what the proof of this step buys
when a new instance is registered.

Here is the comparison against an **arbitrary** family Z.
Take the ordinary production, observation, successor and run
premises of [absolute first comparison](directed-universe-family-carriers.md#5-absolute-first-comparison).
At the overlap of F and Z require in addition

    H_a ≤ Z,       R_a occurs in Z,       E_a occurs in Z,

all over that overlap. It suffices to test the overlap, with
the identification included. Indeed pull back to the cover
representing a in Z, apply these three maps and descend the
membership propositions. This proves the extra induction step
on the predicate “occurs in Z”. The old proof gives F ≤ Z,
and a unique cartesian comparison when Z is separated.
A second answer discharges the extra premise by agreement and
its own productions. Thus we recover uniqueness over decoding,
including the relation by agreement, and comparison under
enlarging the generating data. The recursor is useful also
when Z has no declaration name.

A useful economy in problems with pullbacks and 1 is to omit
the first constructor. From the other two, membership of the
fibre of E_a → R_a at b follows by pullback against 1.
This uses the pullback production on the **candidate
subfamily** in the induction, not just pullback closure of F.

## 3. Full literal closure

Use the worked universe problem with the option of §1. We need
the seed and 1, finite coproducts and the total graph. The
other ordinary operations of the worked list are convenient
but redundant for this proof. For coinduction keep Core and
Hom. With identity observations and no successors one may
instead ask for first generation alone.

Here is how to discharge the expression case E of the
[reduction](directed-universe-family-closure.md#1-a-reduction-in-both-directions).
Take the finitely many external slots at a generic p.
Separate their given membership proofs to obtain labels with
identifications. Form the label of the binary coproduct of
the corresponding values, iterating with fixed bracketing.
Use the point if the list is empty. Each slot has an ordinary
presentation from this **one** input. Indeed map the sum to
the corresponding finite set of tags. Pull back at the tag
of the required summand. Disjoint stable sums give the
identification. The tag set, point and pullback are ordinary
expressions. A single slot needs no sum.

For precision, (formation) asks for an actual closed input map
on P. For explicit diagrams simply take the coproduct map
on labels. In the literal version we have terms in the point
context. Use the [visible generic-point interpretation](directed-universe-dependent.md#6-the-generic-point)
on the **label term**, obtaining a map P → K with its
comparison at the variable p. This is the term row of that
argument, a section of the constant K over P. Expand opaque
definitions as there. Closed heads, including earlier
(formation) and (agreement), are constant. Transport the tag
presentations along the comparison at p. This dependency on
the old paper interpretation is for admissibility of the
literal surface inputs only. One need not internalize the
ordinary signature or its arbitrary boundaries on the
groupoid of all possible inputs.

Graft the slot presentations onto the given ordinary expression.
Use (formation), then forget the row condition. This is E,
including the single external-object case. For a dependent
total apply E to the base over P and to the family over the
core of the base. Use the one total graph as in the reduction.
The output is the required relative image over P. Its reuse
at a later slot goes through the same separation argument.
The mixed answer has never changed.

## 4. What is determined

For a fixed interpretation of collection, the comparison of
§2 is actual leastness, with an internal test on every
subobject. Agreement makes collection common to all answers
on their shared inputs. It does **not** determine the choice
of collection in all models. Nor does the result assert
leastness among families closed just under the externally
derivable instances. That would require a converse to
(formation). There is no such rule here.

The last two productions prevent taking the entire answer
as the row at every input in the universe example. In the
full model the label groupoid has at least as many components
as the first absent discrete cardinal, whereas every value
has strictly fewer core components. Even for a smaller problem
one cannot silently discard the bound. An unconstrained
relation on a set of labels, taking every value as an output
of the seed, would make the first test vacuous.

See [the size and gluing proof](directed-universe-family-rows-proof.md)
for a uniform collection strictly below each adequate cut.
That proof uses size to interpret the rules. The checker
asks for no cardinal computation.
