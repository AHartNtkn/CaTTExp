# Removing the choice of ambient answer

A consequence of the [tests](directed-universe-family-tests.md)
which uses **ordinary** first predicates. It does not assume
a new least answer, even temporarily. It is useful for
comparing implementations of
[collection](directed-universe-family-rows.md) which do not
satisfy agreement with each other.

## 1. Compute in either family

Fix the same finite problem Γ,O,D. Take any finite list L
of families closed under E₁. Suppose W on the list has
the old generating inclusions and the outside comparison
for this problem, and is separated. Inside W compute the
ordinary mixed first predicate with the extra graph

    a → b    if    ∀ H in L. (W_a occurs in H ⇒ W_b occurs in H).

Here the arrow denotes an edge with one premise. The displayed
finite conjunction uses the actual membership subobjects, so
the calculation works also over varying inputs. Call the
resulting family V_L(W). There is **no assumption** that
this predicate covers W.

It has the following properties.

* It satisfies the finite problem's generating steps, the
  outside comparison and E₁. For the first two use the
  [restriction and image arguments](directed-universe-family-closure.md#4-where-firstness-goes).
  For E₁ form the output in W first. On each test membership
  locus use its E₁ instance after pullback. This supplies
  the edge and hence membership in the restriction. One
  needs just the finite uses so specified. For a collected
  family, represent the input of E₁ by separation, use
  (formation) and forget the row. Nothing in this argument
  mentions the two packaged values.
* It passes its own first test for the same list. The
  implication graph restricts by pullback on the two labels
  since membership depends only on the values. Moreover a
  retained input takes every related W-output into the
  restriction. Thus the ordinary proof for restricted graphs
  and runs applies.
* It is contained in each Z on the list satisfying the old
  steps. The induction at “occurs in Z” uses the Z conjunct.
  As usual only the outside test on the one run family is
  needed in the proof.

Now let W′ be another such ambient family on the list.
The last point takes V_L(W) into W′. For equality, induct
in W at “occurs in V_L(W′)”. The old steps hold by the
first point. At a new edge, a representation of the input
in V_L(W′) represents it in W′. The W′ conjunct gives an
output in W′. Transfer the edge to the resulting pair in
W′ by equivalence of the decodings. The constructor there
puts the output in V_L(W′). Work on the representation
covers and descend membership, or use separation directly.
The reverse comparison is identical with the roles exchanged.
Both are unique over decoding. This proves

    V_L(W) ≃ V_L(W′)    over the values.

The list can consist of just W and W′. The proof compares
arbitrary supplied families. It uses neither equality nor
inclusion of the two row operations. The old rule requires
agreement between its own declarations, so to instantiate
this with two genuinely different collecting operations use
two independent copies of that rule, or take their data
as hypotheses. The proof does not pretend that two conflicting
collections can be introduced as answers of one old table.

When the list consists just of old-step competitors, this
calculation is simply their **intersection**. The converse
inclusion follows from any seed or other retained input:
every common member is a possible output at that input.
For the universe there is such a seed. Without a retained
input, the converse need not hold. Tests which are not
competitors can convey additional information.

## 2. How many tests?

For a fixed W, adding tests makes the graph smaller. The
new answer therefore lies in the old by induction. A new
test H cannot change the answer if it already contains
V_L(W). In the induction from the old answer into the
new, the formerly available edge has output in the old
answer whenever its input is in the new one, hence output
in H. This supplies the missing implication. If H satisfies
the old steps, the converse follows from containment in
listed competitors. In particular in the presence of a
least formation-closed competitor, listing it once stabilizes
the comparison. This observation is **not** a construction
of that competitor.

For an actual strict change, take the two cuts in
[tests §1](directed-universe-family-tests.md#1-why-a-change-is-needed)
as mathematical parameters. Listing only the large answer
gives the large answer, since its own test predicate is
everywhere true there. Adding the smaller answer gives
the smaller answer. This is why a finite calculation inside
a chosen pair of collections is not on its own an absolute
solution. In the full model the intersection over all
eligible competitors is the exact solution of
[the external calculation](directed-universe-family-tests-proof.md#1-least-full-solution).

The [finite program](directed-universe-family-tests-check.py)
checks 92,736 three-value problems with a unary formation
relation, a seed and a binary step. It checks 58,832 pairs
of distinct listed eligible ambient families. In 32,640
cases the listed result strictly exceeds the actual least
one. Adding a single test gives 50,880 strict decreases
counting all extensions. This checks the support calculation
only, without coinduction or higher cells.

## 3. Using an independent collecting declaration as a test

There is a useful compatibility check for the
[relative proof](directed-universe-family-tests-proof.md).
One may want to use an old collecting answer as a named
test in the proposed new rule. It would be incorrect just
to treat its old restriction as if it had the auxiliary Q
constructor. The following modification works, relative to
the old [row proof](directed-universe-family-rows-proof.md).

Keep old collection blocks, with their own agreement
requirements, separate from the new blocks. In the classical
model all old collectors have E₁, hence are available as
tests. In the comma take the finite maximal list to include
all of them. At a new block i strengthen the auxiliary
**syntactic** relation dᵢ of the proof as follows. For each
collector C, whenever the input occurs in C require the
output to occur in C's row at that input. Use the relative
product over representations of the input. This entails
the ordinary C conjunct. Its truth is invariant under
identifications of both values.

For this optional **joint** calculus allow precisely that
stronger conjunct in the syntax of an induction list for a
named collector. This is a refinement of the rule, not a
derivation of the stronger test from the weaker one. It is
valid by the same full proof. Every ordinary tree on an
input represented in C has its output in that row by
(formation). No closure under operations on arbitrary row
members is claimed. As a result preparation step 1 with
the stronger list is a permitted syntactic instance.
For step 2 use the old (formation) over the representation
of the input. The added collector uses lift by the old
row proof, which needs no steps in return.

Use the same b as for the old blocks in the comma, adding
m(N) ≤ b(m(L)) to the auxiliary semantic condition for Q.
This is valid for actual formations by the uniform estimate.
There is no dependence on future semantic answers. On
transfer of a Q pair to a collector C already interpreted,
the represented input fits its cutoff. The inequality puts
the output below that cutoff. The stronger syntactic conjunct
supplies the syntactic comparison *in the row*. The triple
lemma and the inequality give the edge on the collector's
supply, and the old edge constructor retains the output in
the row. This proves the stronger implication internally.
Transfer between two new answers works as before since
the extra conditions respect the two identifications.
The ordinary induction with the stronger graph implies
induction with just the weaker membership test for the
same collector. This proves compatibility for any finite
number of independent collector implementations satisfying
the old proof hypotheses, with no mutual agreement required
between different implementations. One common b suffices
for this particular lift even when not required by the rules.

I would keep this adapter out of the short proposal. Its
purpose is to compare the two theories. For the pure test
proposal the previous proof uses only individual size
bounds, without b, collection data or additional conjuncts.
