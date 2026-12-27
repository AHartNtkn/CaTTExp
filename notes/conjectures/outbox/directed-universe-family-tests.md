# Firstness without a chosen collection

For [S139](directed-universe.md). I would replace the three
[collection productions](directed-universe-family-rows.md) by
**induction with tests** if the choice of bound is to disappear.
The idea is to put the finite approximation on the side of the
*proof by induction*. The family itself has no selected relation,
no family of labels of results, and no total of such a family.

There are two strengths of this statement.

* In the closed calculus there is an ordinary first predicate
  for each finite list of tests. It gives comparison even with
  different implementations of the tests. It recovers full
  literal closure on the very family being compared.
* In the mathematical universal property allow an arbitrary
  family closed under the indicated formation scheme as a test
  parameter. With this interpretation the tests characterize
  genuine leastness, with no bound in the statement. Quantifying
  over the parameters is essential. Using just a list of names
  already in a closed proof gives a weaker specification of
  models. There is no internal object of all such parameters.

See [the model and lift](directed-universe-family-tests-proof.md).
[Review one](directed-universe-family-tests-review-one.md)
and [review two](directed-universe-family-tests-review-two.md)
check this proposal, including simultaneous transfer. The latter
gives an example where the missed family already has a name.
A [further closed assertion](directed-universe-family-closed.md)
rules out that model and forces the least universe in the full
classical interpretation. Its constructive consequence is weaker.

There is also an [ordinary comparison inside two given
answers](directed-universe-family-common.md). That calculation
does not require the new induction scheme. It gives the same
restriction from either ambient family for a fixed test list,
and explains why a single finite list need not settle the
absolute question.

## 1. Why a change is needed

[Review one](directed-universe-family-rows-review-one.md) gives
different supports in the example without totals. [Review two](directed-universe-family-rows-review-two.md)
gives the stronger warning for the universe itself. Let μ be the
first adequate inaccessible for seed 1 and the old background,
and ν the next. Work above both. Use the uniform estimate b
in the first interpretation. In the second use

    b′(m) = max(μ,b(m))

throughout, taking the auxiliary bounds above μ. The second
choice needs to be small at the auxiliary bounds actually used.
The rules contain no premise about the cut μ. Both choices
satisfy ordinary formation and agreement. The first solution
contains exactly the values below μ. In the second the seed
row already contains the discrete μ. The old lower-bound
argument and the upper bound at ν give the cut ν. Thus one
cannot derive invariance from the existing assumptions. The
example does not dispute uniqueness for one common operation.

Even dropping the two packaged outputs alone would not fix
this. The extra value is admitted by the edge itself.

## 2. A property of families

Call a family H on a groupoid **closed under formation** if it
has the following scheme of ordinary image inverses. In a closed
diagram over a groupoid P take a family A with A ≤ H and a
family X. At the variable point p supply a finite tree for X_p
from the single object A_p. A leaf is that object up to specified
identification. Use ordinary expressions with trees at their
external slots, the same shorter contexts, and no total clause.
Conclude X ≤ H. Write this scheme as E₁(H).

This phrasing lets the input be an actual family, with no
choice of representative. For separated H one can instead use
a label map. The one-input convention matters for the finite
graph below. It does not limit the universe example, by §5.
If H is empty there need be no starting label, even for a
nullary expression.

A test supplies **only** this property. It need not be an
answer to the problem, accept the seed or be closed under
totals or runs. In particular a test is not a bound for the
family being generated. The property for a parameter means
it applies also after restricting the input and reindexing the
diagram. It does not assign a code on an open object variable.

## 3. The two rules for an ordinary-formation source

Use [the finite family problem](directed-universe-family-carriers.md),
with its checked productions, observations, successors and
outside (last). Allow ordinary formation as a source of a
first problem. For this option make the following change to
the interior test. No test is needed in order to form the
family. After the generating entries and the two initial
outside tests use the following closed instances, in dependency
order.

**Introduction.** Give F the scheme E₁(F). The entry at a
particular use is just the inverse to an ordinary relative
image inclusion. There is no conclusion about how X was
obtained.

**Induction.** Take any finite list L of tests. At k in K
write h(k) for the relative membership of F_k in H. On
K × K form the subobject

    D_L(a,b) = ∧_{H in L} (h(a) ⇒ h(b)).

Implication is the old relative product of propositions.
The empty conjunction is true. This is a diagram, not a
truth table on closed labels. Add one ordinary graph

    instances D_L,    input a,    output b

to the [ordinary first predicate](directed-universe-family-carriers.md#4-the-first-test-uses-only-the-candidate)
on the **fixed** K. Call its answer T_L. Require

    Inv(T_L → K).

There is no new (gen) premise for this graph. Both labels
already lie in K. The requested inverse is a property. For
the empty list this can be weak. Every extra test removes
possible edges and strengthens induction. A later test does
not alter an earlier graph, label or proof. Lists combine
by concatenation, and the test for a longer list implies
the one for a sublist by the ordinary recursor. Repetitions
are immaterial.

This is one rule scheme with finite closed data in each use.
In the autonomous closed fragment one may name any earlier
answer having E₁, including answers declared after F but
before this use of induction. Tests from hypotheses are
discussed in §6. No operation tests whether an arbitrary family
enjoys a metatheoretic property. The checker verifies references
to the indicated entries. An option without ordinary formation
uses the original finite first test, **not** the empty list
with all edges.

## 4. The universal property

Here is the induction step at a subobject B of K, in addition
to the old steps.

    B(a),  D_L(a,b)  ⊢  B(b).

For an inclusion into Z closed under formation take just
L = (Z) and B(k) = membership of F_k in Z. The step is
evaluation of an implication. The remaining steps are
exactly the production, observation, successor and run
arguments in [absolute comparison](directed-universe-family-carriers.md#5-absolute-first-comparison).
This gives F ≤ Z, and a unique cartesian comparison with
the decoding identification when Z is separated. It asks
nothing about Z's method of proving E₁. In particular no
agreement, common upper row, shrinking of packages or choice
of representatives is required.

More generally take a proof of the displayed step for an
arbitrary B using any list. For example the intersection of
two membership predicates uses both tests. To compare to
another first answer with more generators it is enough to
give the old closure steps there. Each answer can use the
other as a test. Taking different finite lists in the two
directions changes neither composite, by separation.

**Converse.** Suppose F has the generating data, E₁ and the
outside test and is least against all formation-closed
competitors with the old steps. Let B be the first predicate
T_L. The restricted family F|B is closed under formation.
Indeed given A ≤ F|B and a tree giving X from A, first put
X in F by E₁(F). Work locally with labels a,b of A,X.
On the locus where A occurs in a test H, restrict the tree
and apply E₁(H). This gives exactly h(a) ⇒ h(b), with the
identification on the input. Apply the graph constructor
and descend membership in B. Generic points and pullbacks
here are essential. An implication concerning only global
witnesses would not suffice.

The ordinary restriction laws give the other operations on
F|B. For an outside coalgebra observing F|B, classify it in
F first. Its image is a run observing B, hence lies in B by
the run constructor. This gives the outside comparison for
the restriction. Thus leastness gives F ≤ F|B and separation
gives the inverse over K. This proves the converse when the
competitor quantification includes that restriction. It also
gives an explicit way to furnish its formation instances,
without recognizing a syntactic description of all tests.

Consequently **induction against arbitrary test parameters
and leastness against formation-closed algebras are equivalent**.
A single parameter suffices for comparison. Finite lists
are convenient for ordinary proofs and for the lift. Neither
direction uses an operation choosing a family of results.

## 5. The universe

Use the [library definition](directed-universe-family-sheet.md#2-the-universe-entry)
with “closed under ordinary formation” in place of “collect
ordinary constructions”. A seed gives 2 by a nullary tree.
The total graph gives binary coproducts over 2. Pack the
finitely many external objects using tags and recover each
by a pullback. This is the [old packing argument](directed-universe-family-rows.md#3-full-literal-closure)
without a row conclusion. When the labels are only given at
the generic point, use the visible term interpretation with
opaque bodies expanded as there, or supply the packed family
and comparison explicitly. The [two applications and total](directed-universe-family-closure.md#1-a-reduction-in-both-directions)
give literal S139. All of this applies at one answer.

For a comparison the actual user proof at A and B is still
just that A occurs in the answer at B. The target provides
the one test. A proof of another invariant must exhibit its
step on implications. There is no licensed operation returning
the object of all results from a. In particular the old
iteration of the label objects of rows in the example without
totals is no longer available. This is a loss of structure,
not a derivation of that structure for free.

## 6. Where the quantifier lives

There are three different claims one might make here.

1. **Closed instances.** Check induction at a list of named
   formation answers. This needs just the finite data of §3.
   It proves the comparison between any two such answers in
   the same theory, with no common collection operation.
2. **A theorem under hypotheses.** Allow a fresh *test
   parameter* H with the E₁ interface. The comparison of
   §4 is a derivation relative to it. H is a fixed family
   for the duration of that derivation. Its uses of E₁
   are checked by the same ordinary tree check. It can be
   specialized to a named answer by replacing the parameter
   and its finitely many requested entries, and the induction
   tests mentioning it, in dependency order. This is a
   parameter of a theory presentation, not a variable of
   the object language. It neither produces a closed H nor
   permits abstracting a term over such a variable by (nat).
3. **Which structures count as models?** For the full
   universal property require that a model admit the tests
   with **every** interpretation of such parameters satisfying
   E₁, keeping the earlier solution fixed. In the classical
   semantics this means all the diagrams in the definition
   in [the model proof](directed-universe-family-tests-proof.md).
   This is the usual distinction between a universal property
   and testing a designated list of objects. No user can
   assert E₁ of a closed object on demand. In particular
   dropping H from a parameter context because the *type*
   of a term no longer mentions H is forbidden.

For the application one can keep the concrete checker in
(1), and print (2) as the relative form of the rule when
stating the universal property. A finite proof with free
test parameters is **not** a closed proof. If parameters are
implemented, check the parameter prefix explicitly and accept
a closed specialization only by expansion to a checked closed
derivation. This gives no new principle for eliminating
an arbitrary assumed scheme into the empty context. The
canonicity claim is for the closed calculus.

**Why this qualification cannot be erased.** Take the
larger interpretation in §1, using the old common collection
on every named formation answer. Forget the rows. This
still satisfies (1). Indeed every old row edge passes
D_L, since every test on the list contains the whole row
at a shared input. Even the two packaged outputs pass it
by agreement and their generating entries. Thus the old
first proof supplies every named test. The smaller cut in
§1, used as a parameter, blocks this argument. It satisfies
E₁ and the old steps but misses the larger answer. By §4
no such extension of the larger interpretation is possible.

So the closed rules alone **cannot force** quantification
over unnamed competitors. The change eliminates collection
from the universal property and from the proof obligations.
It does not internalize a type of all schematic algebras,
or show that every Henkin interpretation of just the closed
instances has the same size cut. If the demand is for that
last result, the present proposal does not give it.
