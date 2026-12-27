# Family carriers without an ambient classifier

[S139](directed-universe.md). **Proposal for review.** A family carrier
has ordinary fields K a groupoid and F → K. A map on these carriers
is cartesian. A first problem specifies how to generate values. A last
problem specifies what one can observe about a value and which values
must occur next. One can put a last problem in a first source.

The new existence rule below applies to a restricted grammar of such
problems. Neither its arguments nor its tests use a previously supplied
universe of categories. Its existence has real size strength. No claim
of derivability from the old eleven assumptions is intended.

The important change from [the relative construction](directed-universe-relative-last.md)
is that **the index object and its decoding are now unknown**. We
can test induction inside the answer, provided the last comparison
ranges over outside competitors too. The two tests together remove
the ambient parameter. An induction test inside an arbitrarily chosen
answer alone would not do this.

For details see the [signature grammar and examples](directed-universe-family-signatures.md)
and the [model and relative canonicity argument](directed-universe-family-gluing.md).
A [worked example](directed-universe-family-example.md) gives the
finite universe signature and translates a dependent total.
The [closure reduction](directed-universe-family-closure.md)
isolates the missing ordinary-expression case and gives an
alternative with firstness on a restriction.
The [split-site calculation](directed-universe-family-sheaves.md)
separates a closed instance from the finite list under the
stated model assumptions. Two independent
reviews of the finite proposal are recorded
[here](directed-universe-family-review-one.md) and
[here](directed-universe-family-review-two.md).
These are paper proofs. In particular the relative proof relies on
the existing gluing hypotheses for ordinary structures.

For the recommended extension with collection see
[a family signature on the sheet](directed-universe-family-sheet.md).

## 1. Old data used by the rule

Write X for a family on a groupoid I and Y for one on J. Use the
[ordinary representation groupoid](directed-universe-closure.md#the-proposed-sheet)
over I of a point j and an equivalence X_i ≃ Y_j. Write

    X ≤ Y       inverse data for its relative image over I
    Cart(X,Y)   groupoid of sections of the representation projection.

The first is support inclusion. The second keeps both a map I → J
and the identification of X with the pullback of Y. These expressions
use only the old first and last structures. Sections are the relative
product along I → 1. The same construction works over a groupoid of
parameters. In particular the truncation for inclusion is inside each
fibre, whereas Cart retains an actual section. Support inclusion composes by pulling
back the two representation covers successively and using the image
property. It is unchanged by replacing a family by another of the
same support.

The signature supplies

* **productions** Γ. An instance has a family of input values and one
  output. Write Γ(Y) for the family of outputs on instances with
  inputs drawn from Y. This notation includes the parameter space of
  instances. A nullary production may return any fixed earlier object.
* **observations** O and **successors** D. At a value X each gives a
  family of values indexed by positions. Write O(Y), D(Y) for the
  resulting families on all states and positions. They restrict by
  pullback on states and transport along equivalences of decodings.

All three are ordinary operations on data, supplied before solving
the problem. The examples below use O(X) = Core(X) at one position
and D(X) = Hom_X(x,y) at pairs of points. The grammar includes other
operations. It has both a bound on productions and a check that the
observations detect size. Merely checking variance would be unsound.

An **R-coalgebra** is an ordinary family X with

    O(X) ≤ R,        D(X) ≤ X.

These are properties. Its comparisons are Cart. In particular no
successor choice on a raw cover is forced. No operation in the
signature takes an arbitrary object variable to a code in a fixed
object. Quantification over closed test families below is a schema
of finite derivations.

## 2. Last and mixed first

Here is a standalone last rule. Given a fixed R and the observation
signature, form a family V and proof entries making it an R-coalgebra.
For each closed R-coalgebra X give

    Inv(Cart(X,V) → 1).                                      (last)

This is lift together with uniqueness. It says nothing about a
family failing its observation obligations. One can use a single
object of tests X over an arbitrarily large groupoid. No ambient
family containing the values of X is a premise. The restriction
on the fixed coefficient R is just that it has been formed already.

Here is the **mixed first** rule for generating the bound as well.
Form a fresh family F. Its entries are

    Γ(F) ≤ F,       O(F) ≤ F,       D(F) ≤ F,                (gen)
    Inv(Cart(X,F) → 1) for every closed F-coalgebra X,      (last)
    Inv(T_F → K).                                            (first)

T_F is an ordinary first structure, specified in §4, constructed from
the preceding data of this same block. It tests leastness. There is
no reference to a later level. To read this as a declaration list,
first append the family and (gen), then the two special cases of
(last) in §3, then (first). Subsequent (last) instances use preceding
proofs of their two premises. No (last) instance may use its own
conclusion. All inputs, including the old operations defining the
signature, are checked before their uses. The generating operations
never read a proof of leastness.

Here and throughout the operations on the new family are available
only as **closed declarations**. An observation involving an open
parameter is used by forming an actual old family on a parameter
groupoid in the preceding table. Results then pull back. No new
substitution or equality on terms is involved. A hypothetical open
rule accepting every term in an ordinary context would have the
[two-state defect](directed-universe-last-gluing.md#1-a-varying-proposition-already-tests-naturality).

## 3. Why the last comparison suffices

In either rule let F be the last answer and R its bound (R = F
in the mixed rule). Let H be the groupoid of k,l in K and an
equivalence e : F_k ≃ F_l. Take the family Y over H given by the
first decoding. It has two cartesian maps to F, using identity
and e. It need not itself contain its successors.

Apply (last) to F and to F ⊔ Y over the disjoint sum of the bases.
Both are coalgebras. On the new summand every observation is an
observation of F and every successor occurs in the old summand.
Extend each of the two maps by the identity on F. The comparison
in Cart restricts over H to a path between the two projections,
inducing **the displayed e** on decodings. This gives the inverse
to transport on the family of equivalences. For the other composite,
restrict to identity equivalences and use the following detail.

Cart(F ⊔ Y,F) is the product of Cart(F,F) and Cart(Y,F). Hence
Cart(Y,F) is contractible by retract. The path between its two
specified points is unique. Restricting to the section of H given
by identities gives a loop at the identity in Cart(F,F), which
contracts by the first test. Thus the constructed path is reflexive
there. Path induction gives the other composite at every path.
Equivalently H → K by first projection is inverse to the identity
section, using the comparison over H to identify each triple with
its reflexive one. This latter proof uses just the triangle recorded
in Cart. The same calculation with parameters proves that the
representation of any given family by F is monic over its base.

Thus univalence, uniform classification on the support, and chosen
successors are theorems. In particular (gen) on a producing diagram
can now be read as an operation with its decoding comparison.
Uniqueness is for the comparison included. This derivation would
fail for ordinary squares or comparisons that forget e. It is also
why the answer is different from a raw S139 block with duplicate
labels. The new rule imposes terminality on actual cartesian maps,
even though the two coalgebra conditions use images.

## 4. The first test uses only the candidate

Work over the just constructed K. Use (gen) and §3 to classify the
outputs of Γ(F), O(F), D(F), with all their parameters. For each
production write J for its instance groupoid, I → J for the input
positions, v : I → K for their labels and r : J → K for the output.
For O and D use a single input at the parent of each position.
Write o and d for their output maps on the corresponding position
objects P and Q over K.

For a monic carrier t : T → K form Prem(T) on each graph and
Run(T) by ordinary last structures. Prem over j requires a lift
of all its inputs to T. Run has entries

    s : X → K
    read : X ×_K P → T       over o pr₂
    next : X ×_K Q → X       over d pr₂.

The two occurrences of ‘over’ abbreviate explicit triangles using
t and s. Take the core of the last answer. Both sources are fixed
extensions. The [pair proof](directed-universe-relative-last.md#1-a-general-last-predicate)
applies verbatim with the guard now a dependent product of monic
fibres over P. Run is the greatest subobject of K whose observations
lie in T and whose successors stay in that subobject.

Take the first groupoid T over K with the relative monicity datum
and operations

    Prem(T) → T over r       on the three kinds of graph
    Run(T) → T over s.

This is T_F. The [place check](directed-universe-relative-last.md#4-start-with-a-seed-instead-of-a-lower-family)
is unchanged. In particular t occurs in ends of laws, and T itself
in a target of a nested last signature. The base K is fixed during
this ordinary calculation. No large type is used as a source in §6.

Consequently (first) says exactly that every subobject of the
answer closed under the productions, the observations, the
successors and this relative last operation contains all of it.
The first recursor proves this from the displayed inverse. Conversely
one such test on T_F suffices. The use of (last) outside F prevents
a spurious solution obtained by taking the first test in a graph
from which some successful runs are missing.

## 5. Absolute first comparison

Let Z be any closed family with the three generating inclusions
and with a last comparison for its own bound. More generally, all
that is needed of the latter is support inclusion of the one
coalgebra specified below. Then

    Inv(Cart(F,Z) → 1)

holds when Z is separated (its representations are monic), and
F ≤ Z holds without separation.

Indeed take B ↪ K to be the image of representations of F by Z.
For a production with all inputs in B the restriction law of the
signature puts its output among Γ(Z), hence in Z. Observations
and successors restrict by equivalence and descent from the
representation cover. For Run(B) restrict F to its states. Its
observations lie in B and hence in Z. Its successors occur among
those very states. This is a Z-coalgebra, so its values occur in
Z. This supplies the last constructor into B. Apply (first).
If Z is separated, its representation projection is monic and
now a cover, hence invertible, giving the displayed comparison.

The argument did not require the labels of Z, its total, or its
other values to occur in F. Two mixed answers are therefore
equivalent over decoding, uniquely with that comparison, by using
each as the other's target. The induced maps preserve the production
and observation comparisons since both sides classify the same
families in a separated target. Thus (first) expresses an actual
initiality statement. The asymmetry between the two rules is useful:
one compares against all coalgebras, the other against algebras
closed under the last operation.

## 6. Universe instance and limits

Use Core and hom as above, a nullary output A, and the
[productions](directed-universe-family-signatures.md) for sets,
functions, pushouts and dependent totals. Nothing resembling a
family of all categories is supplied. In full classical models
the support is exactly the first adequate inaccessible cut, by
the [model calculation](directed-universe-family-gluing.md).
The directed universe is furnished by the [old classifier](../../directed-classifier.md)
applied to the generated family. The hom equivalence with Fun
and the pseudo rather than lax higher cells are unchanged.
A subsequent seed can be the preceding base plus total whenever
the signature includes the finite coproduct and fibre operations.
The [hierarchy calculation](directed-universe-hierarchy.md) then
applies with those templates.

This removes a dedicated universe declaration from the **proposed
primitive vocabulary**. It neither removes the mathematical size
assumption nor derives the whole open-ended S139 signature scheme
from a single fixed finite list. There is no constructor for an
arbitrary later operation merely because it preserves size in a
classical model. In particular the unrestricted [negative admission](directed-universe-last-diagonal.md)
is not a valid instance.

For a design decision I would separate the interest of this rule
from the question whether to adopt it. It makes generation genuinely
a mixed first/last problem and also applies to other families. It
introduces a new sort of signature, stronger uniqueness on labels
and an observation check. A shorter list of named primitives does
not by itself make the trusted implementation smaller.
