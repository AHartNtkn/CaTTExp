# Interpreting an image of diagrams

For [the rule](directed-universe-family-image.md). This is a
relative paper proof using the [old inputs](directed-universe-family-gluing.md#3-inputs-to-the-relative-proof).
The delicate point is that a map of a semantic value to the points
of a syntactic output is insufficient evidence for being generated.
We will keep exactly the components witnessed by actual **glued**
diagrams. We never choose a diagram uniformly on a component.

## 1. Full interpretation

Use the ambient sizes, choice and [interpretation of ordinary
templates](directed-universe-family-tests-proof.md#1-least-full-solution)
of the previous argument. At A choose an auxiliary inaccessible
above the data. Over I take the univalent family of small possible
outputs and retain the following union of components of its label
space. A pair (i,N) is retained if some permitted diagram with
actual ordinary parameters has a point with input identified with
A_i and output identified with N. Include the path of indices
when working over I. The individual size lemma places every such
output in the supply. Enlarging the auxiliary bound therefore
does not change the family over I up to equivalence. No bound
uniform in all templates *below* the auxiliary bound is needed.

One can work externally with the set of templates and parameter
assignments in a fixed ambient interpretation, doing separation
one size up. The retained labels are a subspace of an ambient
small groupoid. Only their support is used. The generic point
of the **retained family** need not come from a single template.
Introduction follows by restriction of classification. To eliminate,
take a point over D of a retained pair, take its witnessing diagram
and pull it back to that point. Apply the corresponding case with
the given lift to D. This gives occurrence there. Relative image
is propositional, so this suffices over the whole groupoid. The
same proof works on representative covers of the witness spaces.

For a family problem choose the supply S of λ-small values.
H(S) may be formed with a larger bound. At each instance its
output is λ-small by the individual theorem at λ applied to
its witness. Thus it labels a graph on S. The ordinary mixed
first construction on S now works by [restriction](directed-universe-family-gluing.md#1-two-internal-restriction-lemmas).
It gives the least support closed under all the diagrams and
the old steps. In particular in the worked universe this is the
first adequate cut by the finite lower bound and the individual
upper bound. This is a construction of a model. The quantifier
over all parameter assignments in the construction should not
be silently added to a model of bare closed heads.

## 2. Preparing syntax

For readout fix the finite proof including all image and family
declarations that occur in it. Cases in an elimination are ordinary
derivations over arbitrary fixed data, with earlier heads and
applications of **introduction** at the existing images. No case
declares another image or family, or invokes fresh eliminations.
Earlier finished elimination heads can of course be used as fixed
terms. The case proofs remain external evidence for one closed
entry. There is no infinite argument list in a term.

Use the term model closed under all introduction instances at
these finitely many images. Start with the proof, add all such
instances on the available closed diagrams, and repeat at natural
number stages. Every diagram and tree uses finitely many names.
Include the ordinary witness saturation of the term model if
needed, interleaving the two operations. In that presentation
the old representative heads have their old lifting obligations.
All syntax is in a fixed small presentation before choosing the
semantic bounds. This uses the ordinary term and comma theorems
for a directed union of tables, or equivalently their finite
derivation versions with the following convention.

Every typing, comparison or equality in the union has finite
support. A new closed head is interpreted by its fixed earlier
boundary and its constant cylinder. For the old finitary syntax
recursion, restrict any two assignments to the finite dependency
closure of the expression being interpreted. They agree there
if they agree on its heads. This is the ordinary substitution
argument for the fixed-head clauses. Use one points functor G
of the **whole** term model throughout. There is no assertion
that G or an exponential commutes with a filtered colimit.
If the old construction uses auxiliary representatives one
needs its usual readout back from that presentation. In particular
one must allow the new introduction instances on the same closed
data as used for readout. The claim here is for the calculus of
extendible closed instances. It does not remove later heads from
a frozen prefix.

Here is the exact use of saturation. Given actual glued ordinary
parameters whose syntactic projections are named closed data, we
can apply any introduction in syntax to their projected diagram.
Its semantic part has yet to be proved. The case of an elimination
can use introductions on newly formed subdiagrams. The union
ensures the required syntactic proofs already exist. No semantic
interpretation of a future head is being used.

## 3. Realizing an image

Use the [triple calculation](directed-universe-family-gluing.md#4-a-supply-of-relative-values)
over I, with syntactic family H_s over J_s → I_s. A semantic
label consists of

    i in I_c,   j in G J_s over the image of i,
    N small,    w : N → (G H_s)_j.

Keep the triangle on indices. Choose the image bound above the
syntactic background and the input values. Restrict the semantic
labels to components satisfying the following condition.

There is a diagram template from an independent input C to X,
with actual glued ordinary parameters over a glued groupoid P,
and a point of P in the comma. At this point C is identified
with A_i and X with the indicated output triple as glued values.
In particular the output identification includes its syntactic
part at j and the triangle on w. The parameters and point have
closed syntactic projections. Equivalently take a template over
the terminal object after specializing the point. Allow transport
of both endpoints. Use **all** actual glued assignments to the
fixed parameters over their syntactic data, independently of
which ones will be assigned to later names.

This is a union of components in the small space of triples.
As in §1 do separation externally, bounding the ambient size
of parameter assignments above the working sizes. One may fix
a single larger ambient universe for the finite lift. A point
of a semantic parameter groupoid with its comparison determines
a glued point since G gives closed points and preserves terminal
objects. Use named representatives up to identification, including
for the endpoint comparisons. This is where the closed-points
description of G and the old interpretation of ordinary diagrams
with parameters enter the proof.

Keep the entire syntactic image. This defines a glued monomorphism
into the supply, identity syntactically. Hence it remains separated
over I. No semantic choice of an extra j is being made.

**Introduction.** Classify the output of an actual glued diagram
in the supply using its syntactic introduction, relative separation
and the individual size lemma. At each semantic point the actual
diagram witnesses the restriction just defined. So the map factors.
The syntactic witness is the prescribed one by monicity. The same
argument applies to any named syntactic assignment with arbitrary
glued lifts of the parameters, even before those parameters occur
as interpreted heads. In particular it validates introductions
inside later cases.

**Elimination.** Take the representation image of the given target
over D ×_I J in the comma. Syntactically it is full by the very
elimination head being lifted. At a semantic point of this base
take a realizing diagram as above. Specialize to its point, use
the input identification and supply the indicated glued D-point
and triangle. Interpret its case proof with those parameters.
The old rules apply, and each introduction it calls is covered
by the preceding paragraph. Transport along the output comparison.
This gives a **glued point of the image** over the required point,
even for an unseparated target. Bare semantic occurrence without
the triangle would not justify this step. The semantic component
of a glued mono is monic by the diagonal test and componentwise
pullbacks. It is now surjective on components and so invertible.
Both components of the mono are invertible. Its inverse therefore
lifts with the specified syntactic proof. This argument uses no
preservation of images or of universal quantification by G.

## 4. The image in a recursive family problem

There is a potential cycle. H(F) occurs before the restriction
defining the lift of F is known. On the old supply S of triples
for F_s, construct §3 with input S and syntactic image H(F_s).
This makes sense because S has exactly that syntactic input.
Give the auxiliary image a bound above S. For the constructor
on S each realized output fits the **smaller** bound of S by
the relative ordinary theorem at that bound, using the single
input value. Use the syntactic generating inclusion into F_s
and the triple calculation to classify the output in S. No
bound on the whole image at the smaller size is being assumed.

Take the old mixed first predicate U on S with this fixed graph.
Its syntactic projection is the actual ordinary first predicate
of the block, hence covers F_s by the positive first head.
Transport as in [the old lift](directed-universe-family-gluing.md#5-lifting-the-mixed-problem).
For H(U) take the pullback of the auxiliary image along U → S.
Indeed the realizing condition in §3 concerns just the identified
input value, output triple and an independent diagram. Restricting
labels changes none of these. The syntactic projections agree
after the indicated transport. Thus the pullback has the required
introduction and elimination proofs. In particular a retained
input has **all** its auxiliary outputs available in H(U).

The constructor gives H(U) ≤ U. For the actual first test on U,
a predicate closed for the restricted graph also handles every
auxiliary edge with input in that predicate. First retain the
output in U and then apply the predicate step on the pullback.
Apply the old restriction lemmas to the other graphs and runs.
Recursion on S gives the required inverse in U. Outside tests
use the unchanged size detection and run proof. The construction
of the auxiliary graph never asked which future eliminations
will be requested.

This proves the relative lifting claim with the stated term-model
inputs. It avoids imposing the old finite first test on a family
with extra outputs. It also explains why simply lifting a larger
row bounded by a cardinal would fail. Such a row need not supply
a diagram on which to invoke the elimination case.
