# Verification of the finite place condition

For [the proposed sheet](directed-universe-family-places.md).
Here is the reduction to the
[common comparison criterion](directed-universe-family-admissibility.md).
The conclusion is admissibility in the full model under
the size, indexed interpretation and ordinary signature
hypotheses of those notes. The final section specifies
the smaller claim about executable checking.

## 1. Scope of the fragment

Use a finite block of first sorts over substitution
telescopes, their structural projection cells if declared,
and operations of §1 and §5 of the proposed sheet.
The operations have independent grade diagrams. A later
large parameter context cannot refer to an operation
just added. For the additional cell clause use an ordinary
prefix, including a last problem already translated to
an ordinary signature. Treat the extra families of cells
as final requirements. They do not become earlier ordinary
entries usable on the entire parameter space. Several
independent requirements on the same prefix are allowed.
In particular this fragment does not interleave arbitrary
old operations on the total of an extension over all
objects with the new entries. Such an operation might
observe grades outside any proposed bound.

Use actual indexed families for grades, with the old
substitution comparisons. Work on visible finite
derivations as in the [matching proof](directed-universe-family-matching.md#7-what-is-and-is-not-uniform).
An earlier closed coefficient is allowed. The criterion
does not create an indexed action for a parameterized
opaque head by inspecting its type.

## 2. The part and the retained context

In the full model take a working inaccessible above the
fixed data with room in the ambient size for its supply
of objects, small diagrams over that supply, and their
subobjects. For each grade telescope take R the part whose
object fields are below the working bound. For a finite
list of sorts use a disjoint union with the sort recorded.
The [matching construction](directed-universe-family-matching.md)
applies with the working supply at each object field
before the tower of choices. Write H₀ for the analogous
space for the retained telescope.

Consider **only instances with every input grade in R**.
This is a restriction on grades, independent of the
carrier supported there and of whether actual witnesses
exist. An empty position family imposes no condition.
Induct on the supplied bound derivations. At a fixed
coefficient use the choice of bound, at a position its
input grade, at formation the old external-slot size
lemma, and at comma the [free family and identity pullback](directed-universe-family-contexts.md#2-exactness).
Thus the result is in R and σ takes values in H₀ on
these instances. There is no bound on the original Θ
in this argument.

An outside structure restricts by matching with R.
A tuple of restricted arguments gives an outside tuple,
and the result lifts by the bound just proved. In the
other direction extension by empty fibres gives no
active instance at a missing input. For a comparison
out of the extension, matching pairs the given map with
its grade triangle. Each preservation cell receives the
same pairing over its projected boundary. This is inverse
to forgetting the pairing by pullback uniqueness, also
for the structural projection cells. This is the first
test of the common criterion. In particular the comparison
is with every outside target.

## 3. The small arity

In the identity case take as J the part of H₀ on which
all the indicated input and output grades lie in R. It
is small. Keep the entire family of positions over it,
including automorphisms. A fixed expression for a family
on this small diagram gives an ambient-small total. This
does not require all these positions to be below the
working bound at once. The operation is unchanged.

In the remaining case take the image J of the eligible
instances of §2 by

    θ ↦ (σθ, support of w(θ) in R)
       in H₀ × Sub(R).

Here Sub(R) is the small set of subobjects of the grade
space and the support records the sorts. Use the empty
support if there are no further positions. For a binding
of formation take the union of the components of the
values required at its actual external places. Interpret
a premise in a varying prefix on its whole family of
positions at that instance. The use of an image here is
external separation in the full model. A kernel expression
for this image is unnecessary.

On J pull back the P positions from H₀ and add the universal
family of grades in the indicated support. Only sorts with
the cited projection cells occur in this second family.
Over each eligible instance, sections of the original
further inputs and of the new family agree. Both are
properties of the input carrier and hold exactly when the
support is contained in its admitted grades. This argument
does not discard any witnesses in P. Thus the space of
arguments agrees before comparing answers. In particular
the presence of an input grade with empty witness fibre
makes the operation there vacuous.

The result now depends on J. Its display over a grade is
monic by the cited cell. A map into it over the boundary
is a property. It exists on J if it exists after the
cover by original instances. Indeed on the space of
arguments the locus of existence contains the pulled
back cover. For directed argument objects use the
factorization of their grade map through the subspace
of R, detected on components of their points. This
uses that the target is a subobject of a **space**.
For the mixed calculation take inputs in the source
and answers in the target. The same calculation holds,
so preservation and its higher identifications agree.

For either case form the ordinary relative product of
the input carriers over their fixed position diagram
on J. Use the last carrier over J with evaluation on
each fixed extension, over the prescribed input grade.
For several sorts the evaluations share the same leg
to J. The first entry goes from that product to the
result carrier over the specified result grade. Thus
the variance check is the [ordinary one](directed-universe-family-admissibility-examples.md#1-first-over-objects).
An ordinary presentation of the first problem now
suffices. In particular the projection cell need only
hold on the sorts cited by the derivation.

## 4. Cells and last

For a family of cells use the image L of σ in D in
the full model. On a fixed earlier structure and a
fixed comparison the space of the requested cells
over L is a proposition by the supplied generic
two-variable contraction. Indeed a term giving a path
for a variable pair contracts the whole space to any
chosen element, with that element fixed as the first
variable. This uses a term in the variable context.
Testing equality of the closed values seen so far
would prove nothing of the kind.

For the descent implication one also needs that there
is a *family* of choices on D before taking sections.
With the cartesian parameter convention of §4, maps
on D × S into a fixed target are D-indexed maps on S
in the full model. Identifications between two such
maps, with any fixed earlier identifications, are
sections of the corresponding family of path spaces.
This is the product mapping property for a space
parameter, applied also to the specified boundary.
Evaluate the generic contraction at the singleton
over a point of D. Every fibre of that family is a
proposition, so a section on the original instances
descends to their image. The same proof uses the mixed
contraction. Hence both the operations and their
preservation agree. The last reduction first uses
the observation and possible successor grades as in
[the last translation](directed-universe-family-localization.md#2-last-include-even-the-proposed-successors).
The extra cells use exactly the same argument. No
identification of arbitrary states is inferred.

## 5. Three applications

**Universe.** Start a first sort W over (A : ⋆) with
the projection cell. Supply a fixed seed A₀. Bind old
first and old last separately with W at the external
places and the result. Then write the ordinary telescope

    B, E : ⋆,  a : E → B
    W(B),  b in B ⊢ W(a ↓ b)    give W(E).

For this entry keep the whole telescope and take Q
empty. Bound B at the first input. Bound E by the
comma step using the second input at its fresh point.
There are no further object fields to check. The
retained parameter a is a map. It costs no object
bound. The result repeats the bound for E. This gives
the closure class of the [composition calculation](directed-universe-family-contexts.md).
The binding of formation uses the projection cell,
whereas this particular comma operation passes even
on a carrier with many witnesses. Merely omitting the
second premise leaves no leaf bounding its comma.

**A mixed operation.** Let U have the projection cell
over objects and let V carry arbitrary witnesses over
objects. With arbitrary A and Z, demand from a V-witness
at A and U-witnesses at a family of grades depending
on Z a U-witness at A. Retain A, keep the V input in
P and put the other inputs in Q. The V position bounds
A. The projection of U suffices for all the remaining
checks. Moving the V argument to Q would fail and can
lose a real choice of argument. Changing the output to
V while discarding Z would also fail. If Z is anchored
by a further input at Z, one can keep all the parameters
and all the witnesses instead.

**Equations on observations.** With d : W → D into a
fixed set and s : W → W use the space of pairs of
predicates on D as retained boundary parameters. Ask
for an identification of the two evaluations on d at
the pairs supplied by arbitrary old data. The generic
identifications agree by the set property of the
target, including after the earlier state map. This
is the [stream example](directed-universe-family-admissibility-examples.md#3-last-with-visible-behaviour).
Replacing the target by an arbitrary space invalidates
the automatic proof. At the single object of the groupoid
with automorphism group of order two there are two
possible loops. Two independent instances give four
pairs and a single retained instance gives only two.

## 6. Finite checking

First check the prefix and structural entries in order.
In a written entry check Θ, H, σ and the two grade lists
with their displayed scopes. The old checker verifies
terms, positions, matches and prefix substitutions.
Traverse the finite bound trees, comparing their
conclusions literally after the supplied substitutions.
Check the identity case by syntax and the remaining
case by earlier entry references. A generic contraction
is checked in the ordinary extended context. For a
schematic formation entry check the sort references
at declaration and the actual slots at use. No call
recurses on a freshly substituted, potentially larger
expression. For comparisons use the
[active locus and forwarding discipline](directed-universe-family-interface.md#2-local-premises-are-mandatory)
in the [rigid prefix](directed-universe-family-parameters.md).
This last reference covers membership actions. A
nonunique action needs its actual operation and comparison
cells, never mere occurrence.

These tests terminate on supplied derivations assuming
the earlier typing and traversal checks. They decide this
format only. The semantic reductions above do not by
themselves construct raw rules for every comparison or
prove their stability under changing a declaration table.
The finite test is deliberately stricter than semantic
smallness. For example a redundant unconstrained parameter
with a contractible pair of answers could be eliminated
by an explicit equivalence before applying it.

## 7. Substitution in the check

There is a small syntactic stability lemma that is useful
before implementing this. Substitute an earlier fixed prefix
Γ′ → Γ with the old admissible substitution and lift it
through the displayed telescopes. Keep the structural
entries and their references. Given the old substitution
and slot traversal lemmas, this sends a successful
certificate to a successful certificate.

For a fixed leaf substitute the term in Γ first and then
weaken. At an input leaf substitute its position and use
associativity of substitution on its grade. The identification
step is old substitution. In the comma step lift through
the point variable. For formation keep the very same
occurrences of external places and lift to their displayed
prefixes. This last argument needs the traversal on the
signature's places. Traversing **inside** the expression
substituted at a fixed place could create arbitrarily many
new obligations. The variable formation pattern keeps its
kind and its references. At a written operation both copies
of the identity telescope undergo the same substitution,
and a projected action can keep its supplied proofs even
if its substitution becomes an identity. The two generic
fillers of a cell and the two generic earlier structures
in the mixed check are fresh extensions, so the proof
terms reindex by the ordinary rule. Weakening is the
projection case.

This lemma concerns substitution of fixed data. In contrast
a use of an operation at θ′ → Θ instantiates the operation
already declared. It does not rebind θ′ as the indexing
context of a new operation. For example pulling a constant
point operation back along an extra object parameter gives
the *same* point at every parameter. Requiring a freely
chosen point per object would be a different signature.
The latter fails the place test in the absence of an
identification. Keeping these two substitutions distinct
is essential even in sets.

## 8. Executable boundary

The [JavaScript check](directed-universe-family-places-check.js)
implements the structural pass for a single object output,
with input, fixed, formation and comma bound nodes and the
two formation patterns. Its input convention assumes old
typing, a comparison of σ with identity, the interned
expressions at their recorded scopes, and recognition of
the literal projection cells. Those facts are supplied by
the fixtures. Never take a Boolean identity flag or an
unverified slot list from a user declaration in a kernel.
The file does not implement parsing, the old judgments,
transport by supplied equivalence, generic cell checking
or the last translation.

The 21 checks include refusal of a reference before its
sort, loss of a nonunique input or output, a missing
comma premise and use of a position in the wrong prefix.
A separate enumeration compares the existence of answers
before and after the image reduction. Two retained grades,
four possible further lists per grade including a repetition,
all subsets of those eight instances, four input and four
output supports, and zero to two retained witnesses at
each grade give 36,864 comparisons. No discrepancy was
found. These tests concern finite discrete data only.
