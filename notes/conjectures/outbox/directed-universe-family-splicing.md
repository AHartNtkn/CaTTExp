# What if we only substitute trees?

For [S139](directed-universe.md). I would drop arithmetic certificates
from the proposed kernel interface. There is an exact finite rule
for the cases I actually used in [taking an image](directed-universe-family-image.md).
It has a simple description in terms of ordinary membership.

**Give the rows identity, substitution, and closure under ordinary
expressions with inputs in the row.** A proof may then use a
variable tree, including several occurrences at different inputs,
without any tree variable in the kernel. In particular the checker
never runs a proof producer, checks a termination argument or
encodes its own typing judgments.

There is a cost. This is a completeness result for a particular
way of using a diagram, not for arbitrary programs on syntax.
[An extra constant](#5-the-exact-limit) separates it from the
literal image property. For just the universe application there
is a further reduction in §6.

## 1. The rules on the page

For A over I retain the relatively separated family H(A) over
J → I. If i : P → I, write

    X ∈ H(A)_i

for relative occurrence over P. The subscript selects the input.
X is an arbitrary family on the groupoid P. When speaking of a
tree, take its fibre at the variable point of P. Take all the
following as **closed** declarations, on actual preceding diagrams.

1. The generic A belongs to its own row.
2. Given B over L with H(B) declared, and maps i : P → I,
   b : P → L, from B_b ∈ H(A)_i conclude

       b*H(B) ≤_P i*H(A).

3. Given an ordinary tree for X with finitely many marked leaves,
   each identified with the fibre of an actual family Y on P
   with Y ∈ H(A)_i, conclude X ∈ H(A)_i. The other leaves can
   be A_i. Use the old slot discipline. A nullary ordinary
   expression needs no marked leaf.

In (2) the left family ranges over **all** labels above b, so
this conclusion is a single ordinary image inverse. No label
object or total of a row has been put back into a row. Proofs
of the premises precede their uses. In (3) one can retain
intermediate expressions at the variable point. Only the marked
leaves and the final output must be diagrams. An identification
of a marked leaf is required in the context of that slot. In
particular a marked leaf is no license to use a surrounding
bound sort in a fixed input.

Rule (1) is the identity tree of the previous proposal. Rule
(2) gives the change of input maps in both directions under an
identification by (1). Taking only unmarked leaves in (3) gives
the previous introduction. The two restriction laws and hence
[positive comparison with every H-algebra](directed-universe-family-image.md#3-positive-leastness)
follow verbatim. These rules concern the source H, so a family
problem with other observations needs no special side condition.

## 2. The finite case language they implement

Here is the precise meaning of 'only substitute'. Take a groupoid
D, finitely many declared H(A_r) and maps a_r : D → I_r. Form

    M = product over D of the pulled back label groupoids a_r*J_r.

A user wants a section of a given ordinary proposition Q on M.
For example Q can require the displayed output to occur in a
target over D. For a single factor this includes the elimination
judgment of the image proposal. Multiple factors allow one
simultaneous proof, with no nesting of calls to an eliminator.

Write the proof over fresh fixed data P, d : P → D and labels
j_r above a_r d with the indicated triangles. Use auxiliary
tree assumptions

    t_r : tree(A_r at a_r d, decoding at j_r).

The goal is Q at these labels over P. A tree assumption is a
metavariable of the **certificate**. It has exactly these uses.

* Reindex a whole diagram and transport either endpoint.
* Insert a known tree at leaves of a written ordinary tree, or
  substitute a tree into another by identifying the intermediate
  output and input. The latter is allowed even when the outer
  tree is a variable. Copying, discarding and repeated use are
  allowed.
* Finish a tree at a declared row by introduction. Its resulting
  ordinary witness can be used in subsequent data, even in the
  ends of later cells.

Use ordinary terms and earlier heads otherwise. Every cut between
trees has an actual intermediate diagram over the current parameter.
A written tree between cuts may contain arbitrarily nested old
signatures without any such intermediate diagrams. A variable
itself is always a pullback of one of the t_r up to endpoint
transport. There is no pattern match on a variable, recursion on
its code, or new family declaration in a case. The fresh fixed
data are for checking a proof by substitution. There is no
operation on an open object context.

Giving labels with the tree assumptions loses nothing for an
elimination into relative membership. Introduce the actual
diagram first to obtain the label, transport its output along
the identification and use the case. Relative separation gives
the unique comparison with any other label of that output.
Conversely one may forget the labels when proving such a case.

## 3. Eliminate the case language

**Translation.** Specialize the fresh data to P = M and the
tautological projections. The labels give ordinary membership
of their decodings in their rows. Do not supply t_r. Instead
translate each tree use by the following induction.

    Given u : tree(C,X) over R and C ∈ H(B)_b over R,
    produce X ∈ H(B)_b over R.

The row receiving the result is arbitrary among those already
declared. Keep the whole comparison with its input.

* For the identity and transport use the given occurrence and
  its transport. At a reindexing push the substitution to the
  leaves of the proof expression, pulling back the diagrams
  and triangles. This is substitution on the finite certificate.
  It does not generalize the receiving row back to the old base.
* At a variable t_r the input premise is precisely the premise
  of (2) with receiving row H(B)_b. Apply its conclusion to
  the displayed j_r, pulled back to R.
* At a written expression first translate the inserted trees
  from C into the receiving row. Mark their outputs and any
  remaining C leaves, using the supplied occurrence of C.
  Rule (3) now applies. The ordinary terms occurring in ends
  are unchanged apart from already translated proof references.
* At a cut from C to Y to X, the first translation gives
  Y ∈ H(B)_b. Apply the second translation with this premise.

At a final introduction start the induction with (1), pulled
back and transported. Process the ordinary proof in table order.
At the end it is an ordinary section over M, the requested
conclusion. Only **uses** of a tree are translated. Trying to
exhibit a tree at the generic label would be circular.

**Converse.** Identity is introduction. For (2) use one variable
for the occurrence of B_b in the A-row, after passing to its
representation groupoid. Use a second variable for the generic
output in the B-row. Compose the trees and introduce in the
A-row. Descend the assertion along the first representation cover.
For (3) take the product of the representation groupoids of the
marked leaves, with a variable for each represented output.
Substitute the trees at the indicated slots and introduce.
Descend along the finite product of covers. More explicitly,
one may first use the simultaneous case on the product of all
the row labels, with Q the implication from the specified leaf
identifications to result membership. To express this implication
take the relative product along the groupoid of identifications.
Inside the case pull the variables back to that groupoid. This
keeps D independent of the fresh labels. For (2) use the same
device on the identification with B_b. The conclusions are
propositions, so descent needs no choices.

This proves equivalence to simultaneous substitution cases **as
rule formats**. The simultaneous premise is useful here. The
[earlier single-case format](directed-universe-family-image-checking.md)
forbids new eliminations inside a case. The converse is not an
argument for silently nesting them in that format.

## 4. Soundness and cost

In the intended image model, (2) composes two actual witness
diagrams at a common point. For (3) specialize all finitely many
witnesses to the same point. Transport at each leaf before
substitution, keeping the original terms in the ends. Each
inserted tree is formed before any surrounding signature sorts,
so weakening respects the shorter contexts. The result is an
ordinary tree from the original input. This argument uses the
one-input grammar without a dependent total clause. It would
need revision for an infinite family of positions at which
one has only pointwise witnesses.

The same proof works with the [realizing triples](directed-universe-family-image-proof.md#3-realizing-an-image).
At a semantic point of an occurrence premise take its glued
representation. For a separated relative row the representation
projection is monic, so the occurrence inverse supplies the
representation with its triangle. The witnesses in the definition
of the semantic support of the row are actual glued diagrams.
Specialize, transport and compose them in the comma. The resulting
diagram witnesses membership in the receiving row. For (2) use
also the prescribed syntactic output label from the new inclusion.
Its comparison with the syntactic output of the composite is
fixed by relative separation and the identification of the
output. In detail, the target triple has the original semantic
output N with comparison w followed by G of that syntactic
identification. Thus the composite witness realizes exactly
this triple. For (3) use the analogous classification of X.
Smallness at the receiving bound follows from the individual
size theorem on the composite, even if another row was formed
at a larger bound. The monic factorization argument over all
points is unchanged.

There is a useful simplification of the old proof. With (1)–(3)
as the actual closed entries there is **no case program to run
at an arbitrary witness**. At a use of (2) or (3) its syntactic
conclusion already supplies the comparison on the final output.
Intermediate actual trees are used only to verify a semantic
support condition. No syntactic introduction for their composite
is required. The syntactic output in the realizing condition
is specified by a decoded object and identification, with no
requirement that the label was obtained by a particular intro
head. Hence the extra saturation by all image introductions in
[the old preparation](directed-universe-family-image-proof.md#2-preparing-syntax)
can be omitted. Keep the ordinary term-model hypotheses, including
any old representative construction. This removes only the
extra saturation due to the image cases. The auxiliary graph
for the mixed first predicate and its restriction are unchanged.

A checker needs the existing tree traversal with a second leaf
test and the ordinary relative comparison in (2). There is no
change to term equality. A surface elaborator can expand §3.
The kernel need not know the elaborator or check any program
that produces proofs.

## 5. The exact limit

Even (1)–(3) leave room for extra outputs. Merely adding one
edge as in the [previous example](directed-universe-family-image-checking.md#3-two-ways-to-overstate-the-result)
would be inconclusive since the new rules compose edges.
Instead interpret each row by **all ordinary trees with one
additional available constant L**, the same in every row.
Use the full interpretation of diagrams with arbitrary parameters.
Choose supplies above L. Substitution into such a tree just
leaves its L leaves alone. The same grafting proof verifies all
three rules and hence every substitution case. No syntax head
for L is needed.

Take L discrete of size μ, the first adequate inaccessible for
seed 1 and the ordinary background. The original interpretation
has universe cut μ. In the modified interpretation the seed
already brings in L. The finite lower bound forces a larger
adequate cut, and the ordinary size bound at the next adequate
inaccessible ν makes that cut an upper bound. Thus this answer
has cut ν. The first predicate in each case is genuinely positive
for its specified operation. The two operations need not agree.
The example also shows that closing rows under composition
does not recover the full mathematical image property.

## 6. What I would implement

For positive comparison of supplied H-algebras, the two graph
restriction laws use only transport between identified inputs.
For S139 the remaining request is introduction of actual trees.
Consequently the minimal prototype can keep just introduction
and change of input. It gives the same universe applications.
For a uniform proof language I prefer the three rules above.
They allow arbitrary finite mixtures of represented outputs
as coefficients, and a proof using a variable outer tree is
stable under substitution of a derived input. They remain
ordinary closed entries. Neither version should be advertised
as determining the least cut independently of H.

The [finite check](directed-universe-family-splicing-check.py)
uses all 729 commutative binary operations on three values and
all reflexive rows. It finds 3,600 assignments satisfying both
composition and grafting. Of the remaining assignments, 2,608
pass grafting alone and 17,541 pass composition alone. Adding
a fixed constant strictly increases the generated rows for
459 operations. This checks the support calculation, with no
claims about syntax, descent or gluing.

For proofs that really compute on a derivation see
[sections in the old calculus](directed-universe-family-sections.md).
