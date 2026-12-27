# Matching and descending a dependent telescope

For [extensions over substitutions](directed-universe-family-extensions.md#1-which-substitutions).
There is a simplification. **Complete the object fields once.
Keep all choices of the remaining fields until the final image.**
In particular there is no descent problem for a term across a
quotient of its arguments. The term is evaluated on the generic
arguments before taking the quotient.

This gives the required matching, completion and descent for
finite telescopes of indexed fields as below. The proof works
over an old parameter context. The distinction between an
indexed field and an arbitrary raw type matters at the
[syntax boundary](directed-universe-family-matching.md#6-raw-syntax).

## 1. The precise induction input

A diagram on K supplies genuine families, with identification
as change of parameter. As in the [indexed calculation](directed-universe-indexed-signatures.md#1-statement-of-the-step)
we can use spaces of names throughout. Fix parameters outside
the telescope. For an object variable give a family over K.
For a later non-object variable require the following local
calculation at **one generic preceding diagram** on S.

    construct L → S with a generic value
    for u : T → S, lifts T → L over S correspond to
    choices of the field on the preceding diagram pulled to T.

Keep identifications on both sides, including those on all
earlier boundaries. The comparison must commute with further
restriction. This is a representation of one type of choices.
It assumes neither a match object for the telescope nor a
descent theorem for any of its fields. Section 5 constructs
these L for the usual cell fields. Arbitrary dependence on
earlier choices is allowed whenever their boundary terms can
be evaluated in families.

## 2. One space for the entire calculation

Take finitely many diagrams, on K_j. Use their disjoint
union K or just one diagram for completion. Move the variables
of type ⋆ to the front by exchange. Their types have no free
variables. This says nothing about *terms* of type ⋆ inside
later boundaries. Keep those where they occur. Equivalently
collect the object projections first and retain the original
prefix at every subsequent evaluation.

For each object variable i assemble its family F_i over K.
Apply the [given-family completion](directed-universe-mere-closure.md#the-comparison)
to F_i separately. This gives C_i and D_i → C_i and a name
map K → C_i with decoding identification. Start with

    S₀ = ∏ᵢ C_i

and the pulled-back D_i. With no object variables start at 1.
Using the same K for each variable does not impose a common
choice of representative. In particular it neither forces
two equal fields to have the same automorphism nor introduces
an independent automorphism for a field determined by a term.

At each remaining variable construct L → S as in §1 and
replace S by L. Pull back the earlier fields and append the
generic value. Transport the given next field on K along the
prefix identification already constructed. The lift property
extends the map from K with its identification. Denote the
final object by H, its generic diagram by η and the maps
by f_j : K_j → H.

**Claim.** For any T the maps T → H classify diagrams on T
whose individual object fields occur in the corresponding
D_i, with no restriction on the later choices beyond their
types. This is an equivalence with identifications, natural
in T.

For S₀ take the product of the equivalences of representations
in the completion theorem. At a given family the possible
name together with its decoding comparison is contractible
when it occurs. At a successor step a map to L gives its
projection u and a lift over u. Conversely the projection
comparison in this description contracts against the chosen
projection. Apply §1 to the lift and the prefix equivalence
to u. Moving a field along an identification uses cylinder
induction on the earlier terms. This proves the claim by
finite induction. No arbitrary diagram of all substitutions
into the large context has been formed.

## 3. Matches and change of choices

Compute the matches of two supplied diagrams by

    Mᵢⱼ = K_i ×_H K_j.

At a pair of names the extra datum is an identification of
the represented diagrams. By §2 this includes *all* the
identifications of the fields. More explicitly at a step
L → S first take a path in S between the two projections.
The remaining datum is a path in the target fibre of L
from the transported first value to the second. Reduce the
free target and path to reflexivity by cylinder induction.
What remains is exactly a path in the fibre, including the
projection comparison. This proves the usual recursive
matching formula without a separate comparison grammar
for composites of terms.

Identity, reversal and composition come from paths in H.
For triples use the same H. Every finite comparison of
composites is made there by the ordinary coherence rules.
Enlarging the input list changes H but induces a fully
faithful comparison on the old diagrams. At object fields
use unique naming in the larger completion. At each later
field pullback of the representing display represents the
same choices by §1. The resulting square on choices is
cartesian. This proves independence by passage to a joint
list, including compatibility with composition. For a
substitution of test names, pasting the pullbacks gives
the new match object. For substitution by terms between
telescopes one also needs the indexed substitution comparison
for those terms. Apply it to the generic diagram and then
use §2 in the target, enlarging its object supplies by the
result if necessary.

## 4. Descent needed for the proposal

For one diagram f : K → H take the ordinary lower-case
image of [sheet §8](../../../spec/kernel-summary.md).

    K → R ↪ H,     descended diagram = η restricted to R.

The factorization comparison identifies the original
diagram with its pullback. Since R → H is monic, K ×_R K
is the full match object K ×_H K. This also identifies
every finite iterated overlap by pullback. In particular
the induced identifications are the specified matches,
including the loops. A point of R with identification
to any specified diagram has a contractible space of
choices if inhabited. This follows by first naming in H
and then using the monic fibre of R → H.

For another separated presentation in a common H, the
factorization through it extends from K to R uniquely
with its triangle by the image property. Two presentations
of the same support therefore agree. For any test diagram
in H the pullback of R is the relative image of its matches
with K by [image stability](directed-universe-mere-closure.md#the-comparison).
For a test with new object fields enlarge H as in §3.
In external parameters perform the calculation over their
base, retaining that base in the matches. Pullback here
means pullback of this relative image. Restricting just
the list of generators can of course shrink its support.

This is effectiveness for forgetting repeated names with
their full matches. It proves exactly the descent used to
make a part in the extension proposal. Arbitrary independently
supplied descent data on an unrelated cover would ask a
different question. In particular no inference from binary
pushout descent to unrestricted simplicial descent is used.

## 5. Building the single-field display

At a generic prefix on S, use the following ordinary
constructions. Keep the label in each triangle.

* For a multimap with input families X_i and output Y take
  A = T_S(X_i) from the [tensor calculation](directed-universe-indexed-signatures.md#2-writing-the-entries).
  The desired space over S has last carrier W constrained
  as in Core, a leg u : W → S and a map W ×_S A → Y
  over S. The latter source is a permitted fixed extension
  since A → S is a family over a space. Thus a map from
  T into this last structure over u is precisely the map
  on the pulled-back input into the pulled-back output.
  The pullback triangle supplies the missing leg. The
  tensor comparison gives the original list of inputs,
  including the nullary case A = S.
* For an ordinary directed disk insert the disk at the
  declared gap and use the preceding space of maps.
  Restrict to its boundary diagram and pull back along
  the section specifying that boundary. One can build the
  boundary space by adjoining the faces in increasing
  dimension with their common lower faces already fixed.
  This is the fibre of **one** restriction with its boundary
  comparisons. Independent paths on two copies of a shared
  face would give the wrong fibre. Use (shape) and the
  [comparison in the original gap](directed-universe-dependent.md#3-pasting-universal-objects-and-induction).
* For identification of two choices represented by sections
  x,y of L → S take the pullback of the relative diagonal
  L → L ×_S L along (x,y). Maps into this pullback are
  precisely the identifications over the fixed boundary.
  This step iterates. For identification between two
  object expressions evaluated as families, use the
  [representation construction](directed-universe-closure.md#the-proposed-sheet)
  with both names fixed over the common parameter, giving
  equivalences over it. Use the two inverse laws as there.

For example take A, B, f,g : A → B, α : f → g and a
proof that two terms computed using α agree. Over the
product of the two object completions take the relative
map space twice, the arrow display with its actual two
ends, then the relative path display of the two terms.
If a later field uses the proof, evaluate it on this
last display. Taking the image of the pair of endpoints
before storing α and the proof, and trying to descend
either as a function of the endpoints, would fail even
for a choice of two different parallel arrows.

## 6. Raw syntax

Section 5 is unconditional on new universe rules. For
arbitrary *expressions* in its boundaries it uses the
paper [simultaneous interpretation](directed-universe-dependent.md#2-a-simultaneous-interpretation)
on a generic family. That argument is on visible finite
derivations. Its base-change and substitution comparisons
are essential. The construction above does not establish
them anew. In particular [opaque definitions](../../../spec/kernel-summary.md)
can be expanded for an admissibility result on the expanded
derivation. No internal equality with a hidden body follows.

There is a further issue with the literal
[raw syntax](../../../spec/01-core-syntax.md). The formation
rule for a directed type permits the following test if
read with unrestricted common type.

    A, B : ⋆
    c, d : A ≡ B
    α : c →_(A ≡ B) d

The relative diagonal gives the space of c and d. A path
in that space represents c ≡ d. The ordinary directed disk
between the underlying maps represents |c| → |d|. These
are three distinct raw expressions. Neither (eqv°) on a
single arrow nor cylinder induction on one free endpoint
identifies the last directed type with the displayed one.
After contracting c the other endpoint can still be a
nontrivial loop. A signature entry identifying two objects
is expressly excluded by §6. One cannot simply place both
object identifications in a cone as operations.

Thus the proof covers arbitrary finite *dependency length*
and the indicated families of fields. To extend this proof
to every literal raw telescope one must supply the display
and substitution comparisons also for directed cells above
identification boundaries, or derive a boundary replacement
lemma preserving those cells. This is a gap in the argument,
not an independence result. It does not arise for the
universe parameter (A : ⋆), or for the two object parameters
and middle matching of the path example. There is no reason
to postulate general telescope descent to solve this issue.
