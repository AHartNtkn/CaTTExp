# First and last over a context extension

Read with [the composition lemma](directed-universe-family-contexts.md)
and [§6 of the sheet](../../../spec/kernel-summary.md).
This is the design I would investigate in place of first
judgments with a distinguished class of index objects.

    Γ | Δ  ⊢  X
    Γ | Δ, X  ⊢  …

Δ is a telescope of parameters. A carrier presents an extension
of Δ. An operation with output in X supplies the substitution
into Δ at which its value lies. An observation starts with an
instance of that extension. Cells lie over the corresponding
boundaries. Compare extensions by substitutions over the same
parameters, preserving the entries with the cells of §6.
Take first or last for these comparisons. Several carriers
can have different parameter telescopes.

**The substantive proposal is to allow the base of a carrier
to be given by its substitutions, even when there is no object
representing all of them.** Require the answer, including its
witnesses, to have a small presentation. The check concerns
which substitutions and entry instances can occur together.
This gives two quite different economies. One can forget
multiplicities for a monic extension. For an extension with
witnesses one can often solve the entire problem inside one
small part of the parameter context. Sections 3–5 give precise
sufficient conditions and a failure of dropping them.

## 1. Which substitutions?

Keep Γ as on the sheet. A declaration of parameters specifies
what is preserved over them. In particular distinguish the
following two already meaningful choices.

* Over an object B take the old map to B with its directed
  action and the old triangles on operations and cells.
  This includes the empty base by taking B terminal.
* For substitutions into a telescope with identifications,
  compare the substituted diagrams by identifications of
  their fields, transporting later fields along earlier
  ones. For an object field the comparison is equivalence.
  For a map between two such fields it includes the commuting
  identification after transport. Keep these identifications
  in the pullbacks. Replacing them by equality of isomorphism
  classes loses automorphisms.

The [telescope calculation](directed-universe-family-matching.md)
derives the following presentation criterion for the second
case under the old indexed interpretation. A small
diagram of substitutions has a space of names and the fields
of Δ in that family. Require ordinary presentations of the
spaces of matches between two such diagrams over their names,
including the identifications just described, with identity,
composition and substitution. Require effective images for
forgetting repeated names and descent of the fields along those
images. Supply these constructions uniformly, or derive them
for a formation grammar. This is a mathematical criterion,
not a proposed oracle for checking a context. A small part R
is a diagram with unique name **together with the match**
whenever a substitution occurs. Thus R is full for the specified
identifications. Intersect parts by matching. A presentation
with witnesses can now be an arbitrary W → R. Its vertical
arrows and higher cells are retained. Changing the chosen part
by enlargement over Δ gives the same extension with empty
fibres elsewhere.

For Δ = (A : ⋆), a family of substitutions on names K is
D → K. Matches and images are exactly
[relative representation and completion](directed-universe-family-carriers.md#1-old-data-used-by-the-rule).
For a fixed object of parameters with only identifications
use its Core. A family on an arbitrary test P is read on
Core(P). Equivalently present names on arbitrary P and
normalize by the old expression Core before matching.
The same prescription on a map between object fields uses
the two object matches followed by the space of commuting
identifications, then descent of the map. More generally
a field with a represented family of choices and stable
transport extends the match calculation by a dependent sum
of matches of that field over the earlier matches. Descent
then consists of descending the prefix followed by descent
of that field. Each step needs the indicated old constructions.

This explains exactly what happened to groupoids. There is
no external test that a parameter B of composition is one.
The semantics of identification and its implementation by
the old Core theorem still involve spaces. Dropping even
that semantics would change the problem. For example a
directed map from the empty object to a point cannot identify
their decodings. Conversely replacing every directed B on
the sheet by Core(B) would lose the old based operations.
The distinction is visible already in the choice between
a directed cell and an identification. A formal Γ is never
silently converted to an object B.

## 2. Monic extensions

Take W → R monic in the identification case, equivalently
retain just the part. An entry over a fresh context gives
substitutions at its input positions and at its conclusion.
Demand the indicated implication after every substitution,
including restriction to where the premises hold. There
is no choice of an operation once the implication holds.

For first, bound the conclusion from the inputs and earlier
fixed data. In the full model it suffices that there is
a small part S closed under those implications, and that
parts of S have small presentations. Intersect the closed
parts of S. Each premise in the intersection holds in every
factor, including premises over a whole extension. Hence
the conclusion lies in the intersection. Intersect S with
any competitor to obtain absolute comparison. For last use
a bound S through which every competitor factors. For a
single active state with prescribed observations and
successors take the union of the competing parts. Locally
a state comes from a competitor, hence its observations
hold and all successors belong to the union. Descent of
the assertions suffices. A rule requiring two independent
active states would invalidate this argument.

Bounds are metatheorems of a proposed grammar. They can use
ordinary formation in its actual external places, the
[comma step](directed-universe-family-contexts.md#4-use-as-a-general-bound)
and the earlier [whole-run detection test](directed-universe-family-signatures.md#3-observations-and-successors).
The full-model argument assumes the size and separation
hypotheses of the [intersection proof](directed-universe-family-unified.md#6-existence-and-the-conditional-intersection-proof).
It constructs no ambient object of substitutions into Δ.

## 3. A reduction for extensions with witnesses

Here is a useful stronger result. Fix a small part R. Interpret
the signature inside R by an ordinary §6 signature with
carriers over the corresponding name objects. Call its models
local. Use the following tests on **structures and comparisons**.

First case. Extending a local model by empty fibres gives
a model on the original parameters. Every outside model T
restricts to a local model T|R. For a local L the comparisons

    (extend L → T)  ≃  (L → T|R)

must agree including their preservation cells. Then extend
the ordinary first model. The displayed equivalence and
ordinary uniqueness give the first property against every
T. In particular no premise that T itself lies in R is needed.

Last case. Every outside coalgebra is supported in R, with
its observations and successors there. Restriction and
extension recover the models and their comparisons up to
identification. Extend the ordinary last model and apply
ordinary uniqueness after restriction. A sufficient weaker
test is a restriction with

    (T → extend L)  ≃  (T|R → L)

for local L. This weaker test by itself suffices by the same
argument.

The equivalences are mathematical statements about comparison
data. For a syntactic use give the translations of the data
and their inverse identifications, stable in the other
parameters. In particular retain witnesses of the triangles.
A bijection on connected components would not justify (unit).
This reduction requires no new (nat) at a varying object
parameter.

Here is a way to verify the first test. For each operation
on inputs from R, require the prescribed result parameter
to land in R. Include nullary operations. Require the local
source to give exactly the instances on those inputs, with
all side data. Then restriction applies the outside operation
and pairs the result with its specified lift of parameter
into R. The choices of that lift with comparison are
contractible. Extension works if all active instances on
the extended model arise this way. For maps out of L,
pair the underlying map with its parameter triangle to
factor through the pullback T|R. Preservation of an operation
is the original cell with its boundary over R, by the same
pullback property. Iterate at each higher cell. Forgetting
these pairings is inverse by pullback uniqueness. Check
the instance condition also on mixed comparisons. Arbitrary
nested expressions need a proof of this condition.

## 4. Two calculations

**First.** Grade trees by objects. Take a small family of
leaf labels H with grades A_h, and a binary operation taking
grades A,B to A × B. All changes of grade here are by
identification. A possible R is the completed family of
products along finite binary trees on H, or any presented
part containing the leaves and closed under products with
the indicated action. In the full model the first description
is small by the finite tree construction and closure under
equivalences via names. In the calculus one can instead use
the first monic problem for the two entries. On R write

    W over R
    H → W         over the given leaf grades
    W × W → W     over product of the two grades.

Product acts on identifications and uniqueness of naming
gives the grade map. These are ordinary first entries.
For outside witnesses over S use W_T ×_S (S ×_Δ R)
as the restricted total, where the middle match of parts
is computed as in §1. A pair of restricted trees gives
precisely an outside pair with two matches. Its product
has the induced match. All pairs in an extension come
from the local total. This verifies §3, even for targets
whose other grades have extra witnesses. One can impose
a directed associativity cell over the product associator
with the corresponding boundary. The two triple products
give the required comparisons in R. The cell then restricts
by the same pullback. The monic solution alone would forget
both tree multiplicities and this cell.

**Last.** Fix a small part R of allowed grades, a next-grade
map f on R and an observation D → R. Demand from each
state its grade in R, an observation there and one next
state of grade f(r). The outside grade must agree with
the observed one. The ordinary last signature is

    p : W → R,   d : W → D,   s : W → W
    d followed by projection ≡ p
    s followed by p ≡ p followed by f.

All sources start at W. Matching the given grade with p
factors the whole state family through R. The two equations
are exactly the required boundaries there. Forget and
restore the match by uniqueness. This verifies the last
test, and keeps the transition and observation data.
A more general detection proof can supply R before doing
this calculation.

## 5. Why bounding the parameters alone fails

Even at one result grade consider a **witness** constructor
with no inputs for every substitution A : ⋆. In the full
size model with identification parameters it would choose
a point w_A for every object up to equivalence. For each
fixed A there is a two-point model selecting 1 precisely
on the component of A and 0 elsewhere. The family is
invariant under identifications. A map into that model
forces w_A and w_B apart whenever A and B are inequivalent.
There are more inequivalent discrete objects than components
of any small carrier. Thus no small first model exists.
This argument is about full competitors. It does not
assume a decidable equivalence test in the syntax.

The monic version is just one inhabited grade. This is
the reason to allow large collections of instances for
implications and require an actual small presentation of
the active operations for the ordinary witness reduction.
A quotient of instances can also work if the *signature*
forces descent of the operations and their comparisons.
For last, the empty list of observations on arbitrary
grades would require a state at every grade by testing
one-state coalgebras. A size condition in that direction
is equally substantive.

## 6. Universe and status

Here is the complete proposed surface declaration. Write the
monic condition as the ordinary image cell, as justified in
[the two translations, §4](directed-universe-family-localization.md#4-can-the-signature-itself-say-that-witnesses-are-unique).

    First W over (A : ⋆)
        seed at A₀
        inherit first and last formation
        for a : E → B, from W(B) and (b in B ⊢ W(a ↓ b)) give W(E)
        pr₁ ≡ pr₂ on W ×_(A : ⋆) W over the given match

See [composition of extensions](directed-universe-family-contexts.md)
for the meaning of the third entry. The last source matches
two families on their fields. It does not use a map into an
object of all objects.
A name with its object field gives decoding. The comparison
is over the field, so its identification is retained.
Separation gives unique naming with identification.
The comma lemma recovers the earlier closure class under
the stated library hypotheses. No universe-specific
formation test occurs. A later example may use the previous
name object as an ordinary seed.

For implementation I would use the [common admissibility
test](directed-universe-family-admissibility.md) and its
[explicit polynomial rule](directed-universe-family-arity.md).
Treat §2 and §3 as ways of proving that test. Declare the
ordinary carrier and its cells once. The projection cell
then licenses the [universe reduction](directed-universe-family-admissibility-examples.md#1-first-over-objects)
through the information it gives about possible answers. Keep [rigid comparison
parameters](directed-universe-family-parameters.md) and
the [closed comparison limitation](directed-universe-family-unified.md#8-what-closed-checking-does-not-force).
An absolute comparison in the full model does not enlarge
the range of a finite closed checker.

The [type induction](directed-universe-family-matching.md#6-raw-syntax)
covers every legal dependent telescope with the indicated
indexed term comparisons. The argument on visible derivations
does not supply those comparisons for a hidden parameterized
operation from its type alone. The localization tests remain
sufficient conditions. Semantic comparison equivalences by
themselves do not generate raw substitution and β rules. The relative proof
for monic objects requires the previous gluing hypotheses.
The ordinary reductions rely on the old rules for their
local signatures. This leaves a precise next formalization
test in the tree example, where both the moving parameter
and the witness comparison matter.
