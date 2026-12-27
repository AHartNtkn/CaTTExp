# Which parameters of an entry have to be bounded?

**Revision.** The [current rule](directed-universe-family-current.md)
removes the retained telescope and the condition on discarded
inputs for written first operations. Their arguments are kept
at an ordinary probe in [the split proof](directed-universe-family-splitting.md).
The bounds, cell clause and formation pattern below are
still used.

For [S139](directed-universe.md). I would put the following
condition next to the fixed and open places of
[§6](../../../spec/kernel-summary.md#signatures).

> Bound the result from the inputs. Keep a bounded context
> for the boundary of the entry. A parameter outside that
> context may impose the entry if two answers over the same
> boundary are identified.

There is a qualification on the last sentence. If a parameter
indexes inputs which are themselves being forgotten, the
corresponding inputs must also be determined over their
grades. Apply the same identification test there.

This is a sufficient rule for a fragment of the
[common criterion](directed-universe-family-admissibility.md).
It uses the identity and image cases of the
[arity calculation](directed-universe-family-arity.md).
I would start with these two cases. No truncation index,
cardinal, predicate declaring a carrier monic, or search
for a smaller arity belongs in the declaration.

For example, with A₀ already fixed, the library declaration is

    First W over (A : ⋆)
        pr₁ ≡ pr₂ on W ×_(A : ⋆) W over the match
        W(A₀)
        inherit first formation
        inherit last formation
        for a : E → B, from W(B) and (b in B ⊢ W(a ↓ b)) give W(E)

The first line of the body is the old image cell on the new
base. The two inherited entries cite that line. The last
entry keeps all its parameters. Its bounds use the two
inputs and it would pass without the image cell. See the
[worked checks](directed-universe-family-places-proof.md#5-three-applications).

## 1. The proposed sheet

Keep every old signature. In an extension over substitutions,
a grade is a substitution into the given parameter telescope.
For example a grade for (A : ⋆) is an object. Use the
[matching interpretation](directed-universe-family-matching.md)
of changes by identification. The parameter context of an
entry is independent of the carriers being formed. It can
be used freely to specify grades.

Here are the additional first operations. Write H and Θ
for old finite telescopes over the fixed prefix Γ. The
notation hides the ordinary displayed types and projections.

    Γ,H ⊢ positions P with input grades v, result grade b
    Γ,Θ ⊢ σ : H
    Γ,Θ ⊢ further positions Q with input grades w

    d : (X(v[σ]), X(w) ▸ Y(b[σ]))

There can be different sorts at different positions. The
lists mean families of arguments, one at each position,
with the substitutions retained. For the initial fragment
use a finite list of single positions or a family of points
of a given old object with grades over its Core. Take the
old indexed action of the grade expressions. There is no
restriction to closed points. Empty lists are allowed.

* Require bounds at every object field of b[σ] and of σ
  from the actual input grades v[σ],w and the fixed prefix.
* If σ is the identity of the same telescope and Q is
  empty, that finishes the additional check.
* Otherwise require the identification test at Y over its
  grade and at each sort used in Q over its grade. Nothing
  further is required of the sorts in P.

Use a literal identity substitution. Exchange and unused
parameters can be resolved by the producer before checking.
The second line need not be a projection. A composite old
term can carry exactly the information needed in the shorter
context. In particular a result depending on arbitrary
parameters can itself be the retained substitution.

For cells keep the whole boundary, including the ends, in
the retained context. Section 4 gives a precise finite
version for both directions. Keep the old variance condition
after expanding the lists. For last use the bounded state
presentations of §4. All new parameter binders belong at
the level of declarations. Do not add an operation on a
varying object variable under ordinary (nat).

## 2. Checking the bounds

A bound is a derivation on displayed object places. Supply
the derivation with the entry. Its leaves and steps are as
follows.

* A fixed object term in Γ, or an object field of an input
  grade at a supplied position. In the latter case check
  the position in the actual context of the bound. At a
  dependent position the bound may mention its point.
* Change the result along a supplied ordinary identification.
* Take the selected carrier of an old first or last formation.
  Traverse its external object places in their own prefixes,
  using the [ordinary occurrence discipline](directed-universe-closure.md#the-proposed-sheet).
  Give a bound at each. Bound sorts of that formation are
  never leaves. Check terms in ends by ordinary typing.
* Given a : E → B, bound B and, at a fresh point b of B,
  bound a ↓ b. Conclude the bound for E. The comma is the
  [specified ordinary expression](directed-universe-family-contexts.md#2-exactness).
  Fix its gap. The displayed point can be used in the
  second subderivation. It supplies no new fixed object.

An input at one position can be used more than once.
An object term weakened from Γ is recognized by a supplied
term there and literal substitution. The same applies to
a selected leaf. No search through isomorphic expressions
is necessary. At a shorter prefix use only positions and
terms defined there. Check a supplied tree by recursion
on that tree, even when a comma premise has a larger type
than its conclusion.

Only fields of type ⋆ need bounds. Once they range over
a small part, the remaining choices are a finite tower of
small displays by the [type induction](directed-universe-family-matching.md#6-raw-syntax).
This is a useful difference between an object variable
and an object expression in the type of a later variable.
The latter needs its ordinary indexed interpretation.
It need not itself be an admitted grade.

## 3. Checking identification

For an answer at its complete boundary write two fresh
values there and ask for their identification **over that
boundary**. This is the shape of the last entry of Im in
[sheet §8](../../../spec/kernel-summary.md). At a grade
projection p the generic pair has source W ×_R W. The
identification has to lie over the displayed match. A
path ignoring that match fails the test.

For the finite rule use the following derivations.

1. Cite the literal earlier projection cell for that sort.
   Its projections, match and sort must agree. For a
   telescope grade use the identical pattern on the
   match object. The declaration of this structural cell
   itself is an ordinary first entry on a bounded part.
   It uses no instance of the permission it licenses.
2. For a cell into a fixed or earlier display, give an old
   proof in the generic boundary context as in §4. In
   particular two identifications between the same terms
   in a set agree. The ordinary set datum in §9 suffices.
3. Close under families of such answers by the section
   argument. At inputs in Q use only rule 1 in this
   fragment.

Move structural hypotheses before their uses. This is
valid for the projection cell, which uses only the carrier
and its grade. A hypothesis whose type already uses the
operation being licensed cannot be moved there. Inspect
the cited entries, never a property inferred from what
the eventual first solution might look like.

The test asserts uniqueness *when an answer is given*.
It provides no answer. It imposes no restriction on the
number of other inhabitants of a carrier when the answer
is a higher cell.

## 4. Cells and last structures

Here is a conservative grammar for large families of cells.
Use it also over ordinary unbased sorts. Fix an earlier
small space D of boundary parameters. One can take Core
of an old object. Give in Γ,Θ a point σ of D. Write the
entry in Γ with an extra **fixed** parameter object D in
the source list. For this clause use cells of identification
between maps, or iterated identifications, with this same
list. Derive the ends there from earlier ordinary entries.
The requested instances are the restrictions at σ.
This is a presentation of a family of cell requests. It
does not require the cell already on all of D.

Mechanically replace D in this extra slot by a fresh fixed
L with a map i : L → D, precomposing both ends and their
displayed boundaries along i. Check the resulting entry by
§6, in particular that the other sources of a last entry
remain fixed beside its single state or permitted extension.
To check identification, in the old context of a generic
earlier structure and these fixed data append two variables
of precisely the resulting cell type. Check a supplied
identification between them. For based cells take the
entire block with its projection identification and check
a cylinder between the blocks. Repeat on the mixed boundary
of the comparison of two generic earlier structures,
using the earlier comparison variables of §6. Require
the proof for arbitrary L and i. All these are checks of
ordinary terms. In the simple case of a fixed set target
they follow by its ordinary truncation proof. This clause
requires the generic earlier signature and its comparison
to be expressible as old telescopes. Otherwise use an old
entry or refuse this clause.

For this restriction calculation take D and L with
identification parameters and require the slot to be
cartesian in that parameter. A concrete initial convention
is to write a single source D × S with the parameter on
the left, and substitute i × 1. For first this is an
ordinary open product. For last take S to be the state
or its allowed extension. Use the ordinary fixed-factor
presentation of the product where supplied, or use
D ⊗ S with the old comparison D ⊗ S ≃ D × S for a
space D. Use the same convention for L. This avoids
inferring descent of lax transformations from their
individual components.

For last over substitution grades accept the following
finite presentation. Give an earlier observation diagram
D with grade g and a fixed N → D with a grade h on the
branches N ↓ D varying by identification. Use the
[ordinary translation](directed-universe-family-localization.md#2-last-include-even-the-proposed-successors)
with the completion of g and h, the leg p, observation d
and successor s with their equations. Finite lists of
branch diagrams use one common completion and one
successor entry each. Check the expanded signature.
Additional large cells may use the preceding paragraph
over that expansion. No operation gets permission to
take two states because its answer is unique. Other
bounded last translations can be supplied as ordinary
signatures. There is no unrestricted last object over
all grades.

## 5. Binding a formation

There is one schematic use of §1, with the same checks.
Allow a place to bind a derivation of old first or old
last formation, specifying which one, with a selected
result. The retained context is the one result object.
All external object slots are Q, taken in their proper
prefixes, with the indicated input sort over objects.
There are no P positions. The bound at the result and
the retained field is the formation step with those
slots as leaves. Apply §3 to the answer and to the
slot sorts. No other data about the derivation may be
used in the boundary. The same pattern can be used for
a specified field of a grade when the remaining fields
are fixed and separately checked.

At declaration time check the pattern once. At application
time check an actual old formation derivation and the
membership evidence at each external slot. There is
no quantifier over a table of all checked derivations
in the checker. Do not manufacture one joint object of
all its external arguments in the syntax. In particular
a fixed place of a nested signature stays in its shorter
context. This binding power is a real addition to the
old calculus.

See [the soundness argument and examples](directed-universe-family-places-proof.md)
for the limits of this rule.
