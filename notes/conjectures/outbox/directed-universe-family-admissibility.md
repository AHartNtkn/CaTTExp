# One admissibility test for first and last extensions

For [the context proposal](directed-universe-family-extensions.md).
I would remove the choice of carrier kind. Keep ordinary
carriers over substitutions and their entries, including
cells. Test **the diagram of requests for an entry against
its possible answers**. The same carrier can give very
different answers to this test at two entries.

For example a set can have many points. An operation choosing
a point for every external object can be too large. An
operation identifying two specified points for every external
object can be harmless on the very same set. A test that
branches on whether the carrier is monic misses this example.

The result here is a sufficient criterion in the full model,
with a finite proof discipline for a fragment. It reduces
existence to ordinary §6 under its usual model hypotheses.
It does not derive the strength of large signatures from
the old finite syntax. Read [the calculations](directed-universe-family-admissibility-examples.md)
for the universe and for two examples retaining witnesses.
The [two relative truncations](directed-universe-family-arity.md)
give an explicit rule on polynomial arities with one formula
for all three cases.

## 1. The test

Use the direction in which the universal comparison runs.
For first write C for structures. For last write C for
structures with the direction of comparisons reversed.
Keep the actual §6 comparisons, including all their cells.
In both cases we seek an initial object in C.

1. **Bound the parameters.** Work on a small part R of the
   substitutions into each parameter telescope. First
   requires closure of this part under the prescribed output
   substitutions on active inputs, including nullary ones.
   Check that restricting outside structures by matching
   with R and extending local ones by empty fibres give

       comparisons(extend L, T) ≃ comparisons(L, restrict T).

   Last requires the same formula in the reversed direction.
   One sufficient test is that observations bound all states
   there and that all equations and transitions restrict.
   These are the [restriction calculations](directed-universe-family-localization.md).
   Ordinary based carriers may take their whole base. The
   construction of R in the full model may use a size bound.
   It must not presuppose the sought first or last answer.

2. **Present the requests on R.** Replace the displayed
   operations and cells by a small ordinary §6 problem B
   of the same variance. Keep the same carrier data on R.
   For each block give the translation of structures both
   ways. Give the following comparison test for local L in
   B and T in the original local problem, over each fixed
   comparison of their previously translated prefixes.

       preservation(expand L, T) ≃ preservation(L, reduce T).

   In this formula directions are again reversed for last.
   The two sides include the identifications of the result
   substitutions. In dependent blocks also require the
   translations of the later boundaries over those prefix
   comparisons. A block can contain equations on the very
   operation being reduced. This permits simultaneous
   presentation of generators and relations.

3. **Check variance on the resulting ordinary problem.**
   Use the [sheet](../../../spec/kernel-summary.md), including
   the original rules on sources of last entries, fixed
   coefficients, and the boundaries of cell entries.
   A small collection of instances does not justify a
   forbidden occurrence of a carrier.

The tests are on arbitrary structures, arities and individual
preservation problems. None refers to a universal solution.
A translation of comparisons merely on connected components
does not pass. For a parameterized construction require the
specified comparisons under restriction as well.

**Proof.** For a given underlying carrier comparison the
remaining data of a morphism are successive choices of
preservation cells. The second test gives an equivalence on
the fibre at each earlier choice. Taking the dependent totals
gives an equivalence of the entire spaces of comparisons.
Composing with the first test gives

    C(extend(expand L), T) ≃ B(L, reduce(restrict T)).

Insert the ordinary first or last structure in place of L.
The right hand side is contractible, including every
preservation cell. This proves the asserted universal
property. In particular one need not show that arbitrary
outside structures can be reconstructed from their reductions.
For syntax the same argument transports (lift) and (unit)
when the translations, inverse cells and contractions are
given by terms with the required substitutions. A semantic
equivalence alone is insufficient for that use.

## 2. How to prove the second test without solving the problem

A useful stronger test works entry by entry. Write Q for
the diagram of original requests on a prefix and Q′ for a
small presentation. Include in a request all the parameters,
active inputs and prescribed boundary. Write D for the
display of permissible answers at that boundary. For example
D can be a fibre of a carrier, or the space of cells between
two given composites. Work with diagrams and sections in
the indicated variance. An external list of requests can
be interpreted one size up. It need not be an object of
the theory.

Supply a map j : Q → Q′ over the boundary diagram, or a
span of such comparisons. Require precomposition

    sections over Q′ of D → sections over Q of j*D

to be an equivalence for the displays that occur. This is
the usual orthogonality test in a slice. Use it also on
the mixed boundary of a morphism. That boundary uses the
source inputs and the target answers in first, with actual
arrows in their original direction in last. The two operations
to be compared must correspond under this test. Then
preservation is the path space between these two sections,
and follows by taking the fibre of the diagonal of the
section equivalence. The same calculation applies to higher
preservation. An equivalence only on the separate endpoints
of a morphism without the mixed comparison would skip this
step. When Q already is small, take the identity.

For diagrams with terms in subsequent entries it is essential
to transport the *uses* of the old operations too. Pull back
a small operation along j at each use and keep the comparison
to the old value. A reduction introducing a new expression
in an open position must still pass §6. For the more general
block test of §1 one may instead give the two preservation
calculations directly.

## 3. A single family of structural proofs

Here is an effective source of certificates. The calculation
is for spaces of parameters and answers over them. For more
general directed diagrams use the section test itself or an
ordinary presentation. No pointwise test on directed natural
transformations is being proposed.

* An equivalence of requests works for any answers.
* If the answer display is n-truncated and j is n-connected,
  restriction is invertible. In slice language each fibre
  of j has contractible n-truncation. At a small request y,
  an answer over its inverse image is a map from that fibre
  to D_y. It factors uniquely with its comparison through
  the n-truncation and thus gives exactly one value in D_y
  with its comparison to the family. This calculation is
  natural in y. Taking sections gives the claim.
* For n = −1 this needs only a cover. An answer descends
  because the subobject on which it exists contains the
  cover. For n = 0 a connected fibre suffices for set
  answers. These two checks can also be done directly by
  image and path arguments. The general n statement here
  is a model argument wherever the indicated truncations
  exist.

Compute the bound on answers from the **declared entries**.
A comparison of two sections of a display with n-truncated
fibres has (n−1)-truncated choices, down to contractible
choices when the endpoints coincide in a proposition.
Indeed sections are a limit of the spaces of choices and
a path space takes one diagonal. Retain the boundary in
this calculation. An operation between directed cells
need not have the dimension bound of an identification.

The familiar cell on W ×_R W is the bottom case of this
calculation. It makes the diagonal invertible by the
[ordinary image argument](directed-universe-family-localization.md#4-can-the-signature-itself-say-that-witnesses-are-unique).
Consequently sections into W over their grades are properties.
The entries giving truncation over R in sheet §9 give
further cases. These facts can be used as simultaneous
conditions on models. Put the structural entries first or
group them with the operations they constrain. Never assume
a truncation merely because it might hold in the hoped-for
initial model.

## 4. Scope

This eliminates a primitive distinction of carriers in the
existence test. It still distinguishes the information carried
by different answers. The inaccessible bound, the interpretation
of indexed diagrams and the old universal constructions are
model inputs. Small in §1 means small in the ambient model
of the old rule. It need not mean below the cut generated
by an example. The argument constructs no term for a class
of all signature instances.

For a finite checker I would accept only supplied structural
proofs. Start with ordinary occurrences, fixed extensions,
the previously justified bounds on substitutions, finite
composition of presentations, the image cell and relative
diagonals, and explicit old equivalences or cover proofs.
An external bound on a whole formation scheme must come
from a proved rule schema, as in the calculations below.
Checking whether arbitrary operations admit some presentation
is no part of the proposal. Full-model existence neither
proves gluing for all such certificates nor settles which
competitors can be quantified over by the closed interface.
