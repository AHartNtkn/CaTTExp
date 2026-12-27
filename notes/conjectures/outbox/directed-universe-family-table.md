# Closed declarations, comparison and relative canonicity

> **Correction, 2026-12-27.** In the closure condition for an inherited formation entry, "every actual glued assignment" is to be read with derivations in the language before the family, in any finite telescope. A later introduction whose derivation mentions later constants is covered by replacing them with variables. The lemma is in §3 of the [reading](../../reviews/universe-split-and-table-reading-2026-12-27.md).

Use the [current split construction](directed-universe-family-splitting.md)
with this proof. The optional subobject size case below
can be omitted.

Use the [factorization](directed-universe-family-reduction.md).
This note specifies a finite interface for which I can
justify the new structural and gluing cases. All claims
about the old calculus are relative to the
[old hypotheses](directed-universe-family-gluing.md#3-inputs-to-the-relative-proof).
The new part of the proof is the treatment of comparisons
to later data, including an induction with the answer
itself in the hypotheses. No initial algebra in the comma
for the new large signature is assumed.

## 1. Rows

The unit of checking is an ordered table. Every actual
new constant has empty ordinary arity. A row with a
telescope of conclusions is appended in dependency order,
checking the next type in the prefix just obtained.
A block is admitted only as a whole.

* A first declaration over objects specifies a finite list
  of positive clauses with their place derivations. Its
  data are names K varying by identification, decoding
  F → K and separation, that is, the ordinary diagonal
  test for matching the decodings. A declaration over
  fixed D supplies a monomorphism J → D. Express the
  properties by the old Core and inverse data. The
  structural identification is required in this step.
  All unrestricted choices in the translated problem
  belong to the ordinary stage.
* Introduction records the owner, clause index and actual
  data in the earlier prefix. For a diagram on P it gives
  a name with the identification of the family, or a
  lift to J over D. Require the positive premises at
  every specified position on that diagram. For a
  formation binder check the actual old formation and
  all its external slots in their shorter prefixes.
  The types of all conclusions are ordinary representation
  or factorization telescopes. Equivalent presentations
  by inverse data can be used since the fibres are
  propositions. There is **no** new operation with an
  arbitrary ordinary parameter as input.
* Comparison to a presented part Z is the ordinary map
  over the grades, including its triangle or decoding
  identification. Check each clause by a proof on fresh
  ordinary data with the local premises, or by forwarding
  an identical clause with the indicated transports.
  At an inherited binder use forwarding. All old terms
  in such a proof are from the strict prefix of this
  comparison. A generator for Z can depend on the source
  answer only if Z is already formed. The binder of the
  source clause is never changed retrospectively.
* The remaining declarations are actual old first and
  last expressions, old terms and checked definitions.
  For example a first operation over an image J is the
  operation on the whole fixed family of positions on J.
  A requested instance is obtained by first naming its
  point of J and then using the old operation there.

For a fixed family of requests on P require the output
on the locus where all input premises hold, or check at
a fresh arbitrary restriction Q → P with premises on Q.
See [the active-locus counterexample](directed-universe-family-interface.md#2-local-premises-are-mandatory).
For a fresh telescope use the analogous generic proof
on all actual data, retaining every identification.
A proof that uses a new head on those free variables
is refused. In particular the fresh telescope is a
premise of a validity check and is never the arity of
the newly appended constant.

## 2. Induction into a part of the answer

Let U denote the declared part. Allow a comparison to
Z ↪ U defined **after** U by earlier ordinary data.
At each clause give the following proof on fresh data.

    input names in U and lifts of them to Z,
    a name in U for the specified output
    ⊢ a lift of that output to Z over its U-name.

Include the matches. With no recursive inputs this
requires the conclusion over each generator with its
specified lift in U. In particular the output hypothesis
is only membership in U. It cannot assume the new lift
to Z. This formulation handles a predicate defined only
on U. In the full interpretation compose Z ↪ U with the
inclusion of U. The introduction in U supplies the
output hypothesis, so the displayed proof makes this
composite closed. Leastness gives the desired section.

For J ↪ D of the [translation](directed-universe-family-reduction.md#4-forgetting-a-parameter)
the useful example is a property of a whole request.
Suppose a candidate has argument object A over J,
result map b and monic answer Y. Pull Y back along b
and take the relative product along A → J of the
answer on A, whenever that product is available.
Equivalently take the last subobject over J specifying
a map on the arguments into Y over b. The latter uses
the allowed extension by A → J over a space. It is
monic by uniqueness of the answers. A proof of this
property at every generator with its J-name therefore
builds the requested operation on J. For an identification
cell use its space of choices over J with the supplied
contraction. These constructions require a represented
property of the request. If no such display has been
supplied, provide the ordinary operation on J directly.
A nonunique result is never chosen by this induction.

## 3. Structural checks

Use the sheet's explicit boundaries. The following are
paper reductions for an implementation with an old
checker for tables of fixed constants.

**Formation and typing.** Type-check the declared
telescope of parameters, its displayed instances and
the finite proofs of the place judgments before allocating
the block. Build each conclusion type from the recorded
data by old substitution and actual old constructors.
For example representation takes the given family and
the already declared decoding, and a comparison uses
the two projections and the displayed match. Check these
constructed types with the old checker as well. The
subject of an occurrence is the entire supplied diagram.
No choice of an equivalent diagram changes a type.

**Weakening.** Extending an admitted prefix by fresh
references leaves every earlier row and its result
unchanged. In ordinary contexts new heads have unique
empty substitution. The remaining cases are the old
weakening lemma. Use fixed references or adjust de Bruijn
indices by the usual lifting on going under a binder.

**Substitution.** Ordinary substitution is empty on a
closed head. It acts on its uses in old terms exactly as
for an old closed constant. On a generic proof check
under the displayed extensions and lift the substitution
through each. For fixed data in a declaration use the
[place substitution lemma](directed-universe-family-places-proof.md#7-substitution-in-the-check).
For substitution of table parameters use a map from
each reference to a single earlier implementation of
its entire block. Traverse the suffix once, replacing
references in *all* endpoints and premise annotations.
Forwarding must be preserved as a checked forwarding
or supplied proof, not merely a map of underlying
carriers. The identity and composite laws follow by
induction on this list and old simultaneous substitution,
up to consistent renaming of allocated references.
For the basic substitution discharging a rigid target
by its answer use the [retraction](directed-universe-family-parameters.md#2-substitution-and-a-retraction).
This is not a rule for replacing a constant by any
extensionally equivalent expression. In particular
do not substitute a variable for a nonvariable head in
a contraction pattern.

**Uniqueness and decision.** Lookup is functional and
has one checked result telescope per reference. Uniqueness
of ordinary types therefore has exactly the fixed-head
case in addition to the old induction. Compare syntactic
types after substitution. Keep all transports explicit.
Decide a table left to right with backward references.
Each new test is either old checking, comparison of
specified data after substitution, recursion on a
supplied tree, or inspection of a supplied old derivation.
An inherited clause is checked by its pattern at formation
and by the actual supplied derivation at use. A comparison
does not enumerate instances. Each successful Boolean
branch reconstructs its rule with the checked evidence,
and inversion on the recorded rule gives that branch.
This is soundness and completeness for **annotated**
derivations assuming the corresponding old tests. It
does not decide existence of proofs of the premises.

**Universal operations.** On an ordinary stage use the
actual old (lift), (unit), (unit-β), (nat), (nat-β).
On a part, the space of comparison data over a fixed
match is a proposition by the diagonal. With the checked
comparison as centre this gives a path to any other
comparison including the triangles. To move a term in
a motive on the comparison use old cylinder induction
on that path. At the centre the path agrees with
reflexivity since paths in a contractible space are
contractible, so (ind) with its comparison gives the
propositional computation. This uses the ordinary
representation of comparison data as sections and
the old term comparisons for those sections. There
is no new definitional computation. In particular
there is no (nat) in the rigid parameter of a clause.
[Open quotation](directed-universe-last-gluing.md#1-a-varying-proposition-already-tests-naturality)
would make even the two-value example inconsistent.

## 4. Relative lifting of the table

Fix the syntactic term model of the **whole actual
finite table**, including the heads being lifted. Denote
syntactic points by G. Interpret closed constants in
prefix order. This distinction lets the syntactic side
use a specific introduction or comparison without
assuming its semantic lift. Work under the old relative
size, componentwise finite-limit, interpretation and
readout hypotheses cited above. Take the working
bounds successively above the syntactic background and
earlier fixed semantic data.

For a first family on objects take the separated supply
S of [triples](directed-universe-family-gluing.md#4-a-supply-of-relative-values)

    (k in G K_s, L small, L → (G F_s)_k).

It has the required syntactic projection. A small
semantic family with the given syntactic representation
is represented there with its triangle. For a part over
fixed D use instead the pullback of G J_s along the
comparison D_c → G D_s. Monicity of G J_s → G D_s
uses preservation of the diagonal pullback. Every
subpart below keeps the entire syntactic projection
and restricts the semantic space by a union of components.

Call a subpart closed if for every actual glued assignment
to a clause, at every permitted restriction, input
occurrence in it and a **specified syntactic output
representation in the declared answer** imply output
occurrence in the subpart over that representation.
There is no syntactic introduction postulated on
hypothetical open data.

S is closed. For objects use the semantic bound tree,
including the earlier coefficients, position evaluations,
ordinary relative size and [the comma calculation](directed-universe-family-contexts.md#2-exactness).
The latter uses the actual interpreted comma expression
and its free family over the semantic base. If using
the additional bound of [§5](directed-universe-family-reduction.md#5-arbitrary-additional-positions),
the displayed inverse of the diagonal gives an inverse
on the semantic component because the relevant pullback
is componentwise. Its fixed base is a space, so the
semantic domain is equivalent to a union of components
of that base and is small at the new bound. This proof
does not require G to preserve images or powersets.
For represented D use the pullback defining S.

Intersect all closed subparts, keeping the syntax, to
obtain U. Each assignment to the premises in the meet
is one in every factor. The representation in S with
the given comparison is unique together with its
match, so the semantic output factors through the
intersection. This includes positions over a whole
parameter and holds at every restriction. The
intersection is on a small space in the larger model.
No intersection in syntax is used. Separation of U
is inherited from S with its triangles. This interprets
the data row. Each actual introduction supplies exactly
the syntactic representation required by closure and
therefore lifts.

**Later comparisons.** By the time a comparison to
Z is to be interpreted, U and Z have been lifted.
Inside U take the part V whose values occur in Z.
For §2 take the part admitting a lift over the given
U-name. This construction has the whole syntactic
projection by the *syntactic comparison being lifted*.
Use that map on the syntactic side to fix the required
output comparison in Z. On the semantic side keep
the components satisfying the relative occurrence
test, including agreement with that comparison.
This is an external subpart with its map to Z by
uniqueness of the representations. Equivalently take
the pullback of the separated diagrams of matches.
In the relative case Z ↪ U its syntactic projection
is already an equivalence.

To prove V closed, take input data in V and the required
syntactic output in U. First obtain the **glued** output
in U by closure of the finished U. Now the fresh proof
of §2 applies to these actual data in the comma. It
uses only earlier lifted terms. Its output in Z agrees
with the prescribed comparison by separation, so the
output lies in V. For a proof without the output
hypothesis omit that step. For forwarding, use closure
of the already lifted target with the output syntax
composed with the syntactic comparison. The inputs
were supplied by V. This proof works for an earlier
or later Z in the prefix of the comparison. It would
be circular if the proof could invoke the comparison
currently being checked.

Consequently U lies in V by minimality in S, giving
the lift over the actual syntax. The use of V **inside
U** is essential. A predicate over a completed answer
need not even be defined on the unused part of S.
For several mutually generated sorts take simultaneous
tuples of subparts with the same coordinatewise argument.

## 5. Readout and limits of the theorem

The rest of the translation uses ordinary terms or
actual ordinary signatures over the earlier fixed
data. In particular an operation with a choice of
witness and the square preserving it are lifted by
the old theorem for §6. They are never lifted by
choosing representatives of a cover. All appended
heads have empty ordinary arity, so on environment
paths take their constant cylinders. This gives the
old relative section and hence the old readout at
its stated free shapes and natural numbers, under
precisely its syntactic presentation and readout
assumptions.

This is relative canonicity for closed tables of the
described form. It is not a canonicity theorem for
an arbitrary free algebra parameter. Use the retraction
only on proofs genuinely discharging it. The full
comparison property is stated in the model ranging
over all competitors. The [closed-spectrum obstruction](directed-universe-family-spectrum.md)
still applies if that semantic requirement is dropped.
