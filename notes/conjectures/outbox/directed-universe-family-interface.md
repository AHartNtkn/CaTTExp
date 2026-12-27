# A checking interface for first judgments

For [the unified proposal](directed-universe-family-unified.md).
Here are the changes I would make before attempting the
formalization. They fix a potential ambiguity about local
premises and give a small implementation boundary. This is a
paper design. Nothing here is a new entry of the current table.

## 1. Pick one surface presentation

I prefer the **longer** declaration on the kernel sheet.

    First X(A : ⋆)
        X(seed)
        inherit first formation
        inherit last formation
        E → B → P cocartesian over B
            X(B), X(E restricted to Core(B)) imply X(E over P)

Write the last line out with families and all its projections
in a library definition. It is an ordinary example of a written
entry, with the total bound certificate. The restriction over
Core(B) is the family of fibres there. P is a groupoid.
The same-index condition applies to the two inputs. In a
pointwise family of problems use i : P → I on the output
and the composite with i on the positions.

The short variable entry is convenient mathematical notation
for this package. In particular the kernel need not have two
formats for matching a target, one recognizing a total hidden
inside the binder and another checking a displayed diagram.
Expand both at **declaration** time. At a use of the shorter
notation expand the supplied single step by its root, composing
its leaf memberships into the receiving family. Conversely use
V equal to the decoding over the parameter as in
[the translation](directed-universe-family-unified.md#5-exact-translation-at-the-universe).
This equivalence concerns the package. A declaration inheriting
only first need not match a declaration inheriting only last.
For the longer spelling a signature rooted at first may still
use a last expression at an open internal place. This does
not license a separate last result at top level.

## 2. Local premises are mandatory

Write a fixed or freshly parameterized entry as data over P,
positions a : J → P, input V and output Y, with the indicated
maps of indices. For a target Z let

    M ↪ J    be the occurrence of V in Z
    D ↪ P    be the relative product of M along a.

A generic action is occurrence of Y in Z **over D**. One way
to check it is a fresh telescope proof with Q a groupoid,
q : Q → P arbitrary and the input premise only on Q ×_P J.
Substitution q = D → P proves the first formulation.
Conversely a premise over Q gives Q → D by the adjunction,
so pullback gives the second. This uses the ordinary laws
of relative images, products and reindexing. Either proof
works with all the other telescope data still fresh. It is
enough to keep the D version in an implementation.

Here is a failure if one merely assumes all inputs over J
in the generic proof. At a two-element P take one position
above each point with input values a,b respectively and output
c at both. Use three distinct points of a represented base
and Z = {a}. Assuming membership of both inputs gives a
contradiction, hence an apparent proof of both conclusions.
The first instance is active and c is missing. Taking D
selects precisely that instance. With no positions over some
p the empty product admits it, as it should.

For an inherited rule there need be no simultaneous display
of every slot as a diagram. The generic local occurrence
witnesses are part of the actual formation derivation. Do
not impose the D construction on such slots without first
constructing their diagrams. In particular a fixed input
of a nested signature is checked in the required shorter
context. Running the tree check on the terms of the cell
ends instead changes the rule.

## 3. What to store

Use the [sheet's convention](../../../spec/kernel-summary.md)
that the rule application records its actual premise judgments.
The following types of data suffice for a conservative first
implementation of the proposal.

* A problem has an earlier fixed telescope, a represented
  groupoid or indexed object base, and ordered entries. A
  written entry has its old telescope, positions, output and
  bound proof at the output. Mark fixed coefficients by
  references to the preceding table. An inherited entry
  takes just one existing formation kind and its indices.
  Use the separate observation and successor checks for
  bounded last. Keep runs with explicit detection evidence.
* The answer block supplies the label groupoid over the
  index, decoding and relative separation. Separation can
  be written by the ordinary diagonal test on pairs of labels
  over one index with an equivalence between their values.
  It is part of the assertion of representability. For an
  unrestricted first predicate there need be no outside last
  rule from which to derive it. A generator is an ordinary
  occurrence at its actual index. Each accepted introduction
  concludes only the relative occurrence inverse.
* A first comparison supplies the two bases and decodings,
  matching index data, target separation and one action
  certificate per source entry. Use ordinary membership on
  generators, the D proof for written entries or forwarding
  of a matching action, and forwarding for inherited entries.
  To transport a certificate supply the two support inclusions
  and any index identifications. Check both directions before
  use. Do not compare definitions by unfolding opaque terms.
  For last comparisons use the actual observation and successor
  inclusions. The output inclusion can be upgraded to a
  cartesian map by ordinary separation.
* For pointwise base change use one map into the source
  index, pulling back all the source data. For a diagram
  connecting colours use one common external parameter for
  the entire problem. A position with index j cannot
  silently use an unrelated bound at i. A general change
  between different diagrams requires an explicit translation
  of the entries, outside this minimal interface.

For literal forwarding compare the normalized presentation
of the **entry** after the supplied ordinary substitutions.
Here normalization means expansion of the fixed surface
notation, not reduction of old terms. Keep the actual
coefficient maps, proved identifications and positions. Merely
recognizing the same name, or the same arity with a different
output, is unsound. A larger target signature can supply the
selected entry without matching the rest. No search for
which actions to forward is needed.

## 4. Structural tests

Make a closed instance an operation symbol of empty arity
with the certified declaration and prefix references as its
validity data. A family block is a package of such fields in
dependency order. The binder for actions is an instruction
for validating uses, never a term in an object context.
[Relative comparisons](directed-universe-family-parameters.md)
with rigid parameters are judgments over presentations. Do
not turn them into an operation binding an old object sort.

Assuming the underlying old checks, the structural cases are
as follows.

* **Weakening and substitution.** A closed reference keeps
  its prefix and type. Substitution in the object context is
  empty on it. For the premises use the old substitution
  lemma where old variables occur. Reindexing a diagram at
  a new parameter uses an ordinary pullback and its comparison
  or a new checked instance. It does not rewrite a name.
* **Fresh-data proofs.** Extend the old context by the displayed
  data and use ordinary proof checking there. Only earlier
  fixed heads are in scope. No new generated head can take
  this context as a list of ordinary object variables.
  A proof intended to use the variable action under such
  data must instead forward the matching rule. Freshness
  and the D construction are checked before the proof.
* **Uniqueness and decidability.** A fixed field reference
  has its one stored boundary. A newly checked instance
  determines its own boundary by the explicit role and
  data. Equality remains raw after substitution. Local
  checking terminates by the finite prefix order, structural
  descent on the given old derivations and finite evidence
  for each certificate. Prefer reference indices with a
  strict earlier-than test to recursive validation of
  possibly cyclic names. Separate witnesses with equivalent
  meanings are not definitionally interchangeable.
* **Opaque definitions.** The checker sees typed data,
  including any explicitly exported comparisons. A changed
  opaque body with the same interface cannot change which
  external positions a supplied signature derivation has.
  For specialization of rigid hypotheses use a map on
  whole proof references, preserving nonvariable heads.
  In particular use the closed self-comparison reference
  when a field reference is required. Do not replace an
  opaque operation in a contraction by a bare variable.
  Patterns use their old syntax. A new constant may occur
  in a substitution into a pattern, never as an extra
  pattern constructor.

This is a reduction to the old checking and presentation
lemmas. It is not a verified algorithm for the current Rocq
or native checker. Implementation would need proof of
agreement for the concrete representations of contexts,
slots, names and relative operations.

## 5. Required examples for a prototype

| Check | Expected result and reason |
| --- | --- |
| Fixed binary operation, one premise missing | That instance is inactive. Other instances still fire. |
| No positions over p | The output at p is required. |
| Pushout at a supplied span | Only its endpoint objects need input occurrences. |
| Arbitrary coefficient introduced inside a fresh telescope and used as a generator | Reject. It was not a fixed coefficient or an input. |
| Extra use of a known label groupoid as a leaf | Require a separate occurrence. The decoding does not supply it. |
| Seed at one index used at another | Require transport or an explicit connecting entry. |
| Total with only base membership | Reject without the fibre premise over the whole core. |
| First and last declared separately, then copied | Match the corresponding kinds, not merely any formation. |
| An entry justified using its own comparison in a premise | Reject the forward reference. |
| A diagram depending on an open object variable | Reject a new head there. Accept a preceding closed groupoid diagram with its old pullback. |
| Fresh target parameter specialized to the first answer | Accept by the closed self-comparison. |
| Free use of a proof for a different fixed target after specialization | Reject unless a checked transport is supplied. |

The [finite check](directed-universe-family-audit-check.js)
compares the active-locus calculation with all restrictions
in 4,608 cases. The whole-diagram shortcut gives 846 false
positives. It also checks 6,451 finite adjunction cases and
67 partial tables of cut comparisons. These check the support
logic only. They do not test old typing, size estimates or
comma realizers.
