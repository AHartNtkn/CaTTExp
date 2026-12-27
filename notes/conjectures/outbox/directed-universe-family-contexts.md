# Composition of context extensions

For [S139](directed-universe.md). Replace the restricted composition
line in the [previous design](directed-universe-family-decision.md).
Here is the object example of the
[context proposal](directed-universe-family-extensions.md).

    First X over (A : ⋆)
        X at the given seed
        inherit ordinary first and last formation
        X(B),  b in B ⊢ X(a ↓ b)    imply X(E)     (a : E → B)

Either gap of the [old comma](../../extension-by-comma.md) can be
used, with the matching variance. Fix one throughout the proof.
E, B and a are fresh ordinary data. The middle premise ranges
over an extension by a point. The last entry can be written once
for arbitrary maps. No sort test on B, lift on a, or operation
choosing transport is in the declaration.

## 1. Meaning of the binder

Read the point with **identifications** as changes of parameter.
An assertion of membership concerns objects up to identification.
An arbitrary directed arrow between parameters cannot transport
such a proof. In the old library the premise is relative occurrence
of the family

    (E ↓_B B) → B

restricted along Core(B) → B. In particular it requires a single
family assertion, stable under substitution. Checking a list of
closed points would give a different rule. Core here is the
[ordinary last expression](../../../spec/kernel-summary.md)
on an arbitrary object. This interpretation still uses the
theorem about its invertible cells.

More explicitly for extensions E → B → P over any P, write
X_P(B) for the same family assertion for B → P. At p take
the comma of a_p : E_p → B_p with the identity of B_p.
The rule is

    X_P(B),  X_B(C)   imply X_P(E)
    C_(p,b) = (a_p ↓ b).

Compute C using vertical arrows. Take the pullback of Arr(B)
along P → Arr(P) at identities, then pull back its source
along E → B and use its target. Arr is the arrow object with
the chosen gap. With pseudo pullbacks these formulas include
the identifications. Arrow objects preserve the pullbacks
in question by their mapping property. Pasting gives the
displayed formula in a fibre. In particular one must take
the comma *after* fixing p. An absolute comma can include
arrows from a different fibre. Along P′ → P the vertical
arrow construction pulls back by the same calculation.
Equivalently perform the whole calculation on the family
over Core(P), using Core(B ×_P Core(P)) ≃ Core(B) by the
universal property of Core. No claim of arbitrary base
change for free fibrations is involved.

## 2. Exactness

Assume ordinary closure including the finite constructions
below, and work throughout with the indicated parameter.
Then over an admitted B,

    X(E)    iff    b in B ⊢ X(a ↓ b).

Left to right is ordinary last formation with inputs E, B
and a point. The arrow and point are terms. For the converse
temporarily assume closure under totals of cocartesian
families with admitted base and fibres. The free family
C → B is such a family by the comma theorem. Hence X(C).
Now calculate

    C ≃ E ×_(B,src) Arr(B)
    C ×_Arr(B) B ≃ E ×_B B ≃ E

where the last leg from B selects identity arrows.
All three inputs of the second pullback are admitted.
The proof uses no claim that the identity section is full
or that a retract splits in a prescribed manner. It also
proves the relative size bound for the proposed entry
independently of X. At each parameter take small B and
small comma fibres. The old free fibration theorem and the
semantic small total bound give small C. Ordinary closure
gives small E. In the relative gluing argument use these
steps on the semantic side of an actual diagram, retaining
the given syntactic classification of E. This requires
interpretation of the comma and Core constructions and
their comparison on parameters as in the
[conditional intersection proof](directed-universe-family-unified.md#6-existence-and-the-conditional-intersection-proof).

Conversely assume just the displayed entry and inherited
formation. For the diagrams T → G → P of the
[composition proof](directed-universe-family-composition.md),
every G_p is a groupoid. In it the identity section into
the arrow object is an equivalence over the source, and
target agrees with source along that section. Thus the
comma family agrees over G_p with T_p → G_p. This derives
the previous composition entry, uniformly in the indices.
That proof now gives directed cocartesian totals. Explicitly,
restrict a given family to the core of its base, take the
total there by the derived entry, construct the small
given-family classifier and its total, then pull back along
the classifying map. The map can mention the original large
total in its term boundary. This uses the old external-slot
discipline and the same finite-tree or indexed-library
hypothesis as that proof. There is no use of the converse
of this paragraph in its derivation.

So the two closure conditions have the same competitors
under those hypotheses. The new generator has an independent
size proof. Its comparison can be forwarded at the original
diagram without synthesizing a classifier in the checker.

## 3. What composes without any guard?

There is a useful derived class of maps. Say that a map
preserves admission if pulling it back along any D → B
with admitted D gives an admitted total. Quantify also
in every parameter context, with D admitted there.
Identities qualify. Base change follows by pasting and
composition by applying the two implications successively.
For a cocartesian map this property is equivalent to
admission of its fibres. Test by points in parameters for
necessity, and use stability and directed totals for
sufficiency. The point test uses admission of the terminal
object. The argument applies dually with the corresponding
cartesian theorem.

On an admitted B the property for arbitrary maps is simply
X(E). Test at B for necessity and form an ordinary pullback
for sufficiency. Thus §2 gives an exact local test there.
Over a large B one may apply §2 after each admitted test.
An absolute comma test there can be too strong even for
the identity. Take a large discrete collection of sources
with a single arrow each to a terminal vertex. The incoming
slice at that vertex is large.

Point fibres alone are too weak. Over the walking arrow
put a point at either end and arbitrarily many distinct
arrows between them, all sent to the generating arrow.
The total can exceed any proposed working size. The comma
at the target retains the parallel arrows between the
two objects over the generating arrow and the identity.
Even the identity test on the walking arrow detects failure.
This explains exactly where unrestricted composition of
pointwise assertions would go wrong.

## 4. Use as a general bound

For a fixed entry at a generic output E allow a map a into
a previously bounded B. Bound the comma at the fresh point
from the input positions there. Discharge the point by §2.
This is a rule on finite bound derivations. The point and
the map introduce no free object coefficient. One may use
it under earlier parameters and repeat it at a sequence of
extensions. It equally bounds a family of operations or a
family of witnesses. The universe example asks to inherit
this step with the two bounds as leaves. Ordinary formation
still needs its variable entry. A change of carrier by itself
does not entail closure under every future signature.
