# Which extensional reflection would suffice?

**There is an exact instance for the three conditions on M in the
second prompt. It is not an instance of all the hypotheses of Taylor's
transfinite iteration draft.** The distinction can be tested already
over ordinary sets.

Use Paul Taylor's programme (<https://paultaylor.eu/ordinals/>) in the
following versions. The results about the particular functors below
are applications and variations, not claims attributed to Taylor.

* Well Founded Coalgebras and Recursion (<https://paultaylor.eu/ordinals/welfcr.pdf>),
  13 December 2026, §§3, 7–9. Extensionality concerns the structure
  map into the functor, with respect to a chosen class of monos.
  The greatest ensemble problem in §7 and the reflection problem
  in §9 are distinct. In particular the argument for Theorem 9.15
  uses the size and cancellation hypotheses of Assumptions 9.9
  on the left class.
* Transfinite Iteration of Functors (<https://paultaylor.eu/ordinals/trafif.pdf>),
  9 September 2026, Proposal 1.5, Assumptions 2.1 and 2.3, Lemmas
  8.8–8.9 and Theorem 8.10. The fibred construction lets induction
  be controlled by the base and requires an isomorphism in each
  fibre for extensionality. It computes iterates along supplied
  data. It does not assert stationarity of every iteration.
* Replacement as an Adjoint Functor Theorem (<https://paultaylor.eu/ordinals/repaft.pdf>),
  19 October 2026, introduction. The general adjoint argument uses
  unbounded subset selection and Replacement. Invoking it here
  would require additional justification.
* Well Pointed Endofunctors (<https://paultaylor.eu/ordinals/welpef.pdf>),
  24 September 2026, Theorem 8.7 and Proposition 9.9. The alternative
  formulation via a reflection into fixed points has a potentially
  large colimit requirement. Section 2 below gives a way of specifying
  just the required bound in this application.

## 1. What is already provable

Work in the pretopos of the question. For a pair (A,P) a strict map
preserves and reflects P. For countable disjunction let S(A) be
the two constants and A^ℕ modulo equality of the indicated truth.
Truth of a sequence is ∃n P(aₙ). A coalgebra A → S(A) always exists
by constant sequences, and is unique because the codomain is separated.
Here separated means that equivalent predicates identify the elements.
The construction is functorial on strict maps.

This choice of functor matters. For the raw polynomial 2 + A^ℕ,
extensionality of a coalgebra says that its head and ordered children
determine the element. For the functor of enumerated subsets it
compares sets of children. Neither identifies the leaf ⊤ with the
constant disjunction of ⊤. The semantic quotient in S makes that
identification possible.

For a mono V ↪ A the pullback of S(V) ↪ S(A) along the structure
map consists of those a whose truth is represented by a constant
or a disjunction of a tuple from V. Thus Taylor's induction test
is exactly generation by these operations **relative to A**. We
call a generated separated object a fragment. For a generated A,
its effective quotient identifying equal truths is the reflection
into fragments. Pulling back a relatively closed subset proves
generation of the quotient. Every strict map into a separated
object descends uniquely. This argument pulls actual tuples forward
and uses no lifting of quotient tuples.

A useful obstruction applies even if one changes the factorisation
system on this same category. Let M contain the maps out of the
initial object and be preserved by S. Write Xₙ = Sⁿ(∅). Then

    Xₙ → S(Xₙ)

is in M for every finite n. Indeed it is Sⁿ of the initial map
∅ → S(∅), by uniqueness of strict maps into separated objects.
Moreover for any A, the elements whose truth belongs to Xₙ form
an M-subobject of A by pulling back Sⁿ(∅) → Sⁿ(A) along the
iterated structure map. Thus even the empty object and the first
few genuine stages already pass the extensionality test. For
example 2 is extensional and can lack a countable existential
operation. In sheaves on the Cantor space the union of the clopens
where an entry of the generic sequence is 1 is not clopen.

If M also creates directed colimits as in Assumption 2.1(f), the
same reasoning extends through any external ordinal construction
in a Grothendieck topos. At a limit λ use the colimit of the stages
in the category of pairs, namely their union with its induced truth.
All earlier inclusions into a later stage are M-maps, by applying
S at successors and using the colimiting legs at limits. More
explicitly at successor β+1 the adjacent inclusion is S of the
preceding one if β is a successor. If β is a limit, the maps
X_α → S(X_α) → S(X_β) for α < β are an M-cocone, so the mediator
X_β → S(X_β) is in M. All comparisons commute by separation.
Consequently extensionality for this S cannot generally force
closure. The hierarchy can have strict successors beyond any fixed
ordinal, as in the example of permutation actions on spaces in the
companion on length. This argument is about this functor and these
inputs, not all possible applications of Taylor's proposal.

## 2. An ordinal-free reduction

Let C be the external preorder of generated separated fragments,
ordered by representation of all observations. Equivalently there
is a strict map, necessarily unique. Use either of the following.

1. Logical observations and the one-round construction S for any
   fixed vocabulary, including the old elements explicitly.
2. Rational lower observations and S adjoining rational constants
   and Cauchy limits as in *A bound on partial constructions, and
   exactly what rat 0 ≠ rat 1 needs*.

All references to a family in C mean actual objects and predicates
over the parameter object, stable under substitution. This makes
sense without a type of all fragments. S takes C into C by pulling
back a closed subset and then using the head cover. It is inflationary
and monotone. As the category is thin, the two maps S → S² coincide
and S is well pointed.

A fixed point is precisely a closed fragment. By induction every
fragment maps to any closed one. Conversely a greatest fragment is
closed since S takes it to another fragment. Thus the subcategory
of fixed points is reflective iff there is a greatest fragment.
Even a reflection of the empty fragment suffices. The proof by
bounds in the companion shows that one upper bound **outside** C
also suffices, provided it is an object of separated observations.
For logical observations this is precisely existence of a separated
truth algebra. For the metric construction it is equivalent to
rat 0 ≠ rat 1, with no assertion about countable primeness of Σ.

This gives some content to the smallness question. There is no
need to collect all the fragments as elements of a single object.
It suffices to represent their observations in one family. For
the metric case even the double negations of those tests suffice.
Ordinary reflection in §1 gives a union for any *given* family by
reflecting the sum. That operation supplies no indexing object for
all the observations.

## 3. A different coalgebra instance for the conditions in the prompt

Here is a precise way to separate the formal requirements in the
prompt from the stronger ones in the papers. It uses the idea of
a fibrewise isomorphism in Taylor's Lemma 8.9, with a different
choice of base and functor. It works equally for either C of §2.

Take as base the downward closed subobjects I ↪ ℕ, ordered by
inclusion. Write

    p(I) = (∀n, n ∈ I),        sI = {0} ∪ {n+1 | n ∈ I}.

The key is the constructive equivalence p(sI) ⇔ p(I). Work in
the following external category D.

* An object is I together with a fragment X over the subterminal
  p(I). This is a family in a slice. It does not require deciding
  p(I).
* An arrow (I,X) → (J,Y) consists of I ⊆ J and an arrow of
  fragments X → Y restricted to p(I). The category is thin.
* E consists of arrows with equal base. M consists of arrows
  inducing an isomorphism on the fibre over p(I).

These are definitions on sets, families and maps available in the
question. They do not posit a set of all I. The following checks
are important.

**Factorisation.** Factor an arrow through (I,Y restricted to p(I)).
The first map belongs to E, the second to M. In a square with an
E-map on the left, the two left bases coincide. On that base the bottom
arrow is B → D and the right arrow is C ≅ D. Take B → D → C.
The diagonal is unique. Both classes are closed under retracts
since the category is thin, giving an orthogonal factorisation
system.

**Initial maps, pullbacks and preservation.** The initial object
has empty base and empty fibre. All its outgoing arrows belong
to M. Every arrow is mono. Pull back an M-map with base J ⊆ L
along a map (I,X) → (L,Z) by taking I ∩ J and restricting X
to p(I ∩ J). The right fibre isomorphism gives the map to the
other object and the pullback property. Define

    F(I,X) = (sI, S(X)).

The equivalence p(sI) ⇔ p(I) makes this well typed. S commutes with
restriction since the observation tests, quotient and fixed arities
do. F preserves M since S preserves isomorphisms. In particular
preservation here makes no assertion about powers of covers.

**Well-foundedness.** There is a unique structure map to F by
I ⊆ sI and X ⊆ S(X). Every object is well founded for the
M-subobject induction test. Indeed a subobject in M with base
J ⊆ I has fibre the restriction of X. Its broken pullback has
base I ∩ sJ and again the restricted fibre. Progressiveness implies

    I ∩ sJ ⊆ J.

Induction on n shows n ∈ I ⇒ n ∈ J, using downward closure at
the successor step. Thus J = I and the M-arrow is invertible.
This calculation uses exactly one class M for the induction test
and for extensionality.

The result even holds if one tests **all** monos for induction.
Two fragments have an intersection in C. First take pairs of values
with matching observations, then take the least relatively closed
part of that family. This is the meet since any generated fragment
mapping into both maps into the relatively closed part by induction.
Thus for an arbitrary subobject (J,Y) the broken pullback still has
base I ∩ sJ, now with fibre the meet of the restrictions of X and
S(Y). Progressiveness again gives I = J, and on that base

    X ∧ S(Y) ⊆ Y ⊆ X.

The meet contains Y. Every operation on Y whose result belongs to
X has that same result in S(Y), hence in the meet by relative
closure. Therefore Y is relatively closed in X, and X is generated,
so Y = X.

**Extensionality.** The structure map is in M iff X → S(X)
is invertible over p(I). In particular consider the single
well-founded coalgebra

    A = (ℕ, empty fragment).

Any map from A has target with base ℕ. Therefore even one map
from A to an extensional coalgebra gives a closed fragment, hence
the desired conclusion. Conversely a greatest fragment G gives
the reflection (ℕ,G) of A. In fact every (I,X) then has reflection
(I,G restricted to p(I)). This uses stability of the closed,
generated object under pullback, which follows from the indexed
inductive presentation of generation. Any map into an extensional
coalgebra factors uniquely because its target fibre, restricted to
p(I), is closed. All arrows here are coalgebra homomorphisms by
thinness.

Thus, with precisely the structural conditions on M written in
the question, the reflection statement is **equivalent** to the
corresponding goal. This is a way to express the missing assertion.
It provides no independent reason to assume it.

## 4. The failed hypothesis, already in ordinary sets

Taylor's Assumption 2.1(f) requires the inclusion of M to create
directed colimits. Test the increasing diagram of finite initial
segments Iₙ = {k | k < n} with their unique empty fibres. It is
a diagram of M-maps. Its colimit in D is A, since a cocone forces
the target base to be all of ℕ and the empty fragment maps to
any target fibre. Its legs are in M. But the cocone to (ℕ,B)
is also in M for **every** fragment B, whereas the mediator

    (ℕ, empty fragment) → (ℕ,B)

is not in M for nonempty B. Use the two truth constants or the
rational cuts for B. This refutes the condition even in Set.
Equivalently the new fibre over the limit can contain information
seen on none of the earlier fibres. The equivalence in §3 is
therefore not an application of Taylor's full draft assumptions.

There is also a size issue with 2.1(e) if the working base is
the pretopos itself. M-subobjects of A correspond to downward
closed subsets of ℕ. Representing this assignment in slices would
already classify arbitrary propositions. Send a predicate φ to
the initial segment {n | φ}, then read membership of 0. If necessary
take the effective quotient by equivalence of this test to obtain
unique codes. The scheme of considering each I separately in §3
says nothing about such a representing object.

## 5. What Pataraia does and does not supply

Having all internally indexed unions of fragments is distinct from
having an internal directed-complete poset of them. Pataraia's
argument would need the latter or a separate justification of the
large join used by the proof. There is no such step in §§1–3.

For comparison, a set-sized bounded poset with distinct bounds
and suprema for directed families indexed by arbitrary objects
already codes all double-negation-stable propositions. For φ take
the directed family with bottom always present and top present
under φ, indexed by 1 + φ. Its supremum equals top if φ holds,
and equality to top implies ¬¬φ, by considering the case ¬φ.
Restrict to elements with stable equality to top and quotient by
equivalence of that test. Stable φ now have unique codes. This
explains why using unrestricted directed completeness would bring
in much more than the metric bound above asks for. See also
de Jong and Escardó on small complete posets and resizing (<https://arxiv.org/abs/2102.08812>).

The outstanding question is whether the bounds of §2 follow from
the kernel, or from a substantive reflection construction respecting
the remaining hypotheses. The answer for the three stated conditions
must not be substituted for that stronger assertion.
