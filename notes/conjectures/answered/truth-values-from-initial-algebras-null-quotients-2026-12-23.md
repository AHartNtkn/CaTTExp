# Effective quotients of null objects over a Grothendieck topos

**The proposed countermodel cannot work over any Grothendieck topos
of sets.** This includes bases where infinite sequences through the
relevant quotients do not lift. The obstruction is that the full
category of ambient effective quotients has a subobject classifier.
In fact it is itself a Grothendieck topos. Over a localic base it
is the whole base.

## 1. Statement

Let E be a Grothendieck topos and fix a set of pointed objects T.
An object N is null if for each such T the constant-map morphism
N → N^T is invertible. This is internal nullity, so constancy holds
with arbitrary parameters. The application takes the two objects
given by the underlying sets of the free increasing-sequence-complete
poset on a comparable pair and of the two-point averaging algebra.

Let Q be the replete full subcategory of objects X admitting an
ambient epi N → X with N null. This agrees with taking ambient
effective quotients of null objects by null equivalence relations.
Indeed products and subobjects of null objects are null, so the
kernel pair is automatically null. Assume the ambient two-element
object 2 is null. Below we show this assumption is necessary even
for Q to have two disjoint points in any object.

The use of *ambient* quotients and *all* arrows between the resulting
objects is part of the statement. A quotient computed by reflecting
its result back into null objects is a different construction.

## 2. Closure under arbitrary small coproducts

Products of null objects are null by the exponential adjunction.
A subobject of a null object is null since the value at the chosen
point of T belongs to that subobject. In particular every subterminal
is null.

For every external small set S, the copower ΔS of 1 is null. The
tests ΔS → 2 for membership in each singleton jointly separate maps
into ΔS. To see this with parameters, decompose the domain of two
such maps locally according to their two summand indices, using
pullback stability and disjointness of coproducts. Distinct indices
are distinguished by the first singleton test. All tests of a map
T → ΔS are constant by hypothesis, so the map agrees with its value
at the point.

It follows that any small coproduct of null objects is null. Project
to ΔS. The index is constant in T and, locally on the parameter,
one is in a single summand where constancy follows. No assumption
about countable products of covers is involved.

Conversely suppose some X in Q has two global points with initial
equalizer. Lift both through N → X on a common cover, using only
the pullback of **two** covers. Over that cover the two lifts give
a mono from 2 into N, since the points are disjoint. Thus maps from
T to 2 with arbitrary parameters are locally constant in T, equal
to their value at its point. This equality descends. Therefore 2
is null. In particular the hypothesis is forced if Q has disjoint
finite coproducts, since the terminal and initial objects and finite
limits agree with E as shown next.

## 3. The classifier

Q contains 1 and 0, is closed under ambient subobjects by pulling
back a null cover, and is closed under finite products by taking
finite products of covers. Thus finite limits are inherited. Q is
closed under all ambient epi images by composition, and under small
coproducts by §2 and coproducts of covers. Here and below ordinary
external set theory is used for small collections of witnesses.
One can use collection and take all witnesses in a collected set.
There is no application of choice in the internal logic of E.

For an arbitrary object B of E, let bB ↪ B be the union of **all
subobjects of B that belong to Q**. This is a small union because
E is well-powered. It is the image of the coproduct of their domains,
so bB belongs to Q. Every map X → B from Q factors uniquely through
bB, because its image belongs to Q. Thus b is right adjoint to the
inclusion. In particular, writing Ω for the ambient classifier,

    Ω_Q = bΩ

classifies subobjects in Q. Truth factors through it. Every ambient
subobject of an X in Q belongs to Q and its classifying map factors
uniquely through bΩ. Conversely monos in Q are ambient monos by the
diagonal test and inheritance of finite limits. This proves the
classification directly.

For X,Y in Q the exponential in Q is b(Y^X), by the same adjunction
and preservation of finite products by the inclusion. It need not
be computed by simply using the ambient exponential. This already
proves Q is an elementary topos. The ambient natural numbers object
belongs to Q by §2 and retains its recursion property by fullness.
In particular Ω_Q has distinct bounds in a nondegenerate base and
computes joins of arbitrary internal sequences in Q. The internal
quantifiers of Q give truth algebras for all the stipulated logical
identities valid there.

## 4. Small generators and the initial algebras

For completeness, take a small generating family G of E. For every
member take representatives of all its ambient epi images belonging
to Q. There are only set-many, since an epi is determined up to
isomorphism by its kernel pair. These images form a generating family
in Q. Two distinct arrows from X in Q are distinguished after a map
from a generator of E, hence after the image of that map in X, which
belongs to Q.

All small colimits of diagrams in Q are computed in E. Their ambient
colimits are epi images of coproducts and the universal property
restricts by fullness. The coproducts are disjoint and universal and
equivalence relations have effective universal quotients, inherited
from E. Epimorphisms in Q are ambient epis too. Factor through the
ambient image in Q and use that an epi mono in an elementary topos is
invertible. Thus Giraud's theorem applies (Johnstone, *Topos Theory*,
§0.4, <https://pages.jh.edu/rrynasi1/NewFoundations4Math/Literature/Toposes/Johnstone1977ToposTheory.pdf>).
Hence Q and its slices are Grothendieck toposes. The same small
essentially algebraic presentation of the stated signatures as in the
companion on sequences gives the required initial algebras.

If E has a separating set of subterminals, every object is covered
by a coproduct of subterminals, which by §2 is null. In this case
Q = E. This applies in particular to sheaves on any space under the
Boolean nullity assumption.

## 5. Consequences specifically about lifting

Even for an ambient epi q between members of Q there is no step in
this proof asserting q^ℕ is epi. A more precise observation is useful.
If an external sequence of global elements of its target has no
simultaneous local lift in E, it has none in Q. It is a sequence in
Q by the coproduct description of ℕ and fullness. An internal local
lift in Q would give a cover in Q and a map from its product with ℕ
to the source of q. These are an ambient cover and the same product
in E, a contradiction.

**Application to both sites of the companion on sequences.** In each
site WLPO is internally false. Every nonempty probe receives a map
from Cantor space C over a fixed point, constant at a point of the
probe. On C consider its tautological binary stream. A test probe
forces all entries zero iff it maps into the singleton zero stream.
It forces the negation iff its image misses that singleton, since any
point in the inverse image would witness zero on a nonempty test.
A local decision would therefore give a finite jointly surjective
family of compact spaces each mapping into the singleton or into its
complement. The complement would be a finite union of compact images,
hence closed, which is false. Thus no nonempty probe forces WLPO.

For clarity, here is why this makes 2 null for W and J of §1.
For W, every w is above 0 by induction. If a Boolean test distinguishes
0 and w, use the supremum of the increasing sequence taking value 0
until a given bit stream has a 1 and w thereafter. The test decides
whether the stream is constantly zero. Equality with the test at 0
rules out a 1, and inequality rules out constant zero. This gives
WLPO, a contradiction.

For J use the three laws

    M(const x) = x,   M(s) = M(s₀, M(tail s), M(tail s), …),
    M(x,y,y,…) = M(y,x,x,…).

If a test distinguishes 0 and t, start with empty prefix and endpoints
obtained by appending constant 0 or constant t and applying M.
Appending a single 0 or t to the prefix gives two subintervals with
the old outer endpoints and a common middle endpoint. Indeed equality
of M-values is preserved by prefixing, by the second law, and the
third identifies the middle values. Keep the half whose endpoints
still have the original two test values. This deterministic recursion
gives an infinite sequence of digits in {0,t}. Given any binary stream,
follow those digits while its bits are zero. From the first 1 on,
switch to the constant tail whose endpoint has the **opposite** test
value to M of the infinite digit sequence. This uses only finite
prefix tests to define each entry. If there is a 1, the resulting
M-value has that opposite test value by construction. If all bits
are zero, it has the original value. Comparing tests again decides
constant zero. Thus in both cases decidability of Boolean equality
forces every test to agree with its value at 0, also with parameters.

Now the two quotients q and p of the companion are themselves
quotients in Q. The input streams are null, since an exponential
into a null object is null by interchanging the two arguments, and
the rate restriction is a subobject. The code relations agree in Q
and E. Indeed on objects of Q the subobject posets and pullbacks
agree, so their quantifiers agree by adjunction. The discrete objects
and the required powers into null objects agree as well. The global
sequences of classes constructed there therefore fail to lift in Q
itself, by the first paragraph of this section. Nevertheless Q has the
classifier and a nontrivial bounded countable-join poset.

Thus failure of lifting is compatible with the construction of the
classifier. The latter uses a **coproduct of all the relevant images**
inside one ambient object. In a general locally cartesian closed
pretopos neither a suitable ambient classifier nor external small
coproducts of this size are supplied. The proof excludes this proposed
family of countermodels. It does not extend the classification argument
to all the categories in the question.
