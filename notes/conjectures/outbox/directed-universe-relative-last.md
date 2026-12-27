# An ordinary last structure in a larger classifier

[S139](directed-universe.md). Observe **the whole core** at a state.
In full models this gives the same support as the component test.
Internally it avoids reconstructing spaces from homotopy groups.
Here are the construction, the comparison with a lower generation
and the remaining size assumption.

## 1. A general last predicate

Fix groupoids S and P with maps a,d : P → S, and a monic groupoid
map b : G → S. A position p goes from a(p) to d(p). Form the
ordinary last signature

    X
    s : X → S
    g : X → G
    b g ≡ s
    next : X ×_S P → X
    s next ≡ d pr₂.

Adjacency denotes functional composition. The pullback uses a.
It is exactly X.N of [sheet §6](../../../spec/kernel-summary.md)
since S is a groupoid and s an earlier leg. Both equations are
cells on allowed sources. The occurrence of X in the target of
next is genuine. Take W to be the core of the last carrier.
The entries restrict since W ×_S P is a groupoid. Maps from
groupoid coalgebras and their invertible comparisons factor through
this core by the core property.

**Lemma.** W → S is monic. It is the greatest subobject Q of S
contained in G for which a*Q is contained in d*Q.

Give W ×_S W the coalgebra of pairs. The two guards agree over S
by monicity. At a position use the same p for both successors,
transporting the second incidence along the given path in S.
Pair the next states by their comparisons to d(p). Both projections
preserve all entries with the given triangle on s. In detail the
action on the extended source is the map of pullbacks induced by
the projection and its s-cell, by (nat) checked at the identity.
The comparison of next laws is the path used to pair the outputs.
The guard comparisons lie over a monic map. This supplies the cell
entries of the morphisms as well. For clarity take the
leg of the pair to be s₁. Use identity and the pairing path
α : s₁ ≡ s₂ as the two projection triangles. Apply (unit) to
the composites into the bare last carrier, before taking Core.
The comparisons at the carrier and at s identify those maps
**over S**, with projected path α. This identification lifts
to the core by testing with groupoids. Thus the first projection
is inverse to the diagonal, the other composite being identified
by that very path over S. This proves monicity.

For a subobject Q the two inclusions in the assertion give exactly
the guard and next with the indicated triangles. The lift gives
Q → W over S. Conversely W satisfies both inclusions. Equivalently

    W ≃ G ∩ Π_a(d*W)   in groupoids over S.

Indeed the right side contains W by its structure and is itself
postfixed by monotonicity. Apply the greatest property. The
[relative product](directed-universe-row-guard.md#1-the-slice-calculations)
uses only a fixed extension. This is an internal proof without an
induction on finite paths. With a passive groupoid parameter use
the total graph keeping the parameter constant across transitions.
Restriction along a parameter map preserves the answer. Any
coalgebra after restriction gives one on the original graph by
composing its index map (positions at that parameter are unchanged),
so its lift factors back through the pullback.

## 2. The graph of homs

Take a larger completed family E over S in the [hierarchy](directed-universe-hierarchy.md).
Let P consist of triples (s,x,y) with x,y points of E_s and a
the projection. For d classify the family of homs of E_s at x,y.
It is an old family over the triples by the [vertical arrow construction](directed-universe-positive-last.md#2-why-this-generates-the-seed-and-literal-closure).
Its upper membership follows from the generic hom signature
with the decoding as coefficient. Use the completed classification
comparison to obtain d with its hom identification.

Fix any family L of groupoids over a groupoid. For b take the
relative image testing membership of Core(E_s) in L over S.
Take the core of E over S, form the representation groupoid
for L and that family, and take its image over S. No map choosing
representatives in L is required. Apply §1. The answer W with
the restriction of E is terminal for the following observations
among families classified by E.

* The space of objects and equivalences of each value merely
  occurs in L, over the state groupoid.
* At each pair of points the hom occurs again among the values.

For chosen successors send the given states to S by classification
and use the specified equivalences of successor values to write
the next law over S by univalence. For mere successors first take
the image of the state map in S. On pulling back along the cover
from the states its guard holds and each successor lands in the
image. Descend these inclusions along the cover and its pullback
to positions since their targets are propositions. Conversely
the constructed family has the chosen successor. The space of
factorizations of a given classifying map through W is contractible
when inhabited, by monicity. Together with the contractible original
classification data this gives uniqueness including the decoding.
For a directed base use its core here and apply the [given-family
classifier](../../directed-classifier.md) to W.

The construction requires only the ambient graph and groupoid
coefficients. No new cartesian morphism syntax is needed. The
comparisons come from the ordinary leg into S. The hom law is
allowed because d is fixed before forming the last signature.

## 3. Comparing two actual generations

Let C with decoding D be a lower completed family. Take E to
contain it, with the comparison j : C → S, for example after
seeding the next generation with the two lower raw objects.
The map j is monic by the two univalence comparisons. In §2 use
the groupoid locus of D for L. Equivalently just use the lower
representation image on Core(E_s), since a representation includes
an identification with this groupoid.

There is a canonical map

    u : C → W  over S.

Indeed lower members have lower-small core and lower-small homs
by the old signatures, applied uniformly over C and its pairs of
points. Use their lower classifying maps and compare after j with
the upper ones. This makes C a coalgebra. The lift is u. In
particular u is monic. No size detection has entered.

Here are three ways to get the reverse map.

1. **In full models** at a lower inaccessible, each finite hom
   has small core by the coalgebra. In particular it has few
   components, so [size detection](directed-universe-coinduction.md#2-the-observation-and-the-seed)
   gives smallness. Conversely small objects have small cores
   at all positions.
2. **With positive admission** apply [one closed test](directed-universe-positive-last.md)
   to E restricted to W. Its core membership is the guard.
   For the component version take the old set reflection as
   a bound using that core membership, or use the identity
   cover of the core. The successor itself gives Again. Thus
   the lower image is all of W. Its completed classification
   gives v : W → C over S. Both composites are identities
   by monicity over S.
3. **With just the S139 hierarchy** use the [finite-core size
   argument](directed-universe-core-size.md) under its tower and
   reconstruction hypotheses. At dimension zero the given bound
   is precisely the starting point for the reconstruction.

This identifies the universe on the core. The directed one follows
by classification over each core and the given-family theorem. The
full subcategory of the larger directed classifier on W is equivalent
over decoding to the lower directed classifier. Full faithfulness
here uses the hom comparison with Fun. Equivalence of label spaces
alone would be insufficient.

## 4. Start with a seed instead of a lower family

There is a stronger use of the same syntax. Keep the ambient E
over S. **Discard the lower family and the groupoid coefficients.**
Give a seed a₀ in S with identification of its value with A.
Write c : S → S for the map classifying Core(E_s), formed once
by ordinary closure in the ambient classifier. In the component
variant use the set of components instead. The maps c and d are
fixed throughout.

A closure requirement is given by groupoids and maps

    J ← I → S,    r : J → S.

A point of J is an instance, I_j is its space of inputs, the
right leg v gives their values and r gives the output. Write
p : I → J for the left leg. All the data may be large relative
to the intended answer. Use a finite list of requirements. They
must be supplied on the ambient classifier, before forming the
first signature. No selection of elements from a cover is allowed.

For a variable groupoid T over S with projection t define two
expressions.

    Prem(T) = Core of the last structure
        y : Y → J
        f : Y ×_J I → T
        t f ≡ v pr₂

    Run(T) = Core of the last structure
        s : X → S
        g : X → T
        t g ≡ c s
        next : X ×_S P → X
        s next ≡ d pr₂.

Prem is separate for each requirement. In Run we have written
the guard as a triangle in place of explicitly naming the
pullback. For monic t, its guard is c*T, so §1 applies.
Write y and s also for the resulting projections. Prem over J
is the dependent product of v*T along p.

Now use **one ordinary first signature** with groupoid carrier T
over S, made monic by the relative proposition datum. Its operations
with their base terms are

    1 → T                over a₀
    T → T                over c t
    T ×_S P → T          over d pr₂
    Prem(T) → T          over r y       for each requirement
    Run(T) → T           over s.

Here are the places to check in the grammar.

* The base S of the first carrier is fixed. Monicity is exactly
  the relative diagonal entry for a proposition as in the
  [ordinary image calculation](directed-universe-row-guard.md#1-the-slice-calculations).
* The source T ×_S P is a nested limit with a leg to T and a
  leg to P and a law in S. Only the target T of the first leg
  varies. The occurrence of t in the law is in a term.
* Both extended sources inside Prem and Run use **fixed** maps
  p and a. The new occurrence of T is in a target of a last
  entry. Its projection t occurs in an end of a law in S.
  The projections used in the outer base terms are the ordinary
  last legs restricted along Core. Core itself uses its argument
  in a target. Thus the inner last carrier may recur and the
  outer first carrier occurs covariantly. No map out of T has
  been freely installed as an operation in a first signature.
* In particular one should not try to write the positions as
  an extension by a family already restricted to T. That would
  move T into a fixed place. Work over S, test all the inputs
  there and only then return a point of T.

The first four kinds of operation are all instances of Prem.
For the seed use J = 1 and I empty. For c take I = J = S with
p and v identities and r = c. For homs take I = J = P with p
identity, v = a and r = d. These agree with the displayed sources
by the unit property of the corresponding products and the fact
that T is a groupoid. Take disjoint sums of the finitely many
diagrams to combine them. A premise over a summand is the old
premise, by base change. Thus besides the groupoid and monicity
entries the signature needs just two operations, one on Prem
and one on Run.

**Theorem.** For this first carrier the restriction of E is
generated from A and is also the last family for the test that
its observations c belong to T. More precisely

    T ≃ Run(T)   over S.

Moreover it is the least subobject containing the seed, closed
under c, homs and the specified requirements, and containing every
run for its own observation bound.

Indeed the second and third operations make T a coalgebra for
Run(T). The ordinary last lift gives T → Run(T) over S. The final
first operation gives the reverse map. Both objects are monic over
S, hence the two composites agree with the identities. Every
other such subobject carries the first entries by the product and
last properties above. The first recursor gives the inclusion,
unique over S. Conversely each of the listed closure conditions
is witnessed by the corresponding constructor. All inclusions
retain the decoding by pullback. This argument gives both maps
in the calculus without iterating a transfinite chain in syntax.

This is a genuine mixed construction. In §3 the lower class was
already available and the reverse comparison cost a theorem.
Here the last-to-first inclusion is an ordinary constructor of a
new *least* class. It does not follow for an unrelated earlier
family by the same argument.

## 5. Instantiating the requirements

**Dependent totals.** Use the ambient directed classifier U of E.
Take J the groupoid of pairs of an s in S and a diagram E_s → U,
with equivalences of pairs. Use the core of the fixed-extension
last structure with leg to S and map from its extension by E
to U. Let B → J be the pullback of E and q : Z → B the
cocartesian family obtained by evaluation. The output r is the
ambient classifying map for Z → J. It is available by a single
ambient total instance. The generic base and fibre are decoded
objects with their supplied ambient codes. For I take J ⊔ Core(B)
over J. On the first piece v gives s and on the second the core
of evaluation. A point over an instance in Prem(T) is exactly
a lower base together with lower membership for the fibres over
all points, with their required coherence. The operation supplies
lower membership of the total. In particular an arbitrary diagram
over a groupoid of parameters with those input data is treated
at once by a map into Prem. No family of chosen raw codes occurs.

**Ordinary operations.** For the function object take J = S²,
two positions, and r classifying the family of cartesian function
objects. Both arguments vary over equivalences. This needs no
covariance of Fun in its first argument on the directed classifier.
Likewise use the groupoid of spans for pushouts, or of arrows of
sets for fibres. The parameters recording maps are not extra
object inputs. For a fixed displayed signature supply its groupoid
of instances with the external object maps and the ambient
classification of its chosen output. The recipe then uses exactly
those input maps. This requires the actual parameterization of
the template, including open places and the fixed coefficients.
It is not an automatic classifier for the syntax of every signature.

**Exact bound in the full model.** For example require ℕ and 2
as constant outputs, Boolean powers, subsets of sets specified by
characteristic functions, dependent totals and the component-set
operation. The two variants of c now give the same least class
in an ambient full classifier with adequate room. Indeed the
first missing discrete cardinal κ is inaccessible by the
[arity argument](directed-universe-first-arities.md#1-the-two-orders).
If there is a smaller adequate inaccessible, its full support is
a competitor by size detection, so a discrete cardinal is missing.
Every T-member is κ-small by component and hom closure. For the
component guard, finite paths now put every κ-small category
into Run(T). For the
whole-core guard add just ordinary pushouts of spans. Every
κ-small space has a simplicial set presentation with degrees
of size below κ. Its realization uses the supported degrees,
pushouts and countable coproducts by the [semisimplicial
argument](directed-universe-first-arities.md#4-how-much-already-follows-from-closure).
The coproducts use the dependent total over a discrete supported
set. The inclusion of spaces into categories preserves these
colimits, being left adjoint to Core. Thus all κ-small spaces
belong, and the path argument applies to this guard too. This proves both
adequacy and minimality. Extra templates preserving smallness
at this cutoff do not change it. Here the interpretation of the
first signature uses **all** instances in each parameter groupoid.
The argument does not require a code for all such groupoids in
S itself.

If there is no adequate smaller bound, this construction may
return the whole ambient class. In the full model with the tests
just specified it must do so. A missing discrete cardinal would
give a smaller bound and, if none is missing, all component sets
(and, with pushouts, all cores) qualify. The last
property finishes. There is no impredicative code for the
ambient classifier in itself.

## 6. A single comparison for a pre-existing family

For a lower family as in §3, consider the **component** version
of the map u. Its invertibility for suitable upper classifiers
is equivalent, allowing extra declarations, to the following
restricted admission scheme.

    Given a closed family X over a groupoid, lower membership
    of its component sets over the states, and mere recurrence
    at homs over the pairs, conclude lower membership of X.

One direction applies the scheme to W. In the other direction
adjoin an upper level containing the lower block, the state base
and total using the [packed seed](directed-universe-hierarchy.md#2-recovering-a-tower).
Classify X there by pullback closure. By §2 its image in S
lies in W, hence in C by the comparison. Pull back the decoding.
This proves the assertion for actual families, without an internal
object of arbitrary certification trees. For bounded exits with
a uniform lower classification one can adjoin the lower decoding
as extra states, using its own hom closure. No equivalence with
arbitrary finite proofs in varying point contexts is asserted.

If adding this particular strength is desired, one can use the
single comparison for each such pair of levels in the familiar
form Inv(u). Indeed a positive admission of the family on W
derives the inverse data, so the relative metatheory of that
scheme applies by expansion. This is stronger as a design demand
than simply using the whole-core construction of §3. The
[component issue](directed-universe-component-limit.md) is why
one should not advertise the comparison at components as proved
from literal closure.

The constructions here remove the need for a new morphism mode
**inside a supplied ambient classifier**. They do not create that
ambient size out of the universe-free theory. For an absolute
interpretation one needs the existence assumption of [first
arities and last categories](directed-universe-first-arities.md)
or the equivalent bound for the full model. In syntax the mixed
signature handles given templates. Extending its finite list
changes the first problem. Stability of the full-model answer
does not give an identification of two such first carriers in
the calculus.

## 7. Finite check

[The finite calculation](directed-universe-last-check.py) enumerates all
directed graphs on three states with an observation function to the
same states and a chosen seed. It includes a fixed binary requirement.
For each graph it checks the adjunction of finite observations and
Run by independent reachability and descending iteration. It compares
the mixed iteration from the seed with the intersection of all closed
supports and checks T = Run(T). Among 41,472 pointed cases, 4,224
give a strictly larger support with Run than with the other operations
alone. For a simple example take only self-loops, constant observation
0 and seed 0. The other operations retain just 0, whereas Run adds
every state. These are arbitrary finite graphs, not a separation
theorem about universe signatures or an audit of higher cells.
