# From components to the whole core without Postnikov convergence

For [S139](directed-universe.md) and the [positive test](directed-universe-positive-last.md).
Here is a limit on a proposed reduction to ordinary closure, and a
semantic repair. The repair works in hypercomplete sheaves on a small
site, including examples where the proposed limit is wrong. It uses
the site. It does not give an old term for the reduction.

## 1. What Whitehead supplies

Consider a family of states closed under taking homs. Suppose the
component set of the core at every state is small, including in
families. In full spaces one bounds the core by bounding homotopy
groups and taking the [Postnikov limit](directed-universe-coinduction.md#2-the-observation-and-the-seed).
Two separate issues arise if small now means represented in a given
S139 family.

1. The based loop components are the invertible part of the
   components of an endomorphism object. Even knowing that the
   larger set has a code does not immediately give a code for the
   subset. A subobject of a set need not be given by a Boolean map.
   One needs a small presentation of the condition or another
   argument. Also a list of proofs at each external integer is
   different from a classified family of stages and bonding maps.
2. Even grant a small tower of all truncations with its actual maps.
   A code for its limit gives a code for the core only with a
   further comparison. Whitehead as derived from (fill) tests a
   **map** on homotopy sheaves. Knowing the truncations of the
   terms of a tower does not compute the truncations of its limit.

For the second point see [Whitehead versus convergence](../../opetopic-types-without-truncation.md#4-w-and-pc)
and Mondal–Reinecke, [Example 3.17](https://arxiv.org/abs/2210.14146).
There is a hypercomplete ∞-topos with an object Z for which

    Z → lim_n τ_{≤n} Z

is not invertible. One can use the site of finite continuous sets
for the profinite group given by a countably infinite product of
groups of order two, with the jointly surjective topology. The
internal category model over a hypercomplete topos has the old
Whitehead rule by the [model argument](../../whitehead-and-cells.md)
and its [application to (fill)](../../truth-values-without-a-universe.md).
By hypercompleteness the comparison in this example cannot even
induce isomorphisms on all homotopy sheaves. In particular an argument
moving a fixed truncation through this limit by eventual constancy
would be incorrect.

This is a counterexample to the **comparison**, not to smallness.
One could even take Z as a seed. Having its code would not change
the comparison. Nor does the example by itself interpret any new
declaration scheme.

## 2. A small presentation lemma

Work externally with choice. Let C be an ordinary site with fewer
than κ arrows for an uncountable strongly inaccessible κ. Use
hypersheaves of spaces. Say a space object is presented below κ if
it is the hypersheafification of a simplicial presheaf with fewer
than κ simplices in total over the site and dimensions. For sets
this is equivalent to having fewer than κ sections in total. Indeed
take presheaf components and sheafify, using twice the plus
construction. Sieves, matching families and quotients remain below
κ by regularity and strong limit. Conversely use the sheaf itself.
The same statements hold on C/U for every U. No subcanonical
hypothesis is needed.

**Lemma.** Let Y be a hypersheaf, given by an objectwise Kan local
fibrant presentation. For every U, n ≥ 0 and boundary
b : ∂Δⁿ → Y(U), form on C/U the presheaf

    V → U  ↦  Fill_b(V) = fibre at b|V of
                         Map(Δⁿ,Y(V)) → Map(∂Δⁿ,Y(V)).

If each sheafification of π₀ Fill_b is a set presented below κ,
then Y is presented below κ. There is no bound on the number of
possible b in the given presentation of Y.

**Proof.** The displayed restrictions are Kan fibrations, so strict
fillers compute homotopy fibres. Build a sequence of simplicial
presheaves over Y starting from the empty presheaf. At stage m
write L for the current presheaf. Do both of the following for all
finite dimensions and all U.

* For each horn in L(U), choose a filler for its image in Y(U)
  and attach the simplex along the horn, tensored with the
  representable at U.
* For each boundary in L(U) with image b, take all sections of
  the indicated sheaf of components over all V → U. For each
  section take a covering sieve on V on which it has actual
  representatives in Fill_b, one on each arrow of the sieve.
  This uses local surjectivity of a presheaf onto its associated
  sheaf and representatives of components. For each resulting
  W → V attach a simplex tensored with the representable at W
  along the given boundary restricted to W, mapping to Y by the
  representative.

All attachments at one step can be made by a single pushout of
coproducts. If L is below κ, only fewer than κ boundaries and horns
occur, since their domains have finitely many nondegenerate simplices.
For each boundary the section and sieve counts are below κ. Each
representable is below κ. Thus the next stage and the countable
union L∞ are below κ. Crucially, the second step ranges only over
boundaries already in L. Attaching for every actual simplex of Y
would give no estimate.

The union is objectwise Kan by the horn step. Given a boundary
in L∞(U) and a specified filler of its image in Y(U), the boundary
factors at some stage. At the next stage one obtains locally a
filler whose image agrees with the specified one up to homotopy
relative to that boundary, after further refinement if necessary.
Indeed equality in the associated sheaf of components gives local
equality in the presheaf of components.

For clarity this implies a local weak equivalence. Dimension zero
gives local surjectivity on components and dimension one gives
local injectivity. At a base vertex of L∞, a pointed class in
dimension r ≥ 1 is represented by an r-simplex with constant
boundary in the Kan target. The same lifting statement gives
local surjectivity. A representative sent to zero bounds an
(r+1)-simplex with its other faces constant by the Kan description
of pointed homotopy groups. Lift with this boundary to get local
vanishing. These tests sheafify, including the tests over all
restrictions of the base vertex. Thus hypersheafification inverts
L∞ → Y, as claimed. ∎

The lemma uses a colimit of approximations to the **map** to Y.
Convergence of a tower of truncations is absent. Hypercompletion
enters in the last sentence, where an equivalence on homotopy
sheaves suffices.

## 3. Application to cores

Use internal categories with the usual core and hom calculations
in slices. Assume now that smallness of the component sets means
the set bound in §2 at every generalized state over a site object,
also after restrictions. Allow mere successors locally, as long
as the hom with its comparison is locally represented. The bound
on a sheaf of sets is local for a covering sieve of a site object.
Indeed a section over any V is determined by its restrictions to
the pulled-back sieve, a product of fewer than κ small sets.
Sum the bound over the arrows V. This also handles any fixed
finite iteration of mere successors.

Fix a state and put Y equal to its core, working on the appropriate
slice site. For n = 0 the lemma asks for the original component
bound. For n ≥ 1 a boundary of a topological n-disk specifies
two parallel (n−1)-disks with their common boundary. The space
of fillers is their path space in the space of fillers one level
lower. This follows by expressing the boundary sphere as the
homotopy union of two disks along their common boundary and the
disk as the corresponding cylinder relative to that boundary.
Equivalently the fibre of the diagonal of a space at a pair is
the space of paths between them. This description is natural
under restriction. Replacing the topological pair by the simplex
and its boundary gives the same homotopy fibre.

For two points of a core their path space is the invertible
subspace of the core of their hom. The inclusion is monic, hence
between any two of its points the path space agrees with that in
the larger core. Iterate this observation on the preceding pairs.
The resulting filler space is the invertible subspace in the core
of an n-fold iterated hom. Its component sheaf embeds in the
component sheaf of that core. Indeed two sections of a monic
subspace locally joined in the larger space are locally joined in
the subspace. This proves injectivity after passage to sheaves
of components. Subsheaves satisfy the same external section bound.
Thus §2 applies, and the whole core is presented below κ.

This proves the reduction for the indicated **size interpretation**
on a site, assuming the hom and core calculations. If a universe
classifies precisely such locally small presentations, it gives
the corresponding membership by that hypothesis. A verification
of closure of a proposed classifier under the entire sheet is a
separate task. The proof uses external cardinal bounds, even for
taking subobjects. It does not assert that a syntactically given
family satisfying just literal closure is such a classifier.

## 4. The remaining uniformity problem

At the start of the construction in §2 one uses a small collection
of local representatives covering the component sheaf. Later one
does the same for each matching problem, preserving a map into
Y throughout. Neither operation is supplied merely by a code of
the component set. For example, the two points interchanged by a
loop over the classifying space of the group of order two give
a cover of the base with no section. A procedure selecting one
representative from each fibre of an arbitrary cover would already
fail there. That example does admit a small covering family, so
it does not refute a weaker collection principle either.

A route imitating §2 internally would need small covering families
with lifts, a coherent way to iterate their construction, and
a small presentation of the resulting comparison to Y to which
(fill) applies. A proof by towers instead needs a convergence
hypothesis in addition to the small tower. No separation of the
component and whole-core **admission rules** follows from the
nonconvergent example, and no derivation of the former from
literal S139 closure is established here.
