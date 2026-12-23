# No fixed ordinal bounds the stages of countable disjunction across all models

**Answer to the finite-stage lifting question.** For the hierarchy
starting with just ⊥ and ⊤, the map

    Σ_{n : ℕ} Xₙ^ℕ  →  (⋃_{n : ℕ} Xₙ)^ℕ                         (B)

need not be a cover. There is an **increasing** sequence of global
elements on the right with no common finite stage, even locally.
Its existential join is missing from the union. Even an ordinary
least upper bound operation on that union is impossible in the example.

In fact one Grothendieck topos realizes every countable successor
rank, and the first stationary stage of this hierarchy is exactly ω₁.
More generally **no external ordinal works uniformly over all
Grothendieck toposes**, even at uncountable cofinality (§6).
Even the **internal W-type of countably branching trees** can fail
as index object (§7). The quotient forgetting a tree stage need
not lift on sequences, although any sequence of trees has an upper
bound. Ordinals here are external ordinals used as constant objects. We use
ordinary classical set theory with choice to construct the model.
Consequently it satisfies the assumptions on effective quotients and
initial algebras, including stability in slices, as explained below.
This answers the question about I = ℕ in Known 4 and excludes any
fixed external well-founded set as a general length bound. It does **not**
exclude a suitable object I in each category or address arbitrary
extra predicates given as leaves.

## 1. What the stages mean in a topos

Inside Ω put X₀ = 2, the decidable propositions. Let X_{α+1} be
the image of X_α^ℕ → Ω under existential quantification, and at
limits take the union of the earlier subobjects. These stages are
increasing by constant sequences. This is also the extensional
hierarchy with constants, embeddings and joins from earlier levels.
Indeed classifying truth embeds each level in Ω by extensionality.
At a successor, all earlier heads factor through joins from the
immediate predecessor, and at a limit every head already occurs at
some earlier stage, locally. This identifies the images by induction.
Constant ordinals have the required internal induction by external
induction on the summands, also with parameters. Finite conjunction
and disjunction add nothing at these levels. Locally present two
joins and distribute a binary meet over them, enumerating pairs.
At limits take a common earlier level for the two arguments locally.

We construct the example using a space on which the only difficult
point is ∞. A cover can reduce the symmetry required of a presentation
near ∞. One such reduction must serve the entire tuple in that
presentation. Further reductions for the individual classes in the
tuple are allowed when testing their membership at the preceding level.

## 2. A site and a local test

Let S be an infinite discrete set with an action of a topological
group G having a basis of open subgroups at the identity. Point
stabilizers are required to be open. Let Z = S ∪ {∞} be the one-point
compactification, so neighbourhoods of ∞ have finite complement.
The group fixes ∞. Use the following small site. The same definition
works for any space Z acted on by homeomorphisms, as used in §6.

* Objects are pairs (V,H) of an open subgroup H of G and an H-invariant
  open V of Z.
* A map (W,K) → (V,H) is represented by g in G with gW ⊆ V and
  gKg⁻¹ ⊆ H, modulo left multiplication by H. Compose by multiplication.
* A family covers when the H-translates of its images gW cover V.

These rules are well-defined by invariance. Covers compose. To refine
a cover along a map represented by f, intersect its domain with all
f⁻¹hgW for h in H and use the intersection of its subgroup with
f⁻¹hgKg⁻¹h⁻¹f on each piece. This gives the base-change axiom.
In particular (Z,G) is terminal. A map with image V obtained just by
shrinking H to an open subgroup covers (V,H).

A section of Ω at (V,H) is precisely an H-invariant open A ⊆ V.
Indeed a closed sieve gives the union of the H-translates of its
images. Every map landing in that union is covered by maps factoring
through the sieve by the intersection construction above, so belongs
to it. Conversely the maps landing in any such A form a closed sieve.
Restriction along g takes inverse image. Unions of invariant opens
therefore compute arbitrary external joins, and complementation in
the open-set lattice exists exactly for clopens. The natural numbers
object is the coproduct of the copies of 1. Thus sections of a
countable power are sequences of sections and countable existential
quantification takes their union.

Sheaves of sets on this site form a Grothendieck topos. To recall why
the initiality assumption applies, present each slice on a small site.
Use a sort per probe for each carrier, with restrictions and unique
gluing of matching families. Dependent sorts use total objects and
projections. A fixed-index tuple over a probe is a compatible family
over all generalized elements of the index there, a small limit.
Domains, operations and their equations then give a small limit
sketch, whose models are locally presentable and have an initial
object. For stability, dependent product along a change of base sends
models of the pulled-back signature to models by pointwise operations
on families. Fixed parameters are pulled back for each evaluation,
and equations and domain constraints hold pointwise. Currying gives
the right adjoint on models, so pullback preserves initiality.

For the small-limit-sketch theorem see Adámek and Rosický, *Locally
Presentable and Accessible Categories*, chapter 3, Theorem 3.36;
for limit sketches, Corollary 1.52
(<https://www.cambridge.org/core/books/abs/locally-presentable-and-accessible-categories/algebraic-categories/433ABE7FF2240F903A1F052022E3477C>).

At (V,H) containing ∞ there is the following exact test for A.

* At rank 0, A is clopen.
* At rank α+1, on **some** smaller neighbourhood W of ∞ with
  **some** open subgroup K ⊆ H preserving W, write A ∩ W as a
  countable union of K-invariant opens of rank at most α on (W,K).
* At a limit, after the same kind of restriction, A belongs to a
  single earlier stage.

Here “rank at most α” means membership in X_α. Necessity follows by
choosing a member of a witnessing cover over ∞ and translating its
domain and subgroup into the target. For sufficiency cover the rest
by isolated singletons with their open stabilizers intersected with H.
On them every open is decidable. If V omits ∞ the same singleton
argument suffices throughout. In particular these tests allow
arbitrary local witnesses, including a locally varying stage index.

Two consequences will be used for an infinite block B ⊆ S on which
there is an independent action of a group L.

1. **Restriction.** If L → H is a continuous action homomorphism
   preserving B, rank on (V,H) bounds rank after intersecting with
   B ∪ {∞} and using L. Use induction in the test, taking inverse
   images of the witness subgroups in L. A cofinite neighbourhood
   stays cofinite in the block.
2. **Extension.** Suppose H preserves B and acts on B through a
   continuous homomorphism H → L. For an L-invariant open A ⊆ B
   excluding ∞, its rank on the compactified block bounds its
   rank as the same subset of (Z,H). At rank zero A is finite.
   At a successor use the inverse image of the witness subgroup
   and enlarge the witness neighbourhood by all points outside B.
   Each member of the union excludes ∞, so extend it by the same
   induction. At a limit use the earlier rank on that neighbourhood.
   This argument applies equally on a cofinite neighbourhood with
   the corresponding restricted block.

## 3. Transitive blocks of prescribed rank

For each nonzero countable successor ordinal ρ construct a countably
infinite set S_ρ and a transitive group G_ρ as above such that the
open S_ρ in its compactification has **least rank ρ** at the terminal
probe. For ρ = 1 take the full permutation group with discrete topology.
The open is not clopen. On passing to the trivial subgroup it is a
countable union of clopen singletons.

Suppose ρ = β+1 with β > 0. Choose a sequence of nonzero successor
ordinals δᵢ ≤ β. If β is a successor use δᵢ = β throughout.
If β is a limit use a strictly increasing sequence cofinal in β.
Take disjoint blocks Bᵢ, copies of S_{δᵢ}, with groups Lᵢ = G_{δᵢ}.
On their disjoint union S_ρ take the product P = ∏ᵢ Lᵢ acting
independently, with the product topology. We need a transitive group
in which P is open.

**Group detail.** Adjoin all finitely supported permutations of S_ρ
to P inside its permutation group, and use the neighbourhood basis
at the identity given by the open subgroups of P. This is a group
topology. For a finite permutation σ and an open subgroup U of P,
the open subgroup of U fixing the support of σ pointwise commutes
with σ. Its conjugate is contained in U. Conjugation by P itself
is continuous, so the basis works for every word in the generators.
The subgroup basis gives continuity of multiplication and inversion
at the identity and hence everywhere by translation and conjugation.
Point stabilizers are open, P has its given topology, and the resulting
G_ρ is transitive by the transpositions. The product action is faithful
since the groups at earlier steps act faithfully.

**Upper bound.** Pass to the open subgroup P. By extension along
the projections, Bᵢ has rank at most δᵢ, hence at most β. Their
union is S_ρ, giving rank at most β+1.

**Lower bound.** Any open subgroup K of G_ρ contains the whole
factor Lᵢ acting independently for all but finitely many i. Indeed
K ∩ P contains a basic product neighbourhood. Any neighbourhood W
of ∞ contains every point of all but finitely many blocks. Both facts
remain true after any finite number of further restrictions.

If β is a successor γ+1 and S_ρ had rank at most β, the local test
would give a union of K-invariant opens of rank at most γ on such
a W. Take an untouched block Bᵢ. Some member meets it and hence,
by transitivity of Lᵢ, contains it all. That member excludes ∞.
Restriction along Lᵢ → K would give the punctured block rank at most
γ, contrary to its prescribed rank β.

If β is a limit, membership at β would give a single earlier rank
γ < β locally. Take an untouched block with δᵢ > γ and restrict
to it, again a contradiction. This proves the induction.

## 4. One model, and the failure of (B)

Take the disjoint union S of one block S_ρ for every nonzero
countable successor ordinal and take the product G of their groups.
Compactify **once**, with a single common ∞. By extension and
restriction every block is an invariant open of exactly its prescribed
rank. Thus no countable stage is stationary.

For (B) take the increasing sequence Aₙ of unions of the first n
positive finite-rank blocks. Each belongs to Xₙ by extension and
finite joins, so it gives a global sequence in the union of the
finite stages. Suppose a cover provided a common finite rank.
Refine to make that natural number constant on a piece containing
∞, say m. On this piece all but finitely many whole blocks and
their full factor groups are untouched. Restrict Aₙ to one such
finite-rank block of rank n > m. This gives rank ≤ m for that
punctured block, a contradiction. The same argument works for the
union of the Aₙ itself. It has rank exactly ω+1, by presenting it
as their union at the next stage. Any internal least upper bound
would have to agree with that union. At every isolated point the
bound is determined, and at ∞ it cannot be true, since an open
containing ∞ contains cofinitely many points while infinitely many
isolated points are outside the union. Even on a neighbourhood of ∞
these arguments still apply. Using a cofinal sequence of successor
ranks gives the same failure at every nonzero countable limit ordinal.

Finally X_{ω₁} is stationary. On any probe each section in this
union belongs to a single countable stage on the **whole probe**.
Indeed choose a local bound near ∞ if present. Elsewhere the rank
is zero, and membership at the chosen bound is local. A sequence
of sections therefore has a common countable bound by taking the
supremum of countably many countable ordinals externally. Its union
is in the next countable stage. This proves stationarity and (B)
for I = ω₁ in this model.

At every successor step from X_α to X_{α+1}, the quotient map
X_α^ℕ → X_{α+1} is epi by definition. Its countable power is **not**
epi for any countable α. Otherwise every sequence at α+1 would
locally lift to a double sequence at α. Flattening by ℕ × ℕ ≅ ℕ
would put all of X_{α+2} in X_{α+1}, contradicting the block of rank
α+2. The obstruction to simultaneous lifting thus recurs at every
countable stage in one model, even though the final truth algebra
exists there.

## 5. Lifting real names does not imply lifting truth names

There is a further distinction in this very model. For the quotient
p of fast rational streams by equality of limits, p^ℕ **is** epi.
For the quotient q of binary streams by equivalence of having a 1,
q^ℕ is not, by §4 at α = 0.

Indeed, at (V,H), sections of a discrete constant object are locally
constant H-invariant functions. This follows by decomposing a section
into its summand opens, or gluing constants on an invariant partition.
Fast rational names with errors 2⁻ⁿ therefore have continuous
H-invariant real limits. Equality of limits is exactly the family of
pointwise rational tests |rₙ − sₙ| ≤ 2 · 2⁻ⁿ. The limits descend along
covers. Explicitly translate the local functions to the translates
of the image opens. On each overlap the two translated functions
agree, since the overlap equipped with the intersection of the
translated subgroups maps to both domains over the target. The
glued function is continuous and H-invariant. This identifies quotient
sections with a subcollection of these functions.

Every such function f has a name on the probe itself. If ∞ is absent,
round pointwise by a fixed rational grid. Otherwise for each n choose
a rational within 2⁻ⁿ⁻¹ of f(∞) and use it wherever the distance
to f(∞) is less than 2⁻ⁿ⁻¹. This is an invariant cofinite clopen.
On the remaining finite set round by the same grid rule, with mesh
at most 2⁻ⁿ. These invariant locally constant approximants have the
required errors. They work for every term of a sequence on the
same probe. Thus p is sectionwise surjective even on countable powers.

Together with the binary selection argument in the companion on
precision this proves a strict implication between the two lifting
principles. It also distinguishes the lengths for the two operations.
Continuous invariant real functions are already closed under limits
with a prescribed Cauchy rate by uniform convergence. The truth
hierarchy on the same site takes ω₁ stages.

## 6. No fixed external ordinal suffices

The restriction to countable ranks in §3 comes from using just one
nonisolated point. Here is a variant with many such points. Given
**any** ordinal θ, one can realize a strict step X_θ ⊊ X_{θ+1}
on a small site. In particular it is insufficient to take a fixed
ordinal of large regular cofinality across all models.

We use the same site of pairs for general spaces with group actions.
The proof computing Ω in §2 did not use the special space. It needs
a basis of open subgroups, an action by homeomorphisms, and open
stabilizers at isolated points. The local
successor or limit test now has to hold around **each** point. The
test is necessary by choosing a member above that point and sufficient
by combining the neighbourhoods into a covering family. The following
rules for a clopen component C will suffice.

* Suppose an open subgroup H preserves C. On C, changing the acting
  group along a continuous homomorphism L → H can only lower rank.
  Indeed pull back each local witness subgroup by the homomorphism,
  keeping its neighbourhood, and induct on rank. Rank zero uses
  clopenness only. This applies on invariant open subsets as well.
* In particular if H acts on C via a projection H → L with a
  continuous section acting as L on C, ranks on C are the same
  for the two groups. To pass from the ambient site to the action
  on C, first restrict to (C,H). All neighbourhoods inside C with
  subgroups of H are available because H is open. Conversely a rank
  bound on C for an open there extends to the same subset on the
  whole probe for H by using the empty subset on the clopen
  complement. These assertions follow from locality.
* In the lower bound below the independent factor need only be
  contained in the witnessing subgroup K. One first intersects K
  with the open product subgroup, to ensure preservation of every
  component, then uses the factor inclusion. The individual factor
  itself need not be open.

Construct by recursion on nonzero successors ρ ≤ θ+1 a Hausdorff
space Z_ρ whose open D_ρ of **all isolated points** has least rank
ρ. Its group G_ρ acts transitively on D_ρ, and each isolated point
has open stabilizer. Start at 1 with the compactified discrete
sequence of §3.

For ρ = β+1 with β > 0 form countably many layers Yₙ. If β is
a successor, each layer is a copy of Z_β. If β is a limit, each
layer is the topological disjoint sum of one copy of Z_δ for
**every** nonzero successor δ < β. Call the copies the components.
Take the disjoint sum of all layers and add one point ∞ with basic
neighbourhoods consisting of ∞ and all but finitely many whole
layers. Layers and components are clopen. The space is Hausdorff,
and its isolated points are exactly the isolated points in the
components.

Use the product P of the independent component groups, open in
the group generated with all finite permutations of the isolated
points. The group argument of §3 applies verbatim. Such permutations
are homeomorphisms since isolated singletons are clopen. The product
acts by homeomorphisms since it preserves every layer. Thus the
required transitivity and open stabilizers hold. Only set-indexed
sums, products and groups occur up to the chosen θ.

On passing to P the isolated part of each layer has rank at most
β. For successor β this is extension from its component. At a limit
use the cover by the components within the layer, each of earlier
rank, and the complement of the layer where the predicate is false.
There is **no common earlier bound** required by this cover.
Taking the countable union of the layers' isolated parts gives
the upper bound β+1.

Suppose the rank were at most β. Use the local test at ∞, reducing
the witnessing group further by intersection with P. The witness
neighbourhood contains all but finitely many layers and its subgroup
contains the full independent factors of all but finitely many
components. Thus it contains whole layers with every factor untouched.

* If β = γ+1, the local presentation is a countable union of opens
  of rank at most γ. A member meeting an isolated point of an untouched
  layer contains **all** its isolated points by transitivity and no
  other point there since the union excludes them. Restriction to
  that component gives rank at most γ, contrary to induction.
* If β is a limit, the local presentation has one earlier bound
  γ < β. In an untouched layer take a component of successor rank
  δ with γ < δ < β. Restriction gives the same contradiction.

This proves strictness. At any nonzero limit β the example for β+1
also directly refutes (B) for the constant index β. On the probe
with subgroup P take the sequence of the layers' isolated parts.
Each is in X_β, and their union has rank β+1 even on this probe,
since passing to P covers the terminal probe. A local common earlier
bound would put the union at a successor below β.

Finally any fixed external well-founded set of levels has an ordinal
rank function. With these levels interpreted as constants, the
values at a level of rank ξ lie in X_ξ by induction on the heads.
Indeed a predecessor of rank η contributes at most rank η+1, and
the inclusion is local. Choose θ bounding the ranks of the set.
Here the values at a level i are the joins of sequences of values
at levels below i, and ⊥ and ⊤.
If the union of the levels contained the constants and were closed
under countable existential joins, induction would put **every**
X_α in this union. The model just constructed contradicts this at
θ+1. This rules out a uniform external indexing set. A model-dependent
internal well-founded object is a different quantifier, and the
argument puts no upper bound on such objects.

## 7. Even the internal W-type of countably branching trees fails

There is a stronger obstruction to the proposed use of tree stages.
Let T be the internal W-type with a leaf and a node with ℕ children.
Order it by strict finite descent, so every sequence of trees has
a strict upper bound, its node. Let X_t be the extensional stages on
this order, starting with the two constants, and U their union in Ω.
Use the model of §6 with ρ = ω₁+2. Then **both** maps

    (Σ_{t:T} X_t)^ℕ → U^ℕ,          Σ_{t:T} X_t^ℕ → U^ℕ

fail to be covers. The first is literally a countable power of a
quotient. The second asks for a common tree stage. In this case
the two cover tests are equivalent, by taking a node in one direction
and repeating the common index in the other. U itself misses a
countable existential join of its members.

**Constant tree indices.** Every external well-founded countably
branching tree gives a constant section of T by external recursion.
For such a tree t of ordinary rank ξ the stage X_t is contained
in X_ξ of §1. Induct on the tree. A strict descendant of t is
locally an ordinary descendant, since a witnessing finite address
is locally constant. Its rank η satisfies η+1 ≤ ξ, so every head
in the definition of X_t belongs to X_ξ. The assertion is local,
as required for the image defining that level. Every ordinary tree
has countable rank by induction, since it has only countably many
children. Conversely for each countable ξ one can choose an ordinary
tree b_ξ with X_ξ ⊆ X_{b_ξ}. Use a leaf for zero, a node repeating
the preceding tree at a successor, and a node on trees for a cofinal
sequence at a nonzero limit. At a limit only membership locally in
one earlier stage is needed.

**Rigidity of a tree on a whole component.** Suppose a probe has a
dense set of isolated points on which its group acts transitively.
Then every section t of T there is an ordinary constant tree. For
each finite address, test for a node at that address, returning false
past a leaf. These Boolean tests jointly determine a tree, by induction
comparing roots and then all the child tests. Each test on the probe
is an invariant clopen, hence constant by transitivity and density.
The resulting ordinary pattern has no infinite branch. An external
branch would give a constant internal sequence of child indices
passing all the finite tests, impossible by W-induction. The probe
is nonempty and hence not covered by the empty family. Thus the
pattern is an ordinary well-founded tree. Its constant section has
the same tests, giving the claim. This proof does not require a stalk
to preserve countable products.

**Individual values.** At the outer root pass to the open product
subgroup P of the copies Cₙ of Z_{ω₁+1}. Work over this probe.
Let Aₙ be the isolated part of Cₙ, empty elsewhere. Each Aₙ belongs
to U. To see this, work separately on the clopen Cₙ and its complement.
On Cₙ pass to the open product subgroup in its own construction,
shrinking just this one outer factor. Inside Cₙ are countably many
layers, each consisting of clopen components of all nonzero countable
successor ranks δ. For each layer j construct a tree tⱼ by gluing
the b_δ on its components and the leaf off the layer. The clopen
pieces are invariant under the chosen subgroup and form a cover.
The isolated part of layer j, extended by false, lies in X_{tⱼ}
by §6 and the constant tree inclusion. The node with children tⱼ
therefore gives a stage containing Aₙ by its join operation. This
proves the required local membership. Density of the isolated points
in every component follows by induction in §6, including at ∞ since
each neighbourhood contains whole layers.

**No simultaneous lift.** A local common stage would give a probe
over the outer ∞ with a tree t bounding all Aₙ. As in §6 take its
neighbourhood and subgroup inside the outer product. For some n the
whole Cₙ and its full independent group are untouched. Restrict to
that clopen component, retaining the witnessing subgroup, which
preserves Cₙ and acts transitively on its isolated points. Rigidity
makes t an ordinary constant tree there. Thus the isolated part of
Cₙ has a countable rank bound. Restricting the action to its full
independent factor by §6 contradicts its rank ω₁+1.

Exactly the same restriction refutes membership of the union of
the Aₙ in U. One may also use increasing finite unions instead of
the Aₙ. Membership of each finite union follows by finitely many
local witnesses and a node, and the n-th partial union containing
Cₙ's isolated part has exactly that part on Cₙ.

The example explains why an internal upper bound operation on
**indices** is insufficient. Here that operation exists by the very
definition of T, while the quotient forgetting an index cannot be
lifted on sequences. It remains possible to use indices with other
arities or other structure.
