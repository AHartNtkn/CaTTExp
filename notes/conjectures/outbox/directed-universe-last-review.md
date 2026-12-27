# How much does the last property determine?

Review of [the coinductive proposal](directed-universe-coinduction.md), §§1–6.
All mapping spaces below include the comparison cells. Work in classical
spaces, with choice, in a larger size than the ambient model. The guard
is proposition-valued. Assume each position space is ambient small and
the ambient size admits the countable sum of iterated position spaces.

## A probe for the whole fibre

Let S be the predicate that the guard holds at the end of every finite
path, including the empty path. Fix X satisfying S. Put

    W₀ = 1,   e₀(*) = X
    Wₙ₊₁ = Σ(w : Wₙ) P(eₙw),   eₙ₊₁(w,p) = d(eₙw,p).

The sum T_X of the Wₙ, decoded by eₙ, has the extension operation and
inherits the guards. For **any** chosen-successor coalgebra Z, evaluation
at the empty path gives

    Map_Coalg(T_X, Z) ≃ Z(X).

Indeed, a map on level n over the object space V is a section in
Mₙ = ∏(w : Wₙ) Z(eₙw). The structure of Z gives a function tₙ from
Mₙ to Mₙ₊₁. The mapping space consists of mₙ in Mₙ with paths
tₙ(mₙ) ≡ mₙ₊₁. This calculation uses the identification on decodings
in the successor comparison. Given any prefix, adding one term and
its path is contractible. The limit of the prefix tower is therefore
equivalent to M₀. No representative of a component of Wₙ is chosen.

Consequently a terminal family even among **small** carriers must be
the full subspace S of V. Its fibres over S are contractible by the
probe, and every coalgebra lies over S by iteration. For mere successors
the mapping space out of T_X is simply the product of all Mₙ. If
contractible, its factor M₀ is contractible by retract, using a point
of the product to fill the other factors. Conversely, S itself is
terminal when small, as in §1. Thus essential smallness of S is an
exact criterion in both versions. In particular a raw family with
repeated labels generally solves just the problem ordered by support.

For directed bases the same probes land in the core. This determines
the core of a terminal answer. Identifying the **directed** answer
still uses [classification on arbitrary bases](../../directed-classifier.md).
For example the core alone cannot classify the family over the walking
arrow with transport from the empty category to the point.

## Two first problems

For the actual hom signature, the first solution has exactly one
component, decoding the empty category. At the first step from false,
only objects without positions can enter, and the empty category passes
the guard. At every nonempty X, choosing x gives a successor Hom_X(x,x)
which is again nonempty by the identity. Thus the first step is fixed.
This argument needs no transfinite induction. It also explains why the
general first construction does little for this particular example.

A different first construction records finite evidence of rejection.
In the external slice form

    (D Z)(X) = (¬G(X)) ⊔ Σ(p : P(X)) Z(d(X,p)).

Its initial algebra is the sum over finite paths w of ¬G(X_w).
Splitting off the empty path gives the algebra operation. The sum by
length is the colimit of the initial chain, preserved by D since
dependent sums preserve colimits and adjoining a constant summand
preserves sequential colimits. Classically S(X) is the negation of
mere inhabitation of this algebra at X. Truncation matters when several
paths fail. The dual description does not supply a small first carrier.
For the guard of §3 with adequate bound κ, every ambient discrete
cardinal at least κ has a zero-length rejection. These cardinalities
are unbounded in the ambient universe.

The two calculations concern indexed endofunctors on spaces over V.
They provide neither a translation of arbitrary nested signatures
of [the sheet](../../../spec/kernel-summary.md)
nor the naturality rule for open terms.

## Which bound is needed?

For the general criterion of §6, a detection theorem stated only at
inaccessibles applies directly if there is a **strictly smaller**
inaccessible above the common observation bound and the presentation
data. Applying it at the ambient cutoff alone would say that each
object is ambient small, which does not bound the collection. An
alternative sufficient hypothesis is that the jointly bounded
observations give an essentially small collection of possible objects.

For the hom example with a supplied ambient set L, this alternative
holds even without a smaller inaccessible. Here is a direct argument
in the complete Segal Θ-space presentation. Call a collection bounded
if its full core is essentially ambient small.

1. Spaces with at most |L| components and all homotopy groups of size
   at most |L| are bounded. For example, take minimal Kan models.
   There is one vertex per component. For a fixed fillable boundary
   of dimension n ≥ 1, a chosen filler gives a path in the boundary
   mapping space to a constant boundary at some vertex x. Transport
   identifies the filler space with the n-fold loop space at x, so
   the relative homotopy classes of fillers are in bijection with πₙ.
   Minimality leaves at most one simplex per class. Counting finite
   boundaries by induction bounds the total number of simplices by
   max(ℵ₀, |L|). Such models have a small set of codes and ambient
   small mapping spaces.
2. Over bounded bases, spaces with fibres in a fixed bounded collection
   have bounded totals. For each representative base take all maps to
   the small core of possible fibres and unstraighten. This keeps
   every action on the fibres. The same reasoning bounds limits of
   diagrams of a fixed small shape with values in a bounded collection,
   using the **full subcategory** on representatives to allow all maps.
3. For accepted X all iterated hom cores satisfy step 1 by the loop
   calculation in §2. Induct on disk dimension simultaneously for
   all accepted X. The endpoint projection has base Core(X)² and
   fibres the preceding disk spaces of accepted homs, so step 2
   applies. Segal then bounds each shape. Take the small union of
   representatives over Θ and form the presheaf category on Θ with
   values in this small full subcategory of spaces. Its core is small,
   and restricting to the requisite local objects and guard preserves
   this bound.

For the seed guard the row calculation supplies the smaller threshold
itself, provided one exists. The cofinality argument uses choice to
select rows and tests **all** functions, including a cofinal selection
padded out to a whole row. At a singular strong limit the predecessor
rows pass powers and constant sums, so the unrestricted sum condition
cannot be replaced by those tests. If no adequate smaller inaccessible
exists, the probe calculation already rules out a small terminal
answer. The total space of states would need at least one component
per ambient cardinal.

Finally the proof of boundedness uses the nerve, its full faithfulness
and the disk fibre and Segal formulas. For the stronger claim of
closure under the old grammar one also needs the
[change-of-size argument](directed-universe-gluing.md#size-lemma-for-the-certificates)
for the displayed signatures. Neither that result nor preservation of
the negative row test under gluing follows from the probe calculation.
