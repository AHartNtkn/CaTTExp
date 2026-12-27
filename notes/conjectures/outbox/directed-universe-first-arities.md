# First on arities, last on categories

[S139](directed-universe.md). This gives a positive construction of
the bound, a converse for the [certified last rule](directed-universe-positive-last.md),
and a way to retain the least full interpretation without requiring
coinduction from a negative hypothesis. The last point is relevant to
the [gluing obstruction](directed-universe-last-gluing.md).

## 1. The two orders

Work first with replete classes in full classical spaces in a larger
ambient size, with choice. Use the presentation hypotheses of the
[size calculation](directed-universe-coinduction.md#2-the-observation-and-the-seed).
Assume the fixed presentation data fit below every candidate, or
include their sizes as further seed tests throughout. Call the set B(X) = π₀ Core(X) an arity here. Order classes by
inclusion. For a class E of categories and a class D of sets put

    O(E) = { B(X_w) | X in E, w a finite path of hom observations }
    R(D) = ν S. { X | B(X) in D and every Hom_X(x,y) in S }.

Close under equivalence throughout. Include the empty path. Then

    O(E) ⊆ D    iff    E ⊆ R(D).

This is the [finite-path calculation](directed-universe-last-review.md)
itself. If D contains 0 and 1 then O(R(D)) = D. Indeed a discrete
member of D has only empty and terminal homs. Thus R embeds the order
of such arity classes, and R O is a closure operator on all classes of categories by the
adjunction. In particular one
can recover the size parameter from the answer. An analogous adjunction
works for any observation with positions and successors. Equality
on the arity side requires enough objects realizing the observations.

Take the **first** arity class D_A containing ℕ and O({A}), closed
under subsets up to injection, Boolean powers and arbitrary disjoint
sums indexed by members with values in the class. These are monotone
inference rules on supports. For instance at a sum node the indices
are the elements of its specified domain, and the recursive premises
are membership of the domain and each summand. The least class is the
intersection of the closed classes. Equivalently take well-founded
derivations in the larger size, using choice to assemble the subtrees.
No category universe or set universe is supplied as a coefficient.

If there is a smaller adequate inaccessible, D_A is contained in
the sets below it by induction. Let λ be the least absent cardinal.
Downward closure identifies D_A with the sets of size below λ.
Boolean powers give strong limit. A cofinal sequence indexed below λ
would have a disjoint sum of size at least λ, giving regularity.
The ℕ premise makes λ uncountable. The seed observations and size
detection give smallness of A at λ. Thus λ is exactly the first
adequate inaccessible. If there is no such smaller bound, the same
argument rules out any missing ambient cardinal. The first class
then lacks a small family of representatives.

Consequently

    R(D_A) = the original last solution at A.

In the bounded case both stages have small presentations. In
particular the first result can be represented by the core of the
sets below λ with tautological family. First here is in the order
of supports, or equivalently among univalent subfamilies with
inclusions over their values. Initiality among arbitrary raw
presentations with chosen witnesses would assert much more. A
duplicate label already changes the space of lifts.

This separates two design questions. Induction generates just the
arities. Coinduction generates all the categories allowed by those
arities. The [local row test](directed-universe-coinduction.md#3-a-local-test-that-needs-no-given-family)
gives the same extension with a single last signature if that is
preferred. The mixed account does not search for an inaccessible
inside every object and makes the new size assumption explicit.

## 2. What the positive rules force in full models

Take an arbitrary ambient-small family F over K validating the
positive rules **with all semantic instances**. Generic witnesses
range over full spaces of sections. In particular a fibrewise
true proposition has a section. No hypothesis that F is already
full or univalent is needed. This is stronger than asking that
one fixed closed telescope have an interpretation.

**Theorem.** Its support consists of exactly the objects below some
adequate inaccessible κ. Conversely any presentation of such a
support validates the rules.

Here is the necessity argument. Let κ be the first discrete cardinal
missing from the support. It exists since K and the total are ambient
small. The [derived literal instances](directed-universe-positive-last.md#2-why-this-generates-the-seed-and-literal-closure)
give ℕ, 2, subsets by fibres of characteristic maps, function objects
and small disjoint sums. For the latter use a discrete supported base
and arbitrary supported summands. Their relative membership is an
image proposition, so the generic external slot is available over
the base. Equivalently apply the total clause to the map of sets.
Thus no discrete member has size at least κ, and the preceding
regular strong limit calculation applies.

At any member the component set and the homs at any two points are
again supported, by the ordinary signatures. Iterating on finite
paths proves that every member is κ-small. In particular A is.
Conversely take any κ-small X and form the family on the space
of finite paths from X with its endpoint values. Each component
set is represented since its cardinal is below κ. These membership
proofs are uniform by the image proposition on the path space.
For Again extend a path by the supplied pair. This uses no
membership of X or any of its homs. The conclusion at the empty
path represents X. This is the interesting direction of the last
rule. Sufficiency is the [positive bound argument](directed-universe-positive-last.md#3-soundness-and-scope-of-the-last-property).

The proof gives a short recipe for recovering the exact terminal
coalgebra of §1 as soon as one can enforce minimality on the set
part. It does not put a family of paths into the old syntax.

## 3. Separating minimality from admission

One option is to append to the generating block just the old map

    (total over k of bad row witnesses for B(F_k) at seed A) → 0.

Use [the Boolean formula](directed-universe-row-guard.md#3-expansion-of-the-formula).
This is an **output** restriction. In §2 if κ exceeds the first
adequate λ, take a discrete member of size λ. Its predecessor rows
violate the restriction. Conversely the full family at λ satisfies
it. The bad map lifts to the comma by [emptiness](directed-universe-last-gluing.md#2-negative-assertions-lift-too-easily).
The positive proof is unchanged even where the syntactic proof of
this map occurs inside a later positive certificate. The old open-term
theorem takes it as one more fixed closed head. In the semantic
component of gluing one can still use any sufficiently generous
ladder. In the independent full-model consistency proof use least
adequate bounds successively, with room for the finite list of
seeds. Independent generations may use the same bound. This also
gives G0 empty in the enlarged syntax. At each saturation stage
interpret the new representatives by choosing a point from the
inhabited fibre of the already interpreted cover. Each finite
piece embeds in such an interpretation independently of readout.

Here is an alternative that more directly expresses **induction**
and avoids disks, sphere tests and Boolean relations on every B.
It also explains why the induction conclusion should be restricted.

For the one given family put B_k = B(F_k). Take two Boolean
predicates h,d on K. Write H and D for their true loci. Write

    fits(T) = ∥ Σ(j in D) Inj(T,B_j) ∥.

Use the following premises.

1. A merely occurs in F restricted to H. For each selected h-state
   and each pair of points in its decoding, the hom merely occurs
   in that same restricted family.
2. For every k in H, d(k) is true. Also ℕ fits, as do any fixed
   additional background tests of §1.
3. For every j in D the set of functions B_j → 2 fits. For every
   f : B_j → D the set Σ(a in B_j) B_{f(a)} fits.
4. For every k in K, if B_k fits then d(k) is true.

The conclusion is d(k) true for every k in K. In (3) the index
object D can be a groupoid. A map from a set may select arbitrary
points there in the full model. In (4) saturation is only on d.
Requiring h to contain every object with the same component size
would make it take arbitrarily large loop objects prematurely.

These are finite old constructions. Take the groupoid of h,d by
functions to 2, restrict by the four relative propositions, and
take its product with K. In (1) use the hom family over triples
as in the [positive construction](directed-universe-positive-last.md#2-why-this-generates-the-seed-and-literal-closure)
and take images *over the triples*. All other dependent functions,
injections and images use [the groupoid calculations](directed-universe-row-guard.md#1-the-slice-calculations).
In particular pulling B back to the total of (j,f,a) and composing
projections constructs the indicated sum. Append one old operation
on the resulting closed object of tests, namely a map from the locus
where d(k) is false to 0. This uniformly gives d(k) true. Indeed
the two fibres of a Boolean map decompose its domain by disjoint
stable coproducts, and the false summand maps to the strict initial
object. Conversely a uniform true comparison rules out that summand.
Thus this particular induction conclusion can be read positively
without double-negation elimination for arbitrary propositions.
Use of a Boolean-valued family rather than an arbitrary subobject
is deliberate.

**Verification.** In the full model the sets fitting into D form
an initial segment. If a set fits by injection into B_j then its
Boolean functions inject into the Boolean functions of B_j by
extension by false. To sum fitted sets over a fitted set, embed
the index set in B_j, choose rows bounding the summands and pad
the map off the image with j. The required sum injects into the
padded sum. These arguments use classical choice in the model.
Thus the first missing cardinal of the fitting segment is strongly
inaccessible. By (1) and (2) it bounds every finite observation of
A. If κ is least adequate, every B_k fits, and (4) proves the
conclusion. In the other direction suppose λ < κ is adequate.
Take h to select all λ-small decodings and d to select all B_k of
size below λ. These are invariant under equivalence and define
Boolean maps in the full model. Every set below λ fits by §2
using the discrete members. The four premises hold, while the
member decoding the discrete λ violates the conclusion. This
proves equivalence of the two restrictions **in the full models
of §2**. No internal translation between them is claimed.

This induction rule has the same simple gluing proof as the bad
map. It gives a usable induction comparison for supplied decidable
predicates on labels, natural under equivalences of labels. It
does not give induction into arbitrary types, leastness of raw
labels or a way to run corecursion with only negative evidence.
One may omit either minimality formulation when the user of the
theory only needs a bound. Do not add both.

## 4. How much already follows from closure?

There is a separate full-model check which is easy to miss.
In the usual complete Segal Θ-space presentation even the old
literal scheme, with **all** semantic instances, forces fullness.
Here are the extra presentation hypotheses and the argument.
This explains why proving conservativity for the actual syntax
would be a very different result.

Use a small ordinary category Θ of finite pasting shapes presenting
the model by an accessible reflective localization of space
presheaves. Assume the images of the representables are the ordinary
finite shapes of the sheet, and Θ fits below the bound. Assume
the model has the ordinary homotopy pushouts and coproducts of
the sheet. The upper bound in §2 used only literal instances.
For the reverse inclusion, the supported objects are closed under
arbitrary maps between them as **coefficients of a pushout**:
only the endpoint objects require membership. They are closed
under coproducts of fewer than κ members by taking the total on
a discrete member, as in §2. All the finite shapes are members.

These operations suffice to realize any simplicial diagram of
members. For detail, pass to the underlying semisimplicial diagram.
The inclusion of injectives, after taking opposites, is final.
At [n] the comma category is the opposite of the category of
nonempty strings in [n] with subsequence inclusions. Prepending
0 gives an endofunctor receiving maps from identity and constant
[0] at the string (0) before taking opposites, so its nerve is
contractible. At dimension m the semisimplicial realization attaches
the mth value tensored with the topological simplex along its
tensor with the boundary. These are copowers by spaces, obtained
by finite homotopy colimits since the simplex is contractible and
the boundary is a finite sphere (start with the empty boundary).
Indeed adjoining [m] to the lower degrees adds a source whose
outgoing nonidentity slice is the opposite poset of proper
nonempty faces. Its nerve gives that boundary. The
attachment uses the whole coherent restriction diagram. A countable
telescope of these stages is the homotopy coequalizer of identity
and shift on the sum of the stages. This formula follows by mapping
out, giving the homotopy equalizer of identity and backward shift
on a product of spaces, the limit of the tower. A homotopy
coequalizer uses a coproduct and a pushout along the fold map.
No closure under arbitrary colimits is being assumed here.

Finally take a κ-small simplicial presheaf presentation of X.
A concrete resolution uses in bidegree m,n the sum of representables
at θ₀ over strings

    θ₀ → ⋯ → θ_m,   a in X(θ_m)_n.

In the m-direction this is the ordinary bar resolution and in the
n-direction the simplex operators of X. Evaluated at θ, the
additional arrow θ → θ₀ gives a contraction of the augmentation
in the first direction by inserting the identity at θ. The second
realization recovers the value of X as a space. One can use a
strict simplicial presheaf model here, with small replacements in
the smaller size. Apply the colimit-preserving localization. Each
bidegree is a coproduct of fewer than κ supported shapes, so the
two realizations just proved put X in the support. This proves
the assertion under the stated presentation assumptions.

The argument uses arbitrary attaching maps and arbitrary families
in the full interpretation. A closed term giving only component
bounds need not present any of these resolutions with small
syntactic indexing sets. In particular this proof cannot simply
be run in the comma category with its syntactic projection fixed.
It neither licenses the open quotation rule nor eliminates the
certified last rule from syntax.
