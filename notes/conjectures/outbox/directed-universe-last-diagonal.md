# Unrestricted negative admission breaks numeral canonicity

[S139](directed-universe.md). A paper argument using the old
[given-family classifier](../../directed-classifier.md) and the
[image comparison](directed-universe-mere-closure.md#the-comparison).
This strengthens the [closed obstruction to gluing](directed-universe-last-closed.md).
The conclusion concerns actual observations, independently of how
one tries to prove canonicity.

**Claim.** Suppose one can declare fibrewise mere membership for
every closed coalgebra with the [negative guard](directed-universe-coinduction.md#3-a-local-test-that-needs-no-given-family).
Allow sources to use the preceding declarations, including the
family being tested. Then for any closed proposition P one can
pass from a closed proof of ¬¬P to a closed proof of P, allowing
further instances. This is an admissible inference on proofs,
without an assertion of a single open double-negation eliminator. With raw
presentations there is a specific closed natural number that cannot
be identified with any numeral. Forcing univalent labels does not
save effective canonicity either.

Only two facts about the observation test are used.

* Every proposition passes, uniformly in families.
* If a set becomes contractible over P and ¬¬P holds, it passes.

For the row test the first assertion follows from the ℕ clause.
No injection of ℕ into a subterminal row exists, by evaluating
at 0 and 1. This also proves the second assertion over P. A bad
witness for the set would therefore give ¬P, contradicting ¬¬P.
These are maps to the empty groupoid using the [relative formula](directed-universe-row-guard.md).
The same proof works with the extra non-fitting clause.

## 1. Two uses of closed coinduction

Write F over K for the generator. By completion obtain D over C
with univalence. Coding always includes the decoding comparison.

1. A closed family of propositions over any groupoid has a map
   to the set Ω of proposition codes in C, with the decoding law.
   Adjoin a terminal state. Every hom at a pair in a proposition
   is terminal, so take that state as successor. The comparison
   exists over all pairs by subterminality. Restrict the resulting
   image inverse to the original base and use the comparison
   theorem. This includes a code for 1. The locus Ω uses the
   groupoid condition and inverse data for the diagonal of the
   decoding. It is a set because paths are equivalences of
   propositions, a proposition, and the extra data are properties.
2. A closed set W contractible over P with a closed proof of ¬¬P
   has a completed code. Use the state W, all its identity spaces
   indexed by W × W, and the terminal state. At W take the
   corresponding identity space. At either other kind of state
   take the terminal state. These are maps and laws over groupoids
   by the diagonal of W and the groupoid hom calculation. There
   is no decision of equality on W. All observations pass by
   the two tests above.

These are finite declarations. In particular (1) can be used on
a newly formed family after (2). Only mere successors are needed,
and chosen successors are available. There is no open quotation.

## 2. A diagonal with a set carrier

Adapt the [groupoid diagonal](directed-universe-raw.md#2-a-proposition-detected-by-smallness)
to a set so that all successors in (2) pass. Simply assuming
injectivity of a truncated constructor would be wrong.

Let A be the groupoid of completed codes for sets E_a with inverse
data for P × E_a → P. First restrict to the locus where
Core of the decoding maps equivalently to the decoding, then
impose the relative set test by the iterated diagonal and the
contraction test by the inverse locus. Core commutes with groupoid
base change. Thus the resulting E is a groupoid over A. Over P
the groupoid A is contractible. The point code is a centre and
the specified equivalences to the point give paths by univalence,
with the additional data properties. For a set X write

    B(X) = Σ(a in A) Fun(E_a,X).

This can be a groupoid with nontrivial paths. It is the covariant
expression obtained by taking Core of the last structure with
legs V → A and V ×_A E → X. The carrier occurs only in a target
and Core is covariant. The action is postcomposition by (nat),
comparing at the identity by (nat-β). Use the first signature

    X a groupoid and a set,
    node : B(X) → X,
    c : P → X,   k : pr_P followed by c ≡ pr_X on P × X.

The set requirement is the first-carrier diagonal datum of
[sheet §9](../../../spec/kernel-summary.md). The source uses a
fixed extension by E. Call the first carrier W and its node N.
Over P it is contractible by c,k. The c,k comparisons on maps
of these algebras are contractible because their sources are over
P and the target is contractible there. Maps of sets preserve the
property data. Thus only the node comparison needs constructing.

Use (2) to obtain a label a₀ in A and an equivalence e : E_{a₀} ≃ W.
Set n = N(a₀,e). Form the **closed family** of propositions over
B(W) by evaluation, pullback at n and relative image

    Q(a,f) = ∥ Σ(u in E_a) f(u) = n ∥.

Use (1) to classify it by χ : B(W) → Ω. Over P it is true, since
every E_a and W is contractible there. Let Ω' be the set of
proposition codes T equipped with a map P → T. Its extra fibres
are propositions. It is contractible over P by univalence and the
true code. Currying the preceding truth over P lifts χ to χ' with
values in Ω'.

**The only separation needed.** Give W × Ω' a node by

    b ↦ (N(B(pr₁)b), χ'(B(pr₁)b)).

This is a set contractible over P, so the other entries exist.
Projection to W preserves the node. The first lift from W therefore
has first projection identified with the identity by uniqueness.
Its second projection g satisfies

    g N ≡ χ'

by the node comparison and postcomposition in B. In particular
identifying two outputs of N identifies the corresponding Q's.
We never infer equality of the branch labels or functions.

Form the subobject j : J → W with fibre at w the proposition
(w = n) → P. It is a set contractible over P. To lift the node,
take b = (a,f) in B(J) and suppose N(a,j f) = n, with j f denoting
postcomposition. By the preceding comparison Q(a,j f) agrees
with Q(a₀,e), which holds since e is invertible. An actual preimage
of n under j f gives P by the second projection of its value in J
applied to the identifying path. Eliminate the mere preimage into
P. This gives the required function to P. In map terms pull back
to the space of comparisons with n, use the transported image there,
factor through P by monicity and transpose. This constructs a map
on the whole of B(J) without abstracting an arbitrary term on points.

Now j is a morphism. The first lift W → J followed by j agrees
with the identity. Evaluate at n and use the second projection to
obtain P. The signature for W did not refer to its later code or
to χ. The base B(W) and the family Q are closed after n has been
formed. The later χ only enters a target algebra for the already
formed W. In fact no independent old universe closure axiom was used.

## 3. A specific bad numeral

Let R be the groupoid of raw representations of 1, including the
equivalence to 1. Let Q be the proposition that its diagonal
R → R × R is invertible. Put

    P = Q ⊔ (Q → 0).

This is a proposition by disjoint stable coproducts and the empty
mixed products. There is an old proof of ¬¬P. A map out of P to 0
restricts to a negation of Q, which can be put into its second
summand and fed to that same map. Apply §2. Map the resulting
point of P to ℕ by 0 on the left and 1 on the right.

Use the same least full universe in two models. In one take the
univalent core for the raw presentation. In the other multiply the
labels by a discrete pair and pull back the decoding. Both meet
the same guard, contain the seed and support all the required
image declarations. If a chosen successor is requested on raw
labels, use a fixed output tag. In the first model R is contractible.
In the second it is a discrete pair up to equivalence. Hence the
term denotes 0 and 1 respectively. A comparison to a numeral would
hold in both models, an impossibility. This persists under further
legal image declarations since both models extend. Fresh generations
require the usual ambient room. This example concerns raw support.
A rule forcing uniqueness on the original labels excludes the
second model.

## 4. If the labels must be univalent

There is still a computability obstruction. Take a fixed finite
presentation of a group with undecidable word problem (the
Novikov–Boone theorem). Its set of elements is the first set
algebra with the group operations, laws, generators and finitely
many relators. The binary operation can use the cartesian product
as its source. For two input words take Q to be the equality
proposition of their values. In the full model Q is true exactly
when the words are equal in the presented group, by initiality
in sets. The construction with P = Q ⊔ ¬Q gives a closed natural
number uniformly in the two words.

If every such term admitted a comparison to a numeral, enumerate
finite derivations, including allowed finite continuations of the
declaration list, until one such comparison is found. By full-model
soundness the answer decides equality of the words, a contradiction.
This second proof needs recursively enumerable rules and soundness
for the indicated presentations. It needs no effective canonicity
algorithm.

The contradiction is to canonicity. Classical models still exist.
[Positive certificates](directed-universe-positive-last.md) block
step (2). Over P one can bound the components of W, but ¬¬P gives
no positive bound in the empty context. A negative assertion only
about the generated family's own members does not supply (2)
either. This is why the direction of the test in [first on arities](directed-universe-first-arities.md#3-separating-minimality-from-admission)
matters.

## 5. Why taking the last structure in an ambient universe is safe

One can use [the ordinary graph construction](directed-universe-relative-last.md#1-a-general-last-predicate)
on an ambient completed S with the negative row guard instead of
the positive test. Call the resulting subobject R → S. Among
**already S-classified** coalgebras it admits every guarded source.
This does not give the contradiction above. The diagonal set uses
the entire family on R as a coefficient. There is no S-code for
that coefficient in the construction.

More sharply, adding just **S-membership of the label groupoid R**
would block effective numeral canonicity under the following
hypotheses. Take S to have the literal closure instances, and
assume the added membership can be used in later such instances.
The family on R has S-small fibres tautologically, so the total
instance makes its entire decoding S-small too. This family is
univalent since R → S is monic. Use it directly for D over C
in §2, without a further completion.

Take P from §4. It is S-small by the ordinary constructions of the
presented group, the equality fibre, implication to 0 and coproduct.
The point has an R-code by the terminal coalgebra with one state.
The locus A and its family E in §2 now have S-small coefficients
throughout. Explicitly the groupoid test, relative diagonal,
contraction over P and their inverse loci are built from R, its
decoding, P and finite limits and relative function objects on
these data. Thus the first signature for W has S-small coefficients.
Obtain its S-code by literal closure. The three kinds of states
in §1(2) then have an S-classification by the diagonal and
constant families, with the comparisons in the ambient hom graph.
Their negative guards give the lift to R. Finally the family Q
of §2 has S-small fibres uniformly by the pullback and image
presentations with E_a and W as coefficients. Its classification
lifts to R by §1(1) with the same ambient proviso. These are
exactly the two uses required in the diagonal. This proves the
claim by §4.

This applies even if the full classical interpretation happens
to have a proper smaller inaccessible and hence regards R as
small. Syntactic resizing of this particular negative locus has
a computational cost. There is no such deduction here for the
positive mixed signature, nor any objection to placing R in a
*further* generation.
