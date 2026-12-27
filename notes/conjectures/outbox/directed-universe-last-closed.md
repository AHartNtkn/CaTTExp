# A closed negative instance at one generation

For [S139](directed-universe.md). The [three-state example](directed-universe-last-gluing.md#3-three-states-over-one)
uses an arbitrary competitor in the comma. Here the source is **a
closed expression of the old calculus over a single generating
family**. Its guard and successor have old proofs. The proposed
negative coinduction output for this source cannot be lifted by the
usual groupoid of triples, even with the syntactic side saturated.
This is a failure of that section construction. The argument here
does not infer failure of canonicity from failure to construct a
section.

## 1. The closed source

Fix the raw family F → K and its ordinary terminal-object image
instance. Write D → C for the [completion on the core](directed-universe-mere-closure.md#the-comparison)
and i for K → C. Thus F ≃ i*D, and we have a point c₀ classifying 1.
Use the [set reflection and slice operations](directed-universe-row-guard.md#1-the-slice-calculations)
to form

    u : C → B = τ₀ C,     b₀ = u(c₀),
    Z = Σ(b : B) ¬¬(b = b₀).

Negation is implication to the empty proposition. The projection
to B is monic, so Z is a set. In the full classical model Z is a
singleton.

In the old logic, for every z,z′ in Z one has ¬¬(z = z′).
Indeed equality of the underlying elements suffices by monicity,
and equality of each with b₀ implies their equality. Two double
negations combine under conjunction. Explicitly a refutation of
the conclusion would, given the first equality to b₀, refute the
second. This contradicts the second double negation and hence
refutes the first equality, contradicting the first double negation.
The construction takes place over Z × Z with its two projections.

Consequently no injection from ℕ into Z exists. Apply the preceding
assertion to the images of 0 and 1 and use reflection of equality
and 0 ≠ 1. Every row on Z embeds in Z. Thus the ℕ clause alone
refutes the [bad witness](directed-universe-row-guard.md#3-expansion-of-the-formula),
eliminating mere fitting into false. This proves the lower guard
for Z since τ₀ Core(Z) ≃ Z. No statement deciding equality in B
or removing a double negation has been used.

Take the state groupoid and values

    1 ⊔ (Z × Z) ⊔ 1,       Z,    (z = z′),    1.

On the middle summand use the diagonal family of Z. Each fibre is
a proposition, as is the last value, so the same ℕ argument gives
their guards. A pair at the first state goes to its own pair in
the middle summand. A pair in either other value goes to the last
state. These are uniform maps with the decoding comparisons, since
homs in a groupoid are paths and the path between two given points
of a proposition is contractible. In particular there is no case
split on equality of two elements of Z.

This is a closed coalgebra even for chosen successors. The proposed
[closed inclusion rule](directed-universe-coinduction.md#6-what-to-put-in-a-rule)
would give, by restriction to the first summand, mere representation
of Z in F. Only this consequence will be tested below.

## 2. Distinct components survive reflection

Write c and s for semantic and syntactic projections in the ordinary
comma over syntactic points G. A useful consequence of the relative
first property of u is that

    π₀(C_c) → π₀(B_c)

is injective. Put N = π₀(C_c) as a discrete semantic object. In the
relative first problem keep the prescribed syntactic B_s and unit,
take N × B_c on the semantic side and use projection followed by the
comparison of B. The groupoid and set tests hold componentwise by
the old gluing rows. The semantic unit pairs the component map with
u_c. The comparison is the original one. Firstness over the fixed
syntactic carrier gives a semantic map B_c → N after projection
whose composite with u_c is the component map up to identification.
This proves the assertion. It uses no preservation of τ₀ by G.
See also the [component test](directed-universe-positive-last.md#4-the-relative-gluing-argument).

## 3. The obstruction

Use the [raw saturation](directed-universe-raw.md#1-adjoin-witnesses-on-the-syntactic-side-only)
for the finite telescope, including terminal membership. Assume the
ordinary inductive gluing inputs. G0 is empty by independent consistency
of the enlarged syntax. For this example the full classical interpretation
provides that check, since the displayed Z is a singleton there and
any finite list of temporary points can be interpreted in order.

Fix the inaccessible κ used to lift F. The semantic labels are triples

    (k in GK_s,   L of size < κ,   v : L → (GF_s)_k).

In the enlarged syntax choose a point k decoding 1 from the temporary
representative for terminal membership. For every cardinal λ below κ
take a discrete L of cardinality λ and the map to the terminal target
at that same k. This is an available semantic point of the groupoid
of triples. We have not asked the section to interpret the temporary
name. Its use is confined to the syntactic comparison.

Apply i_c to these points. Different cardinals give different components
of C_c, since along a path in that groupoid the semantic family D_c
has equivalent fibres, and the lifted old comparison F ≃ i*D identifies
those fibres with the corresponding discrete sets. By §2 their images
in B_c are still distinct.

Every such image gives a glued point of B compared with the syntactic
u_s(i_s(k)). In the enlarged syntax i_s(k) and c₀ classify the same
terminal object and so are identified by univalence of D_s. Thus the
syntactic equality with b₀ holds. We claim the glued **double negation**
holds. Pull back the predicate to the glued point, using the old base
change of the relative implication. Let W be the glued single negation
there. There is a syntactic map W_s → 0 by the syntactic equality.
Hence

    W_c → G(W_s) → G0

forces W_c empty. The map W → 0 with the given syntactic component
exists, including its comparison. By currying this is the required
double negation. This is [the negative lifting argument](directed-universe-last-gluing.md#2-negative-assertions-lift-too-easily)
applied only to the outer negation. It gives no semantic equality
of the two elements of B_c.

It follows that Z_c has at least κ components, since the cardinals
below an inaccessible are cofinal and it is regular. On the other
hand a lift of mere representation would force Z_c equivalent to a
semantic fibre of F by the [input direction of the image argument](directed-universe-proof-audit.md#the-two-image-arguments).
Every such fibre has size less than κ. This is a contradiction for
every choice of the cutoff in the triples construction.

The example would already work for a lift providing κ mutually
inequivalent semantic decodings over syntactic terminal codes and
only fibres of size below κ. It does not show that every lift must
provide those decodings. For the [positive rule](directed-universe-positive-last.md)
the missing premise is visible at the first state. Its component
bound would have to bound Z_c itself, and the ℕ argument supplies
no such bound.
