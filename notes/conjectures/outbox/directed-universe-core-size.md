# Small cores and recurrence at homs

[S139](directed-universe.md). Relative to the [finite-core tower,
§§1–3](directed-universe-density.md#1-the-tower), there is a case of
the last argument **inside the literal hierarchy**. It needs the
whole core at each state. The point of the proof is to obtain a
single comparison over the parameter groupoid, using finitely many
closed instances of closure.

## 1. Statement and inputs

Fix a lower completed level with decoding D over C, the core of its
classifier. For a family Y over a groupoid S write

    s(Y) → S    for    { (a in S, c in C, e : Y_a ≃ D_c) } → S.

This is a proposition over S by [the image comparison](directed-universe-mere-closure.md#the-comparison).
Call Y small over S if this projection has a section. Either the
section or inverse data for the raw relative image suffice. In
particular this condition is stable under base change and descends
along covers.

Let X → W be a closed family over a groupoid. Put G_w = Core(X_w)
and T = Σ(w in W) G_w². Use the actual family H over T of homs
H(w,x,y) = Hom_{X_w}(x,y). Assume

1. G is small over W.
2. Over T the projection of representations of H by X covers. Its
   points over (w,x,y) are v in W and an equivalence H(w,x,y) ≃ X_v.

**Conclusion.** X is small over W. Neither W nor the total of X
has to be lower-small. No choice of successors is required. Conversely
if X is small over W, its core and its hom family are small by the
ordinary signatures. Recurrence is a separate condition on the list
of states.

Use [literal closure](directed-universe-mere-closure.md#one-change-to-the-closure-rule)
for the lower level, including the dependent total, and room in the
[closed hierarchy](directed-universe-hierarchy.md) for W, X, the
lower classifier and the diagrams under discussion. For example take
a further seed containing their coproduct, using the projections to
the finite set of summands to recover the coefficients. For the
total X and base W now bounded there, the fibres are bounded by
pullback, and classification gives the diagram at that level.
Write V for the underlying (∞,1)-category at the lower level and V′
for such an upper one. The inclusion V → V′ is fully faithful by
the hom comparison. We may work higher again to form predicates
and spaces of diagrams. Small without a qualifier always means
small at the original level.

The inputs on categories are the tower at V′ with its functorial
comparisons and convergence, [Segal reconstruction with specified
vertices](../../segal-families-by-modules.md) and the
[family Kan construction](directed-universe-extensions.md#first-obtain-the-left-adjoint).
We use their parameter versions and the size convention at the start
of the tower note. In particular Δ, its opposite and the order
ℕ≤ are small. We spell out below where the uniform size calculations
enter. The argument is conditional on these paper results. It uses
neither the dense shape theorem of §4 there nor a semantic count of
presentations.

## 2. Two uniform closure calculations

For closed diagrams over a groupoid S we will use the following
operations. The parameters in S can include proofs.

* Products and pullbacks of small families are small over S.
  Use the relative construction and the identity case of literal
  closure. At the generic point its fibre is the ordinary limit
  with the given small coefficients. The maps in the diagram
  do not require separate bounds.
* If B is small over S and E → B is a cocartesian family small
  on the core of B, then E is small over S. At the generic point
  of B the core restriction supplies membership by factoring the
  point through the core. Use the total instance with B → S and
  E → B. In particular B can itself be a groupoid.
* For a diagram over S with fixed directed index I, the assertion
  that its values are small means membership over S × Core(I).
  The given-family theorem applied to the cocartesian family
  over S × I gives a diagram in V with the specified identification
  in V′. Equivalently pull back the fully faithful inclusion along
  the diagram. The projection is fully faithful and the core
  condition makes it essentially surjective. This retains the
  transitions. Choosing a code at each external index would not
  give this assertion.

Here are the two larger uses.

**Segal reconstruction.** Suppose a family over S of Segal diagrams
in V′ has small values over S × Core(Δᵒᵖ). Its reconstruction is
small over S. Indeed lift the diagrams as just explained. The total
of the covariant family over Δᵒᵖ is small over S by the total
instance with B = S × Δᵒᵖ. In the cartesian convention over Δ use
the [change of variance](directed-universe-density.md#recovering-maps-by-finite-iterated-nerves)
on each such diagram, taking opposites in the fibres and then
reversing the total in the index direction by the ordinary opposite
of that total. Keep S as an external groupoid parameter. The
fibrewise opposite uses the given-family classifier of homs, a
function object and a full image on small data. The resulting
cartesian total over Δ is therefore small over S.

For clarity, in the [module construction](../../segal-families-by-modules.md#3-proof-of-theorem-c)
the inputs at the generic parameter are this total, the ordinal
category and the vertex groupoid. The family of modules is obtained
by the décalage pullback with its last vertex specified. Its indexing
groupoid is the vertices plus a point, and the extra value is the
cartesian total itself. The classifier used there is the classifier
of **this family**. Its construction, the slice of arrows, the
transport preservation test and the reconstruction by the old
signatures have small coefficients. The resulting nerve with
specified vertices is the given diagram in the ambient theory.
In particular if the diagram was the nerve of Y with its actual
core, the reconstruction identifies with Y over S by full
faithfulness. This avoids an assumption that an inverse to a nerve
defined only on lower objects recognizes every upper object.

**Sequential colimit.** A diagram on ℕ≤ in V′ with values small
over S × ℕ has colimit small over S. Again its cocartesian total
over the order is small over S. Compute the Kan pushout to the
point with these parameters. The auxiliary free family on the
total, its tensor with the walking arrow, the free families at
the point and their pushout have small inputs. The comparison
with cones is computed against arbitrary upper targets by the
same mapping-out property of that pushout. Thus the result
computes the colimit in V′. A colimit universal just for targets
in V would not suffice.

In both calculations one can run the finite list of old
constructions over S and take successive identity or total
instances for the intermediate families. A lower coefficient
in an ordinary expression at the generic point is supplied by
the preceding relative image, pulled back there. For the
indexed old operations use the [groupoid-indexed signature
calculation](directed-universe-indexed-signatures.md#1-statement-of-the-step)
with the base-change comparisons of the constructions. This
requires the actual operations on families, including the
comparison of their fibres with the indicated old presentations.
The size argument by itself does not turn a term at a variable
point into a map on S. In particular the parameter S and the
upper category V′ are never used as lower coefficients.

## 3. Induction with the witnesses in the base

For a proposition R over U × W use the relative product over W
to form the proposition of sections over U. This is the
[groupoid product](directed-universe-row-guard.md#1-the-slice-calculations),
with no lower size requirement on W. Recall the following way of
doing induction on a proposition P → ℕ. A point over 0 and a map
P → P over successor give a natural number algebra on the total.
The first lift followed by projection is the identity by uniqueness,
so the lift is a section. This needs only the two actual maps.

Use the tower to form the family Y(n,w) = K_n X_w over ℕ × W and
put

    P(n) = ∏(w in W) s(Y(n,w)).

Here and below the expression inside a product denotes the fibre
of the indicated representation projection. The hypothesis on G
gives the point over 0. For the step use the **closed groupoid**

    S = Σ(n in ℕ) P(n).

Over S × W let Z(n,p,w) = K_{n+1} X_w. We will prove Z small
over this base. By transposition this is precisely the map S → S
over successor. No new declaration is issued with n or p free.

The zeroth nerve degree of Z is G by the tower. Its first degree
projects to G² with fibres

    Hom_Z(x,y) ≃ K_n H(w,x,y).

Pull the representation cover of hypothesis 2 back to S × T.
On this cover the right side is identified with K_n X_v by
functoriality. Evaluation of p at v supplies its smallness.
The representation proposition thus contains the cover and
holds over all of S × T. The first degree is small over S × W
by the total instance, since G² is small there. The endpoint
projection is a family because the endpoint base is a groupoid.

For variable length m let

    Q(m) = ∏(b in S × W) s((N Z_b)_m).

The zero case was just proved. Over the closed groupoid
(Σ(m in ℕ) Q(m)) × S × W use the Segal comparison

    (N Z)_{m+1} ≃ (N Z)_m ×_{(N Z)₀} (N Z)₁.

The legs evaluate at the last vertex of the prefix and the first
vertex of the new edge. They vary with m by the ordinal inclusions
of the prefix and final edge. This formula includes m = 0 by
the identity leg. The two fixed degrees are small by the previous
paragraph, and the variable prefix by evaluation of the Q witness.
One pullback instance therefore gives the successor map for Q.
Induction gives small values for the entire simplicial diagram,
since Core(Δᵒᵖ) is the discrete groupoid of lengths. The ordinal
operators come from N Z itself, so the induction need not select
any comparison between separately constructed strings.

Apply Segal reconstruction of §2 over S × W. It gives the promised
smallness of Z there, completing the step for P. The first lift
now gives smallness of Y over ℕ × W. In particular the witnesses
are simultaneous in n and w, even though the first-degree proof
at a given n can move to any other state.

## 4. The comparison over W

Restrict the functorial tower on ℕ≤ × V′ along the original diagram
on W. Its relative core membership is exactly the result of §3.
By §2 its sequential colimit is small over W. The
[convergence comparison](directed-universe-density.md#3-ruling-out-extra-equivalences)
identifies this colimit with X over W. Transport the representation
along that comparison and apply the image theorem in reverse to
obtain the literal lower image inverse.

The use of whole cores is essential to the base case of this proof.
For a groupoid X, K₀ X is already X. A bound on its component set
alone would leave the based loop spaces to be controlled. Hence the
argument supplies no reduction of the general component test to
literal closure. It does give a uniform conclusion for the indicated
closed families without a negative guard or a new coinduction rule.
