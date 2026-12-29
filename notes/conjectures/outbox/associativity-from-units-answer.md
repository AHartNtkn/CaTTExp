# What descent detects about the interval

Partial answer to *Do unit laws and closed structure force all higher coherence?*
Numbers refer to its axioms. All pullbacks and mapping spaces are derived.

**Result.** The terminal endpoint 1 → I is itself a family and a
monomorphism. On every object B, monomorphisms into B which are families
are determined by which points of B they contain. In particular for any
map c to I the subobject cut out by c = 1 depends only on the pointwise
truth of c = 1. On cubes only the vertices matter. This gives a test
that every potential obstruction to the connection argument passes,
even with parameters on both sides.

The remaining issue is whether equality of these subobjects gives a
path of the maps needed in that argument. I do not prove associativity
or give a separating model.

## 1. Recovering the terminal endpoint from subdivision

Write * for the terminal object and 0ᵥ for the initial object. The
initial object is strict since products preserve colimits (an object
mapping to 0ᵥ is a retract of its product with 0ᵥ). In the trivial case
* = 0ᵥ there is nothing to prove. Otherwise the endpoints of I are in
different components by the family below.

We use base change of families. Indeed the object of arrows in a
pullback is the pullback of the arrow objects by closedness. A lift
pulls back by pairing it with the specified base arrow. In the
factorisation test for this pair, once the continuation in the new
base is specified, the remaining lifting problem is the old one with
its image as prescribed continuation. This is an equivalence by 6,
also uniformly in the parameters. No composition of cocartesian lifts
is used. Products of a base with a fixed object are families by taking
identity lifts in that object, by the units.

Take the family p : F → I of 6 with fibres 0ᵥ and * and the unique
transport. Form C = I ∨ I with projections l,r to I retaining the
first and second edge respectively and collapsing the other. The
chosen binary composite d : I → C satisfies

    l d ≃ id,    r d ≃ id

relative to the endpoints by 3. Now pull p back along r. By 7 its
total object over C is the pushout of 0ᵥ and F along 0ᵥ, hence is F
mapping entirely through the second edge. Consequently l is constant
at 1 on this total object. Pull back further along d. The result over
I is p since r d ≃ id, and its structure map is constant at 1 since
l d ≃ id. Thus p ≃ 1 ∘ !.

This last statement is enough even before knowing monicity. The
nullhomotopy gives a section of the forgetful map from the fibre
over 1 to F. That fibre is terminal, so F is a retract of * and is
terminal. Hence p identifies with 1 → I, whose self-pullback is *.
This proves both claims. In fact this step used only existence in 6.

In particular any arrow with source 1 stays at 1, uniformly for
arrows in the parameter convention of 6. Lift it in this family.
Also, for any B → I, the functor taking the part over 1 preserves
colimits in the slice, by 7 applied to the endpoint.

## 2. How much uniqueness in 6 buys

Call a monomorphism which is a family a cosieve here. Membership of
a generalized point is a proposition. An inclusion of one subobject
in another, when it exists, is unique up to contractible choice.

Two cosieves of A ⊗ I with the same end restrictions coincide.
Indeed their transports are maps over A into the same monomorphism,
so agree up to a contractible choice. Apply uniqueness in 6. By
induction from Q₀ = *, two cosieves of a cube agreeing at all its
vertices coincide. At the base step a subobject of * which contains
its point is terminal. An object with no points is initial by 9
applied to the map from 0ᵥ, since every cube has a vertex.

Now let U,V be cosieves of B agreeing on points. For every cube in B
their pullbacks agree by the cube result. In particular every cube
in U lifts to U ×_B V with contractible space of lifts, by monicity.
Apply 9 to the projection to U and likewise to V. This proves the
claim on B. Contractible lift spaces suffice also for the indexed
form of 9, since a map of spaces with contractible fibres is an
equivalence.

For example, for any h : I → I fixing the endpoints, the square
formed with the two inclusions of 1 and the identity of * is
cartesian. And the part of I ⊗ I over 1 under any minimum connection
is the intersection of the two parts over 1 under the projections.
Indeed intersections are cosieves by pairing the lifts (or base
changing the product family), and the vertices agree.

## 3. Application to the mixed squares

For c : B → I put U(c) = B ×_I *. Let

    b : S ⊗ D² ⊗ T → I

be arbitrary, and let e : D² → D² collapse onto its source arrow.
Then

    U(b) = U(b ∘ (id ⊗ e ⊗ id)).

Here are details avoiding any assumption about points of tensors.
First let S,T be cubes. Precompose with the quotient from the square
in the D² slot. The maps agree at every vertex, so the pulled-back
cosieves coincide. They also coincide on the two collapsed pieces,
where the maps agree. This suffices by 7. Indeed the domain is the
pushout defining D² tensored on both sides, and each cosieve is the
colimit of its restrictions to that presentation. Equivalences of
subobjects on the pieces are automatically compatible by monicity.

For general S,T one can use colimit generation. More explicitly, for
any small diagram presenting a parameter as a colimit, if the claim
holds on all its pieces it holds on the colimit by the same argument.
The cubes generate under colimits by presentability and 9. To recall
the argument, choose a regular cardinal large enough that all cubes
are compact for filtered colimits of that cardinal, and close the
cubes under small colimits of size less than that cardinal and
retracts inside the compact objects of that rank. The resulting
essentially small category has a fully faithful Ind-completion of
that rank in 𝒱 by compactness. Its inclusion preserves all colimits
by the small-colimit closure and filtered-colimit preservation, hence
has a right adjoint. The counit is an equivalence on mapping spaces
out of cubes and therefore an equivalence by 9. Apply generation in
one variable at a time.

Thus even checking the entire subobject, with all generalized points
and its map to the domain, cannot distinguish a mixed 2-cell into I
from its source degeneracy. In particular this applies to the cells
of 5 for the connection of (a).

## 4. A sufficient remaining test on cubes

One sufficient extra condition is that on each cube the map of
spaces

    Map(Qₖ, I) → Sub(Qₖ),    c ↦ U(c)

be a monomorphism, where Sub is the discrete space of equivalence
classes of subobjects. This is a condition on the fibres including
their higher paths. Section 2 alone establishes no such condition.

Indeed it would make the mapping spaces into I from cubes discrete,
hence those from all objects discrete by colimit generation. Maps
with equal U would agree on every cube and hence agree, since the
full subcategory of test objects on which their restrictions along
every map agree is closed under colimits by discreteness. Section 3
would then give factorisation through the collapse, so 5 would give
a cartesian minimum and (a) would prove associativity.

Conversely, if associativity fails, some cube must have two distinct
components of maps with the same U or a nontrivial higher homotopy
group of maps into I. The second possibility matters because the
subobject calculation forgets paths. Uniqueness in 6 compares the
families over the cube, and does not by itself supply uniqueness of
the maps classifying them. This is where this approach stops.

## 5. A separate reduction using the other projection

For (b) one can weaken freeness to a single extension problem.
Take Z = I ∨ I with first vertex z and generating arrows m,n.
Take the family E → I of 6 from * to Z with transport z, writing
u for its source point, j for the target inclusion and λ : u → jz
for its lift. It suffices to extend the map

    I ∨ Z → Z,    (constant at z, id)

along (λ,j) : I ∨ Z → E. In particular the desired map R : E → Z
must come with compatible paths Rj ≃ id and Rλ ≃ 1_z. No extension
problem for a nonidentity prefix needs to be solved.

To see this, the same subdivision as in §1 gives, for any family
E → I with source fibre *, a map

    D : E → I ∨ E

restricting to the inclusion on the target fibre and carrying λ to
the composite of the new edge with λ. Indeed take the pullback of E
along r : C → I. Its total object is I ∨ E by 7, with the tip of I
attached at u. The map D into the pullback has components d p and
id_E, using the right projection unit r d ≃ id. On λ these components
give precisely the composite in the pullback. In C the composite is
d by definition, and in E it is 1_u followed by λ. The comparison
over I is the very same left unit path on the generic arrow,
transported along pλ ≃ i. This checks the gluing path as well as the
two projections. All restrictions at endpoints use the relative
unit law.

Given R, follow D by id ∨ R. This splits (λ,j) up to homotopy,
since the new edge followed by an identity is the new edge. For
clarity, take W = I ∨ Z with new edge q. Factor

    (λ ; jm) ; jn = λ ; jw

by cocartesianness over the unit factorisation of (i ; 1) ; 1
through i. Here w belongs to Z because the continuation is over
the identity of 1 with the specified endpoint data. Applying R
gives w = m ; n. Applying the splitting E → W now gives

    (q ; m) ; n = q ; (m ; n).

These are the generic three arrows, so mapping out gives the
assertion in every object. This proof uses no functorial choice of
families in Z. Conversely a splitting gives R by collapsing q.
Thus for this cone the one identity extension is equivalent to
having a retraction onto the freely adjoined arrow. Existence of
that extension is still required. Simply transporting to 1 would
require checking both its restriction on Z and its value on λ.
