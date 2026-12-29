# Exactly which arrow equations hold once binary composition is associative?

This addresses the dimension-one part of Questions 1 and 2,
including **all arities** in axiom 3. The extra naturality in
the follow-up suffices for the classification below, since it
gives binary associativity. For 1–10 alone we give a necessary
and sufficient additional law for the entire arrow fragment
and a necessary test for each individual equation. We do not
assume any conclusion about the pasting law.

Use paths with the prescribed ends. Let J_n be the n-edge
chain, let c_n : I → J_n be the chosen operation of 3, and
let d_j : J_n → I retain just edge j. Put

    h(n,j) = d_j c_n : I → I,           1 ≤ j ≤ n.

These are points of K = K_I(0,1). Take their classes in
π₀ Map(*,K), with multiplication given by substitution of
interval maps. Its unit is i. For n = 1,2 each entry is i
by the laws of 3. Higher arities in this notation are the
primitive operations, even when a binary bracketing is also
available.

**Test.** For two arrow terms with the same strict value, mark
each occurrence of a generating edge by following it from
the leaf to the root. At a node of arity n reached through
input j, append h(n,j) on the right of its label. Start with
i. Use ordinary function composition, so the first label
encountered acts last on the interval variable. Identity
leaves make no contribution to the list. Compare the lists
in path order.

* Equality implies equal lists under 1–10.
* Equal lists imply equality under 1–10 with binary
  associativity. In particular this direction applies with
  the naturality in the follow-up.
* Over 1–10 the whole arrow fragment is equivalent to binary
  associativity together with h(n,j) = i for n ≥ 3 and all j.
  Thus one needs only the three-edge associativity check and
  the tests with a single nonidentity input. This is an
  equivalence of conditions, with no independence claim for
  the individual tests.

## 1. Reading a single occurrence

The underlying ordinary category of the free strict category
on a globular pasting diagram is free on its generating edges.
For a Gray tensor of the free categories its arrows likewise
form the free path category on the edges in individual factors
at fixed vertices of all other factors. In dimension one the
Gray presentation only imposes the equations internal to the
factors. Interchangers are cells of dimension two. Equivalently,
expand each move internal to a factor into its unique edge
word. Combining successive moves in that factor or deleting
identities leaves the expansion unchanged.

Thus equal strict values have exactly the same word after
identity leaves are deleted. Each step in a fixed factor
advances by one vertex in its outer string of suspensions.
It can never visit that cut again. Parallel generating edges
at that cut do not cause trouble since the strict word
already specifies which was taken.

To isolate a step, project to its factor by discarding the
others with the terminal unit. Collapse every suspension
before its cut to 0 and every one after to 1, and project
the suspension at the cut to I by discarding the inner
diagram. This map exists directly on the presentations from
2 and the colimit defining the shape. On the word under
consideration it keeps the chosen generator as i and makes
every other step an identity.

Apply the map to the term. A subtree not containing that
step is constant since its diagram factors through a point.
At the next node containing it, with surviving value p in
input j, the map from J_n naming the inputs is p d_j by
the pushout property. Thus the new value is p h(n,j).
Induction proves the test is necessary. This argument uses
no associative law for binary arrow composition. Substitution
of maps is associative in the ambient ∞-category.

## 2. Arbitrary chains without assuming family naturality

For sufficiency assume binary associativity with the prescribed
ends. By substitution it holds with parameters. We show that

    (d₁,…,d_n) : K_{J_n}(0,n) → K × … × K

is an equivalence, with inverse given by any iterated binary
composition of the edgewise inputs. Here K_X(a,b) uses left
parameters. The chain comparison note gives the formula under
the follow-up assumptions. The following extension of §§3–4
of the large-wedge note removes naturality.

Say a pointed object (Z,z) has the following property. Any
parameterized arrow ending at constant z factors through
the point z, and z is monic with terminal endomorphism object.
This holds for the initial vertex of I by the large-wedge
argument under associativity. We claim it passes to the new
first vertex o of W = I ∨ Z, and that for any x in Z,

    K_W(o,x) ≃ K × K_Z(z,x)                                    (1)

by the two collapses. Use the family E of the point z with
initial point u, inclusion j, chosen crossing λ and map R
obtained with maximum. By associativity, Question A applies
to transport along the identity, so Rj = id. Since Ru = z,
the property at z gives Rλ = 1_z. This is relative to the
ends because the endomorphism object is terminal.

Lift a parameterized crossing t from u in E, ending at jv.
Factor λ t through the lift over the identity continuation
at 1. The resulting v → z forces v to be constant z, so R
takes the lift to the identity of z. The comparison with
fixed target jx and identity continuation now identifies
lifts over t with arrows z → x, with inverse given by R.
Hence (p,R) identifies the mixed hom in E with the product
in (1). The inclusion by λ and j splits by subdivision and R
as in §5 of the partial answer. On homs this makes the two
collapses a split monomorphism, and binary composition in W
gives a right inverse by units. This proves (1).

On endomorphisms of u the projection to K_I(0,0) is an
equivalence by the terminal initial fibre and the identity
continuation, as in §2 of the large-wedge note. Thus o has
terminal endomorphism object by the splitting. Its point
component is contractible by the copower argument of §3
of the coherence note. All points of W belong to o or the
image of Z when Z is a chain, by lifting the vertices and
edges using 10. More generally use the union of these
components in 10 and lift Z by the cube argument for full
subobjects. No point in the image of Z has an arrow to o
by the first collapse. Hence if an arrow with parameters
ends at o its source belongs pointwise to the component of
o. It factors through o by fullness, using 4 and 9 as in
§1 of the endomorphism note. The arrow itself is then
constant by terminality of the endomorphism object. This
proves the claimed property and completes induction on
the length of the chain.

## 3. Reconstructing the term

On the n-edge chain the equivalence just proved expresses
c_n as binary composition of the edges precomposed with the
respective h(n,j). Substitution gives that formula in every
object. Also for any endpoint-preserving p, substituting p
in a binary composite is the binary composite of the two
substitutions. Indeed this is §4 of the large-wedge note, or
compare the two individual projections of the two-edge chain.
Thus successive expansions at the nodes of a term give the
ordered binary composite of its generating edges, each
precomposed with exactly its label from the test. Identity
inputs stay identities. Associativity and the units remove
any dependence on parentheses and identity leaves. This
proves sufficiency.

Finally binary associativity itself is an instance on J₃.
The equations h(n,j) = i are instances on I by substituting
identities except at j. If all these instances hold then
every list consists entirely of i, so the test proves every
arrow equation. For an empty word both terms already factor
through the same vertex. This proves the asserted equivalence.

The classification distinguishes a potential failure of a
primitive operation from failure of binary associativity. For
example, in the ternary operation the three one-input tests
read off its entire value once binary associativity is known.
We have not shown that a nonidentity entry can be realized
while retaining all the higher choices of 3. Changing a
single primitive operation would also change the boundaries
for which higher fillers must be supplied.
