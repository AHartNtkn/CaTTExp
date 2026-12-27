# Solve the witnesses at a variable family of premises

> **Corrections, 2026-12-27** (from the [reading](../../reviews/universe-split-and-table-reading-2026-12-27.md)). Several witness inputs are combined by the relative tensor, not by a product (§2 there). In §5, "the corresponding M-output operation of the competitor" means in the syntax forwarding to the entry of the competitor, since that operation may exist only at closed data (§3 there).

This supersedes the request images of §§4–6 of the
[first translation](directed-universe-family-reduction.md)
for first operations. **The extra subobject bound can
be deleted. The retained telescope can also be deleted.**
A large family of arguments need never be compressed
when the result over its boundary is unique. Keep each
argument at the original request.

The calculation is a triangular decomposition of a
simultaneous first problem, in the style of Bekić's
fixed point identity. The witness part needs initiality
with all its comparison cells, so a calculation of least
supports in a partially ordered set alone would not
prove it.

## 1. Proposed condition

For each written first operation give the old telescope
Θ of its parameters, the input grades at their positions
and the output grade. Use the independent grade diagrams
of [the finite fragment](directed-universe-family-places-proof.md#1-scope-of-the-fragment).
Check the following over the actual input positions.

    bound the object fields of the output grade
    bound the object fields of Θ unless the result
        has the projection identification over its grade

Use the [old place derivations](directed-universe-family-places.md#2-checking-the-bounds).
For a formation parameter there is no list of object
fields bounding the parameter. Require the projection
identification at its result, as well as the original
membership premises at its external places. Keep those
premises on a sort with the projection identification
in this binder. Ordinary written operations can use
arbitrary sorts in *all* their positions. In particular
they may use genuine witness arguments indexed by an
unbounded parameter. The position families and their
evaluation must be ordinary diagrams at a given Θ.
As before, implicit repetition of a parameter by
weakening an operation gives the same operation.

The identification is the actual earlier cell with
its match. No tag on a carrier selects the rule.
For the expansion take M to consist of the sorts with
this structural cell and W the remaining sorts. This
partition is internal to the proof. Old §6 signatures
stand as they are. The final families of cells on an
ordinary prefix and the observation translation for
last stay as in [§4](directed-universe-family-places.md#4-cells-and-last-structures).
The result here concerns first operations and their
structural cells, without arbitrary extra equations
across the two groups of unknowns.

## 2. Fix the grades

Take the auxiliary bound on object fields and grade
spaces R of [the first translation](directed-universe-family-reduction.md#2-bounding-grades-without-solving-for-witnesses).
Copy the implications only for the output fields and,
on operations ending in W, the fields of Θ. They are
all justified by §1. For the operations ending in W
use exactly the ordinary J of [§3](directed-universe-family-reduction.md#3-keeping-all-parameters).
No J is needed for an operation ending in M. The latter
takes the original Θ, together with actual R-names and
comparisons for its inputs and output. These extra
choices are contractible when present. On eligible
inputs, output naming follows from the bound family.
Thus the comparison with outside competitors still
works by matching with R. In the closed calculus give
the corresponding named diagrams at an actual use.

In what follows M is a tuple of subobjects of the
appropriate R's. All inclusions keep the maps to R
and their identifications. Statements about a tuple
are componentwise. The empty tuple is permitted.

## 3. The ordinary first problem A(T)

Put *fresh ordinary data* T ↪ R in the parameter context,
one subobject for each sort in M. This is just a list
of objects, maps and inverse data on their diagonals.
There is no object whose points are all T.

Form the ordinary first signature on the W sorts for
all operations ending in W. Replace each input from
M by the indicated fixed T. Use the relative product
of positions of §2, so an input from T is an actual
map over all its positions. Call its first structure
A(T). The fixed places see T before the formation of
this signature. None sees a variable of that signature.

Given i : T → N over the grades and any witness algebra
V at N, restrict V to a witness algebra at T by applying
i to the fixed arguments before each of its operations.
An entire family of arguments is postcomposed with i.
Call the result i*V. The grade and position diagrams
are independent of the carriers. Consequently

    comparisons over i from A(T) to V
      ≃ ordinary comparisons from A(T) to i*V.

Indeed on the carriers both give the same maps over
their grades. For an operation both compare its source
value to the target operation after the indicated
maps on W and i on the T positions. The relative
product evaluation identifies those two descriptions,
including the projection triangles. Use these
identifications in the types of the preservation cells.
The inverse calculation forgets the same boundary
moves. Thus ordinary (lift) supplies the map and
(unit) contracts the whole comparison. No arbitrary
choice of an input section is used.

This also compares successive restrictions. For two
composable inclusions the direct map and the composite
are both ordinary comparisons into the twice restricted
target after moving the evaluation triangles. Apply
(unit) there. The identity case is the same with the
identity comparison. Only the individual comparisons
are needed below.

## 4. The generated parts

Generate M by the following positive implications over
the fixed R's, one for each operation ending in M.

    fresh T ↪ R, actual Θ and matching grade data
    actual M-sort arguments taken in T
    actual W-sort arguments taken in A(T)
    T ≤ M
    -------------------------------------------------
    the prescribed output name belongs to M

The first three lines are old data. The only recursive
premise is the fourth. Write it as membership of the
given family of all T names. For a parameter diagram
over P use the T family *there*, and require membership
on its whole total of positions. Use the old indexed
signature at a varying T. Alternatively use the fresh
point formulation with its indexed interpretation.
The generic proof is checked on all restrictions.

For a formation binder give the required names at
its external slots in the decoding restricted to T
and give a matched result name in R. Require T ≤ M
as above. No common enumeration of the shorter
prefixes occurs. For a pure first problem on object
predicates one can instead take the direct declaration
as before.

This is a finite instance of generation over represented
grades. Its output already lies in a fixed R. Hence
the potentially large T and Θ require no size bounds.
The ordinary expression A(T) is built *before* this
generation, in the generic context of T. A(M) is
formed *after* it by substitution. There is no forward
reference to the actual answer.

One can combine several predicate sorts into one on
the disjoint union of their grade spaces. Positions
retain their summand inclusions. The monic projection
condition on that union is equivalently the separate
conditions by disjointness of the summands.

## 5. Simultaneous universal property

First take the full interpretation of the generated
parts. The answer is

    (M, A(M)).

All operations ending in W are present by construction.
For an operation ending in M use its actual arguments
and T = M with the identity inclusion. This supplies
the output at the original boundary. For directed
argument objects the target over grades is a subobject
of a space. Factoring the prescribed grade map through
it is tested on components of points in the full model.
In a closed use on a whole diagram take the diagram of
arguments and its grade map, passing through its Core
and then the ordinary factorization test over the grade
space. In particular a map out of an empty argument
object never asks for a point of the target. An actual
formation instance uses the entire T = M for its
membership proofs.

Let (N,V) be any competitor on these grades. It
satisfies the implications of §4. At the specified
T ≤ N apply §3 to the witness operations in V. Send
the given W arguments into V by the resulting map,
and the given T arguments into N by the inclusion.
Now apply the corresponding M-output operation of
the competitor. For a formation instance compose
the external memberships with T ≤ N and use its
formation action. This verification works for each
T. It does not assume a map M → N.

Consequently there is a comparison i : M → N over
the grades, unique with the match. Apply §3 once
more at i to get the comparison on witnesses. Every
remaining preservation condition ends in a fibre
of N at its given grade. The two answers and their
boundary comparison are specified. The required
path is contractible with that boundary. The same
argument handles preservation of the projection
cell. Thus the space of comparisons is a dependent
total over a contractible inclusion space with
contractible fibres, including the witness squares.
This proves firstness. Compose with the restriction
comparison of §2 to obtain the result against
outside competitors.

There was no passage from inhabitants in every
fibre to a section, nor from a surjection of
witnesses to an equivalence of their operations.
For a variable family of nonunique inputs the
given section is used intact. Merely computing
the support of A(T) could give a wrong result.

## 6. Structural and gluing consequences

Use the [table argument](directed-universe-family-table.md).
For §4 the premise T ≤ M is positive under inclusion
of candidates. A(T) depends on the actual fresh data,
never on the candidate. Thus the intersection of
conditional subparts in the comma proves exactly
the required closure. At an actual introduction the
syntactic conclusion supplies its own name. At an
actual comparison, the application of §3 in the
verification of the target is an **old** first lift
with its displayed data. It therefore interprets at
the arbitrary glued assignment to T. No preservation
of first structures by the syntactic points functor
is inferred.

For a closed implementation of a competitor give the
witness operations over the J's and, for each predicate
conclusion, an ordinary proof over the fresh data of
§4 or a matching forwarded clause. The proof for a
generic original operation implemented by ordinary
terms is precisely restriction and (lift) as above.
A rule on closed instances alone is not a generic
old proof. A copied rule needs a checked forwarding,
including the input transformation. See the
[comparison interface](directed-universe-family-implementation.md).
A rigid target may supply these finite actions as
hypotheses. In the full interpretation the preceding
proof shows that every actual competitor qualifies.

In particular the gluing proof now uses only the
object and fixed-base cases of §1 of the earlier
translation. It has no new case for an image domain
bounded by a monomorphism. The derivation therefore
avoids **both** forming the collection of subobjects
of R and asserting that every such domain belongs
to an auxiliary family.

## 7. A test with mutual dependence

Take predicates P₀, P₁, P₂ and witness sorts W₀, W₁
at fixed grades. Give P₀, two generators in W₀ from
P₀, P₁ from an actual W₀ argument, a constructor in
W₁ from P₁ and a W₀ argument, and P₂ from W₁. Add a
constructor W₀ → W₀ guarded by P₂. There is a cycle
through both sorts of carrier. A(T) for T containing
only P₀ has the two distinct generators but no W₁.
It suffices to force P₁. The next probe forces P₂.
At the answer the extra constructor is enabled and
its iterates must be retained. Mapping into an algebra
sending the two generators to different points and the
extra constructor to the identity distinguishes the
generators. Mapping into one with a counter also
distinguishes the iterates. The construction of §5
handles both comparisons without an ordinal of
iterations in the syntax.

Even a family of arguments indexed by an arbitrary old
object Z can be used to require P₂. Supply the family
in A(T). If the indexing space is empty, its empty
section is a genuine input. The resulting instance
may force P₂ at once. This is why the precise diagram
and the active locus matter.
