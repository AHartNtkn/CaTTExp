# Comparisons in all higher dimensions by adding a globe

Here is a consequence of 1–10 alone for the single-diagram
part of the original question. The construction uses 3. The
bounded-dimensional conclusion uses 8 as well. It needs no
associativity, no naturality for 6 and no assertion about
pasting squares in a comma.

Let P be a globular pasting diagram of dimension r ≥ 1 and
let x,y be parallel r-composites using exactly P, that is,
each uses the generators of P as a total composite. In
particular they can be two different operations or two
different bracketings on a string of arrows. Then:

* There are (r+1)-cells in both directions between them.
  For the two resulting composites and the corresponding
  identities there are comparisons both ways one level up.
  The construction continues to any depth, with the new
  comparisons for both inverse equations at every step.
* For any realization of the diagram in an object X in which
  all cells above some finite dimension are invertible, the
  two images agree. The same statement works with parameters
  under the corresponding invertibility hypothesis.
* Conversely, if the two images do not agree, there are
  noninvertible cells in X at every dimension above r.
  They can be chosen successively as comparisons of a failed
  inverse equation from the previous step.

This applies in particular to the generic three-arrow question
with X the three-edge chain if that object is bounded in the
stated sense. There is no such bound in 1–10.

## 1. A comparison operation

Attach a single (r+1)-globe on the left of P at their common
vertex. Denote the two r-faces of the new globe by a,b.
Use binary composition along the vertex, written ⋆, with
consistent choices of boundary operations. The two cells

    a ⋆ x,                 b ⋆ y

are parallel. Indeed on every lower face the restrictions
of a,b agree and those of x,y agree. They use exactly the
source and target boundaries of the enlarged diagram. By
3 choose a cell between them. Denote this construction by
C(x,y), with the new globe understood. Use C(y,x) as well.

In X send the entire added globe to the common point, with
all higher cells identities. The two resulting comparisons
have ends 1 ⋆ x and 1 ⋆ y in opposite orders, writing x,y
also for their images. The binary units identify these with
x,y. We can keep the padded ends until the end of the
argument. In particular the middle faces for composing two
comparisons coincide before invoking any unit law.

## 2. Both inverse equations are problems of the original form

This is the important arity check. Form

    P′ = (D^{r+1} ∨_{D^r} D^{r+1}) ∨_{D⁰} P.

Call the two consecutive added cells g,h and their successive
r-faces a,b,c. On P′ take the parallel (r+1)-composites

    C_g(x,y) followed by C_h(y,x),           (g followed by h) ⋆ x.

Here each C is substituted from §1 using just its indicated
globe and P. Their common middle face is b ⋆ y. Both displayed
composites run from a ⋆ x to c ⋆ x. Both are total composites
of P′. In the first expression the two copies of P are the
same shared lower-dimensional part, just as in composing two
whiskered cells. More explicitly the common boundary names
b ⋆ y, using b and all of P, and the two top pieces add g
and h respectively. In the second expression compose g,h
first and whisker with x. Thus the two sides qualify as
inputs to the construction with r increased by one. No
interchange equation equating those inputs has been used.

Map P′ to X by the original realization on P and the constant
diagram on both new globes. On the left we get the two
comparisons from §1 in succession. On the right g followed
by h factors through the point, so the binary unit for a
higher cell composed with a lower one gives the identity on
x after the very same lower unit identifications. Equivalently
this cell is the identity on 1 ⋆ x up to a relative path:
transport the identity on x back by the common lower unit.
This is why the right side was built using binary whiskering.
We have no degeneracy law for the arbitrary operation C.

Interchange x and y in the construction of the pair on P′
to obtain the other inverse equation. The two individual
comparisons used here are the same as before since their
defining diagrams specialize in exactly the same way.
Iterate on each of these pairs. This gives a recursive choice
of comparison data to all depths, without assuming a rule
turning such data into paths.

## 3. Consequences and scope

If the original images differ, neither comparison in §1 can
be invertible, by 2 and the unit paths. By 8 at least one
of their two inverse equations fails relative to the ends.
Its pair in §2 therefore has unequal images. Repeat. This
gives the asserted noninvertible cells at successively higher
dimensions. Equivalently, with a finite bound one can start
above it and descend by 8, using both pairs at each stage.
All substitutions can be made with fixed outside parameters
since tensoring preserves the gluing colimits and the unit
paths are relative. Alternatively curry the parameters into
the residual.

For arrow terms with the same strict word in a tensor of
shapes, use the abstract chain of that word and map its edges
to the indicated generators. If there are identity leaves
inside operations of higher arity, send the corresponding
extra edges to identities. To compare two differently padded
expressions one may work on the unpadded chain: by the
substitution clause of 3 each expression there is a composite,
and each uses exactly the nonempty word. For the empty word
both maps factor through the point. Thus the bounded-target
conclusion applies to this arrow fragment too.

In higher dimensions the argument requires a common globular
diagram with total composites as above. It does not assert
that every pair in a tensor of shapes has such a presentation.
In particular it does not identify the filler of a composed
square with a globular composite. The construction also gives
no passage from an unbounded sequence of inverse problems
to a path using 8 alone.
