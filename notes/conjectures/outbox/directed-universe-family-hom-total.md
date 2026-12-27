# A second route to totals, using the last clause

For [composition](directed-universe-family-composition.md).
There is an alternative if the mixed first/last rule is wanted
anyway. It avoids the indexed classifier construction. It
even suffices to assume composition **only when the total
is also a groupoid**. The extra hypothesis is one existing
kind of entry, a whole-core run. This is distinct from claiming
that entry follows formally from the others.

Take a separated family X over K. Assume ordinary single-head
formation at its external slots. In addition take these two
entries of [the unified grammar](directed-universe-family-unified.md).

* For groupoids H → G → P, if G is admitted over P and H
  over G, admit H over P.
* For any family W of states on a groupoid, if their cores
  are admitted and their homs occur among the states, admit W.

The first has the groupoid sum bound, the second the old
Core/Hom detection proof. In particular the second tests
all states in the run. Under these hypotheses arbitrary
cocartesian totals are admitted. The proof uses (only)
the old transport and ordinary expression calculations
and the two displayed entries. In particular no higher
universe or convergence of the tower is needed in this
direction.

## 1. One application of the run rule

If a family Y over P has admitted core over P and its family
of homs over pairs of points in that core is admitted, then
Y is admitted. Adjoin to Y the entire decoding family of X,
on the disjoint sum of the two bases. The added states have
admitted cores and homs by ordinary formation. For the old
states and the added ones the homs now occur in the second
summand. Combine the two comparisons on the sum of the
parameter groupoids. Apply the run entry and restrict.

Here and below "admitted" means relative occurrence over the
specified groupoid. A statement just about a list of closed
points would not give the premises. At parameters with a
further index take the added decoding over the same index.

## 2. The whole hom of a cocartesian family

Let q : E → B be cocartesian. At e,e' over b,c respectively
put

    H = Hom_B(b,c),       F = E_c.

Transport out of e along the variable arrow gives a map
v : H → F. Write Arr(F) for the arrow object in the same
gap as the lift in the definition of q. Then

    Hom_E(e,e') ≃ H ×_(F × F) Arr(F)
                         using (v, const e') and (src,tgt).

Use the corresponding gap for both homs. The right side
varies over the entire hom H. Replacing H by its core in
this formula would generally give the wrong object.

To verify the statement use the [definition by χ](../../fib-by-a-cocartesian-arrow.md)
of the [sheet](../../../spec/kernel-summary.md). Pull the
chosen lift back to the diagram of arrows from b to c with
fixed source object e. This gives a cocartesian cell a over
the universal arrow parametrized by H. The chosen comparison
at the target identifies qv with c. The pullback of χ along
a change in its parameter is χ for the changed cell since
the two defining last objects keep the parameter leg.

Both L(v) and R(a) map to the data of a parameter h, a
target z in E and an arrow k from the projected lifted end
to qz. On L this arrow is the projection of the displayed
arrow w, moved along the target comparison. On R it is the
leg k. Pull the equivalence back along the choice z = e',
k = identity at c, retaining h. On the left the data at
an arbitrary apex W are

    h : W → H,     w : v h → e' with identified projection
                   the identity at c.

This is exactly the arrow datum in F, including the comparison
of projections. To see the identification, form F as the
pullback at c. The arrow cotensor preserves that pullback
and the endpoint conditions. The chosen comparisons at
v and e' identify the boundary of the arrow in B with the
constant endpoints. The triangle on the remaining arrow
is the one in the displayed fibre.

On the right the data are

    h : W → H,     m : e → e' over W,     qm ≡ h

after moving the chosen comparisons and removing the unit.
This is the pullback of Hom_E(e,e') → H along the identity
of H. Contract the redundant leg and its identification.
The use of a pullback to fix z and k keeps the comparisons
to the fixed choices. It does not impose strict equations
or retain independent spare loops. This proves the formula
by pullback of an equivalence of objects with their whole
mapping data. Pointwise bijectivity on components would
not suffice.

## 3. The actual family of homs

Now work over a groupoid P, with B admitted over P and the
fibre family of q admitted over Core(B). All the following
homs are in the fibres over P. Put G = Core(B). The map
Core(E) → G has fibres Core(E_b), since core preserves
pullbacks. These are admitted simultaneously over G by
ordinary formation on the admitted fibre family. G is
admitted over P by ordinary core formation. Thus the first
entry, applied to groupoids, admits Core(E) over P.

On R = Core(E) ×_P Core(E), take the old actual family
of homs in E_p. At the generic pair in R use §2 for the
pullback fibration over B_p. The following is the entire
smallness calculation.

1. The family H over R is admitted. Use the hom construction
   on the admitted family B over P, at the two projected
   points. This uses the arrow cotensor and endpoint
   pullback with the fixed walking arrow. The family F
   over R is the pullback of the admitted fibres over G.
2. Arr(F) and F × F over R are admitted by ordinary formation.
   All these families exist before asking for their
   memberships. In detail, the family of arrows within the
   fibres of a map Z → R is the pullback of Arr(Z) along
   the identity-arrow section R → Arr(R). Endpoint
   restriction gives the families of homs. The pullback
   comparisons follow by the cotensor calculation. For
   H use first the base P and then the two given endpoints
   over R. Only the resulting **fibres** are tested for
   admission. The possibly large R need not be admitted.
3. The pullback formula of §2 now presents the desired
   hom at the generic pair by one ordinary limit on
   admitted slots. The map v and the point e' enter as
   terms with those types. There is no slot for E_p.
   This use requires no classification of v as a separate
   small object and no abstraction of v over R.

The two premises of §1 have been met over their whole bases.
Therefore E is admitted over P. The argument also explains
why taking just cores in the first entry works even when
the fibres have noninvertible cells.

## 4. Limits and the converse

One cannot replace the fibration in the conclusion by an
arbitrary map over a directed object. At the first adequate
cut μ in the full model take the ordinary category with
two objects, identities and μ parallel arrows from the
first to the second. Project to the walking arrow by
collapsing that hom. Both fibres are points and the base
is admitted. The total is too large. No choice of one of
the arrows is cocartesian, since an arrow over the base
generator could then factor through it by an identity
in the terminal target fibre. This example also exposes
the error of trying to recover admission from core and
fibres without any hypothesis controlling the homs.

Conversely literal S139 implies the first entry. Under
the [whole-core reconstruction theorem](directed-universe-core-size.md)
it also implies the second, using the hierarchy and the
tower assumptions of that theorem. Thus under those inputs
the mathematical structure conditions agree. The proof
in §§1–3 needs neither the converse nor the classifier
of a given family. Comparisons by literal forwarding should
still use the same signature on both sides.

For the shortest signature I prefer [composition of arbitrary
families along groupoids](directed-universe-family-composition.md).
For the strongest explicitly coinductive example the present
one has an advantage: only the groupoid part needs a sum
entry and the categorical step is genuinely a last problem.
It is also a way to avoid relying on the fixed library
indexing step for the one-head formation grammar.
