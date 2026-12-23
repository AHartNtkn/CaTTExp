# Which indexes have literal representatives?

Here is an exact criterion for Question 1, followed by the low-dimensional theorem for Question 2. We use the question's CaTT, with values given by free normal words, heads retaining their generic type class and their argument values, and a coherence trivial when its generic ends agree in value.

The criterion eliminates the highest term dimension of the problem. Its data are relations on **lower-dimensional raw terms**. The nonidentity part reduces to a bounded tree with reachability tests on its edges. It is an existence criterion with enumerable witnesses. No bound on the search for a negative answer is asserted.

## 1. Relations for a fixed literal prefix

Fix a literal context $D$ and a dimension $n≥1$. For each $n$-value $v$ define a binary relation $R_v$ on raw $(n-1)$-terms of $D$. Keep the pairs ordered. A pair in the relation will have values $s(v),t(v)$ and literally parallel entries. Start with the following facts and close under the rule below, taking the **least** closure.

* For each $n$-generator $x$ put its declared pair in $R_x$.
* Use a pasting context $P$ of dimension at most $n$ and parallel raw $(n-1)$-terms $a,b$ over it satisfying CaTT fullness for a coherence. Use any literal labelling $ρ$ of the part of $P$ in dimensions below $n$ by terms in $D$. For each $n$-position $i$ with variable faces $i^-,i^+$ choose an $n$-value $v_i$ satisfying
  $(ρ(i^-),ρ(i^+))∈R_{v_i}$.
  Take the value $w$ of the generic operation at the values of $ρ$ and these $v_i$. Insert
  $(a[ρ],b[ρ])∈R_w$.

In the rule, the value calculation uses just the corresponding normal word operation, the identity on the source in case (ii), or the head atom with the supplied data. If there are no $n$-positions this is a seed, with no relational premises. A position shared by two slots gets **one** label. Different uses of a relation need not have the same witness.

The rule uses no raw term of dimension $n$ as input. Indeed the arity of an $n$-coherence has dimension at most $n$, and its ends can use only positions below $n$. To recall the dimension argument, a term over a globular pasting context can mention variables at most of its dimension. Induct on formation. For full ends this bounds the arity by $n-1$, and for the boundary condition the two boundaries of a positive-dimensional arity of height $d$ contain cells of dimension $d-1$, giving $d≤n$. Applying the induction to the substitution entries gives the term assertion. Variables start the induction. In particular no top slot can depend on another top slot.

**Exactness.** $(u,u')∈R_v$ if and only if there is a raw cell of value $v$ with immediate boundary $(u,u')$.

* From a finite derivation choose a witnessing cell for each top premise by induction. Together with $ρ$ these cells form a literal substitution, since the pairs in the premises are exactly the required types. Apply the coherence. Its ends already depend on $ρ$ alone. The variable seed uses the variable itself.
* Conversely inspect a raw cell. For a variable use its seed. For a coherence restrict the substitution to the lower skeleton and apply induction to its top entries. The rule inserts precisely its boundary and value.

Least closure matters even for identities. For example $R_{1_v}$ contains all diagonals on representatives of $v$, and is closed under concatenating pairs by top composition. One cannot replace it by all parallel pairs of that value.

### Bounding the part that depends on the requested value

Here is an equivalent way to use the relations. It separates two reachability problems common to the whole prefix from the finite amount of branching required by an individual value.

Define the weight of an $n$-value by counting its $n$-generator and $n$-head occurrences, **also recursively in the $n$-arguments of counted heads**. Ignore lower-dimensional data. Identities have weight zero. Word operations add weights, since distribution copies only 1-whiskers and applies above dimension 1. For $n=1$ just count path letters. A nonword nontrivial head adds one to the sum for its top slots. A generic (ii) coherence has no top slots. Indeed, at arity height $n$ the two boundary supports differ at dimension $n-1$, and two ends equal in value over this pasting context cannot have these different supports.

Only top-dimensional support is needed for that last fact. In a term of dimension $j$ over a pasting context, every occurring $j$-variable survives in its value. Prove this by induction on dimension and then term formation. It holds for points. At a word all $j$-slots are used and the laws retain their top occurrences. A surviving head retains the entire tuple. For a proposed (ii) instance on an arity of height $j$, fullness would require the two generic ends to use the respective boundary sets of $(j-1)$-positions. These differ, since a column at the top has distinct initial and final faces. The type underneath the ends has lower dimension and cannot supply those positions. By the lower-dimensional assertion their values differ. Thus (ii) has arity height below $j$, where there is no $j$-slot to lose. This completes the induction.

Now perform the following constructions on triples $(v,u,u')$ representing relation entries.

1. Form the zero-weight part by the seed and closure rules restricted to weight zero. This is exact by additivity and nonnegativity. It can be stored as one relation on pairs, since the identity value is determined by the source.
2. On positive triples draw an edge from premise to conclusion for each linear word rule with just one positive premise and all other top premises in the zero relation. Use reflexive transitive reachability in this graph.
3. Use trees whose nodes are generator seeds, nontrivial nonword head rules, or linear word rules with at least two positive premises. Keep only the positive children, checking the zero premises against step 1. Allow a path from step 2 on each output, including at the root.

For weight $k>0$ it suffices to use **at most $2k-1$ nodes**. In fact cutting out the zero subtrees and contracting the unary word paths of any finite derivation gives exactly $k$ generator or head nodes, by the weight formulas. Every other node has at least two children, and every leaf is counted among the $k$. Conversely, expand the paths and the zero witnesses to recover a derivation. Thus these bounded trees over two fixed relations suffice even for arbitrarily nested heads. The bound does not limit the sizes of lower labels, the zero witnesses or the lengths of the paths.

## 2. The criterion for an index

Keep one set of possible **partial assignments**. Initially there is only the empty assignment. A partial assignment records the two chosen raw faces for each variable processed so far, thus fixing the ambient literal context. Process variables in order.

1. For a point just extend every assignment by the point. For an arrow use its prescribed points.
2. For a variable of dimension $n+1≥2$ with prescribed face values $v,w$, compute in each assignment's context the intersection
   $R_v ∩ R_w$.
   If the declaration is needed later, choose a pair in this intersection and two finite derivations of it, one in each relation. Extend the assignment by the two reconstructed terms from exactness. Keep **all** choices that can be needed later.

More precisely, one can always retain the reconstructed terms. To eliminate the top dimension outright, process the variables below the maximum dimension $m$ first and test all $m$-variables by nonemptiness alone in the same lower assignment. Restrict each calculation to earlier variables in the given order. This is legitimate because a boundary of dimension $j$ uses only generators of dimension at most $j$, by the same arity bound. Thus the declarations constructed in this order can be read back in their original order.

**The class has a literal member exactly when some lower assignment passes all those intersection tests.** The tests must all succeed over the same lower assignment. Necessity follows by reading a literal member via the second direction of exactness, which can recover its actual derivations. Sufficiency follows by the first direction, since two terms are parallel exactly when their ordered immediate boundaries agree. All calculations use only the given values and the partial assignment. Dovetail the finite derivations when the sets are infinite. On positive classes one may then take the least literal member in a fixed size-first enumeration for an invariant choice.

For example, in the four-dimensional obstruction with faces $b,d$, the map on pairs $(u,u')↦I(u)-I(u')$ separates $R_{[b]}$ and $R_{[d]}$ by 0 and 1 in every lower assignment. This is a way of proving emptiness without exhausting the relations. More generally any invariant of pairs propagated by the closure rule can be used to separate them.

## 3. Through dimension three every index works

At dimension 1 the values are paths. Any two literal arrows of the same value are joined in either direction by a raw 2-cell of identity value. Regard the two trees of composites and units as terms on the path of their ordered letter occurrences, giving different positions even to repeated letters. For an empty path take the point. Both terms have full support there and agree in value, so use (ii) and relabel. The same construction handles paths with loops.

In a literal prefix **every 2-value can be realized with any prescribed literal representatives of its two arrow faces**. Here are details including conversion-typed heads.

* A generator already has a realization. An identity is realized on any spelling of its arrow. In either case prepend and append the path comparisons above to get the required faces.
* A 2-head has arity of height at most two. Its generic arrow ends are raw since their typing only compares objects, and equality of objects is literal. Choose raw representatives for the arrows of its substitution once per position. For each 2-slot use the assertion recursively on its argument value at those chosen faces. This is induction on the finite normal expression, descending to strict subexpressions of the head. Apply the head and fit its outer faces by the same path comparisons.
* For a sequence of whiskered atoms take arrow representatives for the whiskers and realize the atoms. Fit adjacent ends to the same representative at each seam, then compose. The outer ends can again be fitted freely. All added 2-cells have identity value, so the word laws preserve the required value.

Consequently any two parallel 2-values have intersecting relations, in fact the same nonempty relation of possible pairs. Declare variables in order, using the path construction for dimension two and this intersection for dimension three. There is no condition on compound attachments, degeneracies or sharing. Together with the obstruction, the sharp universal bound for index dimension is three.
