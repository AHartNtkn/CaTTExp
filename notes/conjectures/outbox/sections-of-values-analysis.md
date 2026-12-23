# Literal representatives in CaTT fail first in dimension four

**Answer to Question 1.** No. Even two individually raw 3-cells, with equal source values and equal target values, can have values admitting no parallel raw representatives over **any** literal realization of the preceding declarations. One 4-variable suffices. The companion *Which indexes have literal representatives?* gives a necessary and sufficient condition in every dimension. It also proves the dimension-three alternative of Question 2.

We use exactly the free normal words in the question. In particular a horizontal composite of two 2-cells is an atom, even at identity arguments. We use ordinary CaTT fullness as in Finster and Mimram, *A Type-Theoretical Definition of Weak ω-Categories*, rules (6) and (7), <https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/docs/mimram_catt.pdf>. The proof concerns this CaTT question. A rule restricting which horizontal composites exist needs a separate analysis.

## 1. The index

Write in execution order. Juxtaposition of arrows denotes their path value, a dot their literal binary composite, and a semicolon denotes composition along dimension 1. For a composable pair of 2-cells in adjacent columns use

- $O(x,a)=x⊙a$, the unbiased horizontal head,
- $W(x,a)=(x∗₀ s(a))\,;\,(t(x)∗₀ a)$, the word that performs the left action first.

Here $s,t$ mean immediate source and target. These operations have literally identical 1-boundaries. Write $C_P(u,v)$ for the generic CaTT coherence from $u$ to $v$ over a pasting context $P$. We display only maximal entries of substitutions. The remaining ones are their faces.

Take points 0 through 4, with arrows and 2-variables

```text
0 --p--> 1 --q--> 2 --k--> 3 --e,e',e''--> 4
r : 0 → 2                 s : 1 → 3

F : r ⇒ p·q               G : q·k ⇒ s
E : e ⇒ e'                H : e' ⇒ e''
```

Call this prefix $D$. Set

```text
X = F ∗₀ k                   Y = p ∗₀ G
α : (p·q)·k ⇒ p·(q·k)       A = α ∗₀ e'
```

where $α$ is the path associator. Both $α$ and $A$ have identity value. The following three generic 3-heads are used.

| Name | Columns of the pasting context | Source | Target |
|---|---|---|---|
| B | a stack x then y, a stack a then b | O(x,a) ; O(y,b) | W(x,a) ; W(y,b) |
| L | a 2-cell f, an arrow u, a 2-cell a | O(f ∗₀ u,a) | W(f ∗₀ u,a) |
| R | an arrow u, a 2-cell g, a 2-cell b | O(u ∗₀ g,b) | W(u ∗₀ g,b) |

Each row uses $C_P$ at the indicated ends. Each end uses every maximal entry and hence has full support. The ends are parallel literally and distinct in value by the horizontal atoms. The three **instances**, denoted by lower case letters, are

```text
b = B[X ; α, Y, E, H]       l = L[F, k, E]       h = R[p, G, H].
```

In particular the first two arguments of B meet literally. Put

```text
d = (l ; (A ; source(h))) ∗₂ (target(l) ; (A ; h)).
```

The first factor ends and the second begins at
`target(l) ; (A ; source(h))`. Thus $b,d$ are raw. Their respective 2-sources both have value $O(X,E)\,;\,O(Y,H)$, and their 2-targets both have value $W(X,E)\,;\,W(Y,H)$, by the identity values, units and congruence. Adjoin just

```text
z : b → d .
```

This is an index up to conversion. The accompanying Python check constructs these raw terms, checks fullness, substitutions and typing, evaluates both pairs of 2-faces and inspects the middle arrows. The universal obstruction below is a proof independent of that finite check.

## 2. What to count

Work over **any** literal prefix $D'$ with the specified boundary values. Its points, arrows and their endpoints are fixed. The literal attaching paths of F and G may vary. A raw arrow is an ordered tree of path composites, variables and units. Indeed, over a pasting context a 1-operation has a path as arity, and a full coherence between objects can only give an identity. The leaves read in order give its path value after ignoring units.

For an arrow $m$ of value $pqk$ let $c(m)$ be 1 if it has a literal arrow subterm of value $pq$, and 0 otherwise. Count in the argument tree, including the root, without descending into bound annotations. A subterm of value $qk$ forces $c(m)=0$. The two intervals overlap and neither contains the other, whereas subtrees are nested or disjoint. This works for arbitrary arities of path composites and arbitrary units.

Read a raw 2-cell as a list of exposed atoms, retaining the **raw** arguments at each head. Concatenate for vertical composition, ignore the outer arrows of whiskerings, read a linear composite by its factors, give a trivial coherence the empty list and stop at each variable or nontrivial nonword head. This is the ordinary list of 2-value occurrences with their outer 1-whiskers forgotten, decorated before evaluating the arguments. In particular do not descend into an argument of a head to count further atoms.

Define $I$ by summing the following contributions over this list. Recognize O by its **generic head class**, and test its arguments by value.

| Exposed occurrence | Contribution |
|---|---|
| O(U,V) with values (X,E) | $+c(t(U))$ |
| O(U,V) with values (Y,H) | $-c(s(U))$ |
| anything else | 0 |

Both tests involve an arrow of value $pqk$. The count can depend on the representative. What matters is its behavior on a single generic equality.

## 3. The substitution lemma

**Lemma.** If $a,a'$ are raw 2-terms of equal value over one pasting context $P$ and $σ$ is a literal substitution into $D'$, then
$I(a[σ])=I(a'[σ])$.

**Proof.** Over $P$ match the exposed occurrences in the two normal lists. Equality gives the same variables, or the same generic heads with equal corresponding argument values. The word laws simply concatenate these lists or change the outer whiskers. A trivial generic coherence remains trivial, and a nonword head remains an atom. Thus each paired variable contributes the very same substituted list. Paired heads give matching tests after substitution. Only the two nonzero cases need scrutiny.

Let $u,u'$ be the first arguments of the paired O heads over $P$. Their values agree there. Suppose their instances have value X. The exposed variable F in X must come from the image of a 2-variable of $P$ occurring in the list for $u$. A generic nonword head could only supply a head, and the other operations only pass on lists. This 2-variable lies in one column of $P$, between consecutive objects. Its image spans at least the interval 0 to 2, since an exposed F spans that interval and the other factors can only extend it. Here we use that every arrow in $D'$ goes weakly forward. The objects of $P$ map in weakly increasing order, so **no object of $P$ maps to 1**. For Y the same argument with G shows that **no object maps to 2**.

Now $t(u),t(u')$ in the X case, or $s(u),s(u')$ in the Y case, read the very same ordered path of arrow variables over $P$. Hence the two raw instances are trees built around the same ordered list of substituted arrows, with arbitrary unit insertions. In the X case one member of this list covers both p and q. In the Y case one covers both q and k. If it covers all three letters, the test is determined inside that identical member, since everything outside has empty path. Otherwise the X case has a $pq$ subtree and the Y case has a $qk$ subtree. In all cases the tests agree. ∎

This is where the restriction to a *single pasting context* matters. An equality of 2-values directly over $D'$ would give no such conclusion.

## 4. The count across a 3-cell

Put $Δ(T)=I(s(T))-I(t(T))$ for a raw 3-cell. For any 3-value $v$ let $N(v)$ count occurrences of the particular 3-atom with value $l$ among its top-dimensional factors, ignoring surrounding whiskers. A head counts once or zero, without counting inside it. This count is well defined on values. Composition along 2 adds counts, lower whiskering preserves them, and identities have count zero. These rules respect associativity, units and distribution, which copies only 1-whiskers.

**Claim.** For any raw $T$ whose only top-dimensional atoms belong to the three classes $b,l,h$, one has $Δ(T)=N([T])$, where square brackets denote value.

- A coherence trivial by (ii) has $Δ=0$ by the substitution lemma on its generic ends.
- Composition along 2 adds differences by literal matching. Whiskering along 1 adds the same 2-list on both sides, and along 0 changes no contribution. Thus linear word operations have the count rule by induction on their factors. More explicitly, compute with a binary bracketing over the generic arity. The two generic 2-faces have the same respective values as the actual faces of the word operation, so the substitution lemma transfers both counts. This also covers retyped linear operations. A nonempty top factor cannot vanish, since the word operations preserve all top occurrences.
- At a head use the substitution lemma to compute with the displayed generic ends, even if the head has been retyped. Its argument **values** are prescribed. For B the two tested arrows are literally the same arrow, the common boundary of the images of x and y. Thus the source contributes $c(m)-c(m)=0$. For L the tested arrow is the target of the image of f composed with the image of u. It contains a $pq$ subtree, so the contribution is 1. For R it contains the $qk$ source of the image of g, so the contribution is 0. All the displayed W targets contribute zero, since the substituted 2-arguments there have only generator occurrences. The argument allows arbitrary raw wrappings with the specified values.
- There are no 3-generators in the prefix.

This proves the claim by structural induction. In particular it handles arbitrary insertions of identity-valued 3-cells even when the insertion is part of a longer composite.

Finally $N([b])=0$ and $N([d])=1$. Parallel raw representatives would have literally equal sources and literally equal targets, hence equal differences. This contradiction holds for every $D'$. It rules out the declaration of z, and therefore the whole class. Appending variables of successively higher dimension with both faces the preceding variable gives failures in every dimension above four as well. ∎
