# A path acting on a pair of parameters

[Question](semistrict-surface-heads-r3.md) · [Finite checks](semistrict-surface-heads-r3-check.py)

**Q1.** For the binding rules specified in the question the implication is false. There is a 2-type over a loop separating the theories. One further binding rule gives the least possible failing dimension, **zero**, in the empty context.

**Q2.** The actions in the example can be given by contractible lifting problems. Even the choices of substitution-compatible actions themselves are connected with all higher comparisons. The obstruction concerns the *result type of a binder applied to a body typed by conversion*. It is invisible to the whole groupoid of raw changes of bodies.

**Q3.** The same example works for both relations. Only $1_y\approx 1_y;1_y$ is needed.

### Scope of the binding rule

I use a binder with a body-indexed family of result types. For each index the type is an ordinary type over one fixed parameter arity. The family is computed by composing permutations of two parameters along the body. It commutes strictly with ambient substitution and respects the surface congruence. There is one formation rule, accepting **every** body of the displayed type, in both theories. There is no test of derivability, additional side condition on bodies, or equation on terms.

This feature matters. The question prescribes a fixed type over a first-order arity for ordinary heads. For binders it specifies a body over an extension, body congruence, the cylinder laws and strict ambient substitution. It does not require that the family of types be given by a single expression with a metavariable for the body, using that metavariable only by instantiating its bound variables. The path computation below uses the freedom to give a family. Thus this refutes the stated general criterion. It does not settle a restriction to that latter syntax of templates, or the particular constructive rules for representability and destructors.

## 1. The signature

Write $i_y=1_y$ and $j_y=1_y;1_y$. The first binder is
$$
 \frac{\Gamma\vdash a:\star\qquad \Gamma,y:\star\vdash t:y\to y}
      {\Gamma\vdash B(a;t):\star}.
$$
Bound names are always fresh. For every **closed in the indicated scope** raw loop $t$ over $(y:\star)$ give an ordinary marked head
$$
                 u_t(a):a\to B(a;t)
$$
of arity $(a:\star)$. The body on the right is weakened. Each $u_t$ is a separate symbol. In particular $u_i$ and $u_j$ have different names. Congruence changes their arguments and can identify their result types. The index in a name is never an argument. This is the ordinary signature convention of [round 2](../answered/semistrict-surface-heads-r2-2026-12-22.md).

Here is the second binder $H$. Its free telescope is
$$
                a,b:\star,\qquad r_0,r_1:a\to b .
$$
Its body $s:x\to x$ is over $\Gamma,x:\star$. Read an arrow expression in that scope as a permutation of two places by the following rules.

* On $u_i(x)$ take the transposition. On every other arrow atom, including a variable, take the identity. The test on the argument is literal equality to the bound variable $x$.
* On a line coherence compose the permutations on its consecutive arrow slots. On an identity use the empty product. On either inverse invert the permutation.

These cases exhaust arrow expressions in the signature. A generic arrow operation has a line as arity, and the variable rule for an equal-image arrow with object endpoints permits only a point. The calculation skips the arguments of an atom. In particular it never enters the data in a name. Write $\pi_x(s)$ for the resulting permutation. The rule is
$$
 \frac{\Gamma\vdash a,b,r_0,r_1\ \text{as above}\qquad
       \Gamma,x:\star\vdash s:x\to x}
      {\Gamma\vdash H(a,b,r_0,r_1;s):
                         r_0\Rightarrow r_{\pi_x(s)(0)}}.       \tag{1}
$$
Here is the same type calculation entirely with substitutions. On the parameter telescope $P$ take the identity substitution and the renaming exchanging its last two variables. Read a line by composing substitutions. Pair the identity tuple with the resulting tuple over the common $a,b$ to get $P\to P\times_{(a,b)}P$. Pull back the fixed type “first arrow of the first pair $\Rightarrow$ first arrow of the second pair” and apply the free parameters. This specifies the index family even on strings before checking a seam. The two copies are internal to the result calculation, with just one pair of free arguments. The head has a fixed output dimension. We leave its value unmarked.

For the dimension-zero version include
$$
 \frac{\Gamma,z:\star,l:z\to z\vdash p:l\Rightarrow 1_z}
      {\Gamma\vdash Z(p):\star}.
$$
For explicit action witnesses include $E$ and $D$ with the same body premise as $Z$ and free parameters for an arbitrary pair of objects, respectively parallel arrows. They return a marked arrow, respectively a marked 2-cell, at that pair. An $E$ is an arrow atom in the permutation rule. The group $Z,E,D$ is optional for the 2-type separation.

### Supplies of comparisons

Use bits in $\mathbb F_2$. In a context give arrow variables bits. For the following *declaration test* give every $u_t$ and $E$ bit **zero**, use addition on a line, zero on an identity and negation on an inverse. Denote this evaluation by $|f|$. It is distinct from the transposition calculation in (1). A valuation is admissible if the two arrow faces of every 2-variable have equal bits, irrespective of marks.

* For any raw telescope and any pair of parallel raw arrows in it with equal bits at every admissible valuation, give a marked ordinary 2-head at this pair with that telescope as arity.
* For each $n\ge3$ give one marked ordinary $n$-head on the globular arity of two parallel $(n-1)$-cells, with those cells as source and target. Its inputs need no marks.

The first prescription is a finite truth table on a declaration. For strict substitution below it is important to use a chosen symbol on a **generic** diagram and then substitute it. The second prescription takes the literal faces of any pasting as arguments.

This is a set of heads in formation order. Start with the binding rules and globular fillers, adding $u_t$ and the truth-table heads in stages on the already formed data, once per name. Equivalently use finite trees of declarations with earlier names in their indices. The transposition letter $u_i$ is available as soon as $B$ is declared. Take the union. Each finite derivation uses only finitely many earlier declarations. In particular every raw loop in the point scope eventually has its symbol. Membership in the signature is fixed before considering surface typing.

## 2. Well-definedness and the surface derivations

For every ambient substitution $\theta$,
$$
                  \pi_x(s[\theta^+])=\pi_x(s).
$$
Indeed an ambient arrow variable is replaced by an expression weakened from outside the scope. Its permutation is the identity since it cannot contain the fresh letter $u_i(x)$. For an object argument $a$, $a[\theta^+]=x$ literally iff $a=x$. An ambient variable cannot acquire the fresh name and a constructor keeps its root. The line and inverse cases follow by recursion. This proof includes substitutions typed by conversion. Thus (1) has the ordinary substitution rule on its nose.

The permutation also descends through congruence. At objects the equivalence class of a variable is a singleton. There is no object equation changing a root, and substitution instances of trivial object equations are reflexive. At arrows the A,U word laws just reassociate a path and insert or omit empty paths. An instance of (ii) of arrow dimension has only a point and is read as the empty path on both sides. Higher word equalities cannot change the reading of an arrow atom. Congruence at $u_i$ preserves the literal-variable test, and the other clauses preserve products and inverses. More formally the same induction on equalities can be made with arbitrary permutations assigned to free arrow variables, and a predicate on object variables indicating which are read as the distinguished point. Read object constructors as false. Pull back both assignments along a substitution by evaluating its entries. This handles the substitution step even when a formerly free variable is sent to $x$. For a binder's own index use the fresh point and trivial values outside its scope as above. Thus congruent bodies give the very same target selection in (1).

In the extended surface context take
$$
                 s_* = u_i(x)\ ;\ (u_j(x))^{-\mathrm l}.
$$
The seam is $B(x;i_y)\approx B(x;j_y)$ by the raw-parallel unit law on the point and body congruence. Convert the inverse to start at the first object. Both $u$'s are marked and the inverse is formed at its original type. This is a loop with a single transposition. Consequently (1) gives $r_0\Rightarrow r_1$ over the parallel pair, in particular
$$
         z:\star,l:z\to z\ \vdash_{\approx}\
                 H(z,z,l,1_z;s_*):l\Rightarrow 1_z .           \tag{2}
$$
Applying $Z$ to (2) gives $\vdash_{\approx} Z(\cdots):\star$. The queried types and contexts are raw. The only additional typing step was conversion at the seam. In particular the rule (1) ran the same permutation calculation it runs on raw terms.

## 3. Raw invariants

The following three facts hold together.

1. Over $\Gamma,x:\star$ every raw loop on $x$ is weakened from $(x:\star)$ and has trivial permutation.
2. In every raw telescope, at every admissible valuation, each raw 2-term has faces of the same bit. Substitution evaluates bits at the induced valuation, which is admissible for a typed tuple.
3. There is no raw premise for $Z,E,D$, over **any** ambient context.

Here are the details of the simultaneous induction on derivations.

**Paths from a fresh point.** Call the objects obtained from $x$ by repeatedly taking $a\mapsto B(a;t)$ with a closed index $t$ the tree at $x$. Each non-root object has a unique parent and edge label by raw syntax. A raw arrow with either end in this tree stays in the tree and is written entirely there. For an arrow variable neither end can be there, since its declaration precedes $x$. For $u_t(a)$ the assertion follows from the parent description in either direction. An $E$ would require the smaller impossible premise of 3. An inverse exchanges the ends. For a line start at the given end and follow the slots, in reverse order if needed. All its object entries are thereby fixed as well. These cases prove the assertion including the claim about weakening, since a point identity has just its one object argument.

Put potential 1 on the whole subtree entered by the first edge $u_i(x)$ and 0 elsewhere. The permutation of each edge is its potential difference, using $\mathbb F_2\cong S_2$. The same holds in reverse and sums telescope along a line. Loops have difference zero. This proof applies to the actual free extension by one point even over telescopes with arbitrary higher declarations. In particular it proves 1 for the body premise of any raw application of (1).

**Two-dimensional terms.** For the bit test, substitution of an arrow evaluates it at the bits of the substituted arrows by the line, atom and inverse clauses. For a typed tuple, every equation required of the induced valuation follows by 2 for the corresponding 2-entry and the arrow substitution formula. Thus the declaration test for a 2-head applies at every tuple. For a variable use admissibility. For $H$ use 1 on the smaller body premise, so that its two faces are literally the same. The case $D$ uses 3 on its smaller body premise.

For a pure equal-image 2-coherence the two generic arrow paths have identical sums. For an operation of dimension two, the total has dimension one plus the sum of the dimensions of the desuspended columns. Exactly one column is a string of 2-generators. The others are stationary arrows. The sum at the beginning and end agrees by the equations for the string's 2-entries. Apply the tuple observation in both cases. The inverse laws for arrows have face sums zero and inverting a 2-cell reverses an equality. These exhaust the possible 2-terms. In particular a higher filler does not yield a new constructor at dimension two.

**The extra premise.** Give every ambient arrow variable bit zero. All ambient arrows then have bit zero, so all ambient equations hold. Extend by $z,l$ with $|l|=1$. There is no new 2-variable. Fact 2 on a derivation of the proposed body would give $1=0$. This proves 3, with no consistency assumption on the ambient telescope. To see the induction order explicitly, at $E,D,Z$ apply the bit assertion to their strictly smaller body derivation with this extended valuation. At $H$ use the path assertion for its strictly smaller body. Neither inference uses a result about the conclusion being proved.

It follows that (2) has no raw inhabitant. A closed raw object would have to be a $B$ with a smaller closed object parameter or a $Z$ with the impossible body. Induction therefore excludes a closed raw object. This proves the least-dimension assertion.

## 4. Coherent actions with strict substitution

For any raw application of $B$, §3 gives a unique index over the point by strengthening, up to bound renaming. Ambient substitution preserves that very index. This is why the following formulas work even for non-injective substitutions.

### Objects

For a change of $(a;s)$ to $(b;t)$ over $v:a\to b$ marked, use
$$
             P_{s,t}(v)=(u_s(a)^{-\mathrm l};v);u_t(b).
$$
This is marked. It works for every change of bodies, with the bound variable fixed or moving, and ignores the witness. Its bit is $|v|$. Use the following **generic** truth-table heads.

| Comparison | Free data in addition to the fixed point indices | Bit equation |
|---|---|---|
| (C2′) $P_{s,s}(1_a)\Rightarrow 1_{B(a;s)}$ | one object | $0=0$ |
| (C3) $P_{s,t}(v);P_{t,w}(v')\Rightarrow P_{s,w}(v;v')$ | two successive marked arrows | $\vert v\vert+\vert v'\vert=\vert v;v'\vert$ |
| (C4) $P_{s,t}(v)\Rightarrow P_{s,t}(v')$ | parallel marked arrows and their marked 2-change | $\vert v\vert=\vert v'\vert$ |

For (C4) with a square written with exterior units one uses that written square in the arity, which gives the same equation. For body changes alone set $v=1_a$ and use the unit adjustments of the question. In particular neither identifying two objects nor making an arrow reflexive triggers a new selection of a comparison.

For $Z$, use $E$ on the two endpoint objects with the source proof as body. Use $D$ for its unit, composition and 2-change comparisons with the same proof. These are uniform term formulas. In fact the domain of this body action is empty by §3. The main separation at (2) needs none of these three binders.

### Arrows

For $u_t$ on $v:a\to b$ take a single marked head over the generic marked arrow at
$$
             u_t(a);P_{t,t}(v)\ \Longrightarrow\ v;u_t(b).
$$
Its two sides have bit $|v|$. This is the specified boundary action of $B$ on the two weakened copies of the fixed body. For $E$ use $D$ with the source proof on the required square.

For either inverse of a marked arrow $f:c\to b$, the generic square with legs $p,q$ gives
$$
             |f^0|+|q|=|p|+|f^1|.
$$
Hence $-|f^0|+|p|=|q|-|f^1|$, giving the generic marked square for the inverse by the same declaration test. For a line, paste the slot squares, or use the generic test since the interior legs cancel. The identity square is included.

### Higher outputs, boundaries and coherence

For clarity about existence of the generic contexts, construct a cylinder along the declarations in order. A compound object leg uses the formula for $B$ on its closed index. The two copies of a loop body at a fresh point are read by the same point expression. Its change over the cylinder of the point can also be built by the arrow induction just given. For an arrow expression the square has bit equation
$$
                 |f^0|+|q|=|p|+|f^1|.
$$
Use the cylinder variable for a variable, the displayed squares for atoms, and the line and inverse rules for composites. Thus squares exist before they are needed in the next declaration. All further components are at least 3-dimensional. At reflexivity use the question's actual unitor comparison and the earlier (C2′) adjustments at compound ends. The arrow equation still holds. Higher reflexivity pastings have the supplied fillers. This constructs the boundaries also for the arities of the truth-table heads. No generic data have to be formed by inspecting a substituted tuple.

For $H$ the two raw indices in **any** change select $r_0$ at both ends by §3. Its boundary action is just the given action on the parameter $r_0$ on each side. For (C1) take the generic marked 3-filler on the actual resulting pastes. This works for arbitrary simultaneous parameter and body changes. It uses no comparison of a converted body with a raw one. The same prescription applies to $D$, the inverse laws, inverses of higher cells, the truth-table heads and all higher fillers themselves. For every output of dimension $m\ge2$ it uses the filler of dimension $m+1$. The signature thus includes actions for the witnesses, without a dimension bound.

Here and in (C2′)–(C5) form the written pastes with the lower comparisons inserted, as in the boundaries convention of the question. Up through dimension two the complete list of new action data is the object legs, their unit, composition and 2-change comparisons, and the arrow squares. These were given above. For instance at three successive changes of $B$ the two pastes of composition comparisons, with the associators, are a parallel pair of 2-cells. Take the marked 3-filler. Do this for unit, naturality and action on higher changes, and continue inductively on the dimension of each coherence boundary. Each step has a parallel pair by the matching of its already given faces and applies the next globular filler to precisely that pair. This covers all higher functor laws, including those for arrow and higher outputs after adjusting the boundary.

All low choices used fixed generic terms with fixed names on the strengthened body indices. Higher choices are applications of a single symbol per dimension to the pasted data. Substitution preserves the indices, the reading of (1), the indicated pastes and the lists of arguments. Induction gives the **literal** substitution equality for all five clauses, including every coherence. In particular (C4) is an action on modifications, even when two different input changes have the same ends.

## 5. Contractible actions (Q2)

There are two checks here, uniqueness in a prescribed fibre as in item 10, and comparison of choices even without prescribing that fibre.

**Universal problem.** For $B$ require an arrow $p$ equipped with a marked triangle
$$
                    u_s(a);p\ \Longrightarrow\ v;u_t(b).
$$
This is lifting along precomposition by an equivalence. More generally given marked $u:a\to b$ and $w:a\to c$, take $p=u^{-\mathrm l};w$ for the problem $u;p\Rightarrow w$. It is marked when $w$ is. A generic truth-table head gives the triangle, also with the bracketing in §4. For two lifts with their triangles, cancellation in the bit equation gives equal bits on the lifts. Use the truth-table head **over the generic context of both lifts and triangles** to compare them. The condition over the triangles is now a 3-boundary. Fill it, and iterate, first comparing the underlying cells and then giving the cell over the comparison data. Every sphere in the fibre has a marked filler. This argument is stable under arbitrary substitution of the entire problem, and the representing $u_s$ themselves are stable under ambient substitution. For actions at positive output dimension the space of marked lifts at the prescribed boundary is already contractible by the fillers from dimension three up. For $Z$ one has $D$ with the proof premise. Coherence of choices at subsequent dimensions uses those same fillers.

**All coherent choices.** The point requiring care is dimension one. Fix two point indices $s,t$. There is a canonical body change between them. At a fixed point use the truth-table head on the two loops there, both of bit zero. Over the cylinder of the point use the head on the square with the bound leg on both sides, whose two bits are the bit of that leg. These are choices depending on closed indices alone. Any given change of the same shape compares to this one by a marked 3-filler under the binder. For simultaneous changes leave the free leg $v$ fixed, using its reflexivity comparison. Applying (C4) for **each** candidate action reduces comparison of their values to the canonical body change. Use inverse and composition to orient the resulting zigzag.

At that canonical change strict substitution reduces the two action values to arrows over just
$$
                  a,b:\star,\quad v:a\to b\ \mathrm{inv}.
$$
Every arrow there from $B(a;s)$ to $B(b;t)$ has bit $|v|$. Give the objects rooted at $a$ potential 0 and those rooted at $b$ potential $|v|$. The $u$ edges have zero difference, $v$ has the stated difference, and there are only line sums and inverses left. Consequently a single generic marked 2-head compares the two values. Substitute this comparison back and use the (C4) comparisons above. All these selections commute strictly with ambient substitution. In particular this is a comparison of families, not a selection of unrelated pointwise paths.

For the entire system compare the earlier boundary data first, pasting their comparisons into the later boundaries as in the question. The comparison of two squares, and compatibility of the preceding object comparisons with units, composites and 2-changes, start at dimension three. Use the literal globular fillers. For a sphere of comparisons between systems the lowest new cells likewise have dimension at least three. Induct on dimension with the same boundary convention. This proves contractibility in the all-higher-fillers sense of the question. Thus even uniqueness of the action data does not control (1) on the new loop. No choice of action affects either typing derivation or the raw invariants.

## 6. One sufficient uniform hypothesis

A positive alternative for Q2 is to require contractible comparisons on **raw representatives of common labels**, and that every result type, including a computed family, respects these labels on its whole domain. This is stronger than contractibility for actions on raw cylinders. Here is a precise version that works for both relations. It need not be minimal.

Use labels on expressions and types in variable lists, before checking tuple matching. Equality of labels must be an equivalence preserved by all constructors, scope extension and simultaneous substitution, with disjoint star and arrow labels and injective formation of arrow labels from the base and two endpoints. Require the following.

1. Include the generic wide A,U word identifications and (ii) in the labels, including identity padding and the unit whiskers with all their face entries. Identify pure expressions on a tree with the same defined strict Gray image, allowing the generic faces to be read in the strict algebra. These tests are on generic arities. One may use coarser term labels.
2. For each binding rule, equally labelled parameter and body data give equally labelled bound declarations and result types, including when matching is checked only on labels. The ordinary template rules satisfy this by substitution. Require the same declared marks on these data.
3. For every literally parallel pair of **raw** terms $p,q$ of equal label in any raw telescope there is a marked raw comparison $p\to q$ of the label of $1_p$. Iteration on two choices and their higher parallels gives the contractibility. No lifting of general directed surface inhabitants is assumed.

For example the laws apply to template signatures with a generic marked filler on every parallel pair from dimension one up, using one term label and type labels by dimension. The hypotheses allow distinct term labels. In the example of §1 the problem with these requirements can already be seen at $B(x;i)$ and $B(x;j)$. They must have equal labels. A comparison of identity label from the first to the second would allow insertion at the seam in $s_*$. By the unit equations the resulting raw loop would have the label of $s_*$. The two selections in (1) would have to give equally labelled targets. Condition 3 would then give a raw comparison at (2), contrary to §3.

**Proof of the positive criterion.** Generated surface equality preserves labels by 1, congruence and substitution. First, a raw term at a raw type can be moved to any raw type of the same label, preserving its term label and any mark. Read off the labels of corresponding faces by injectivity. Starting with objects, suppose the lower faces through dimension $k-1$ have already been corrected. Each actual $k$-face is now literally parallel to the corresponding requested face. Apply 3 from the requested source to the actual source and from the actual target to the requested target. Precompose and postcompose at cut $k$, using temporal composition at the top and whiskering below it. At cut zero these are single arrow whiskers. Inside a hom use iterated identity padding as needed. The $k$-faces are now exact, all lower faces stay fixed, and the same whiskers occur on both sides above the cut. All changed higher faces and the term keep their labels by the wide unit equations. These operations preserve marks by the generic inverse test, since temporal products of invertibles are invertible and fixed whiskering preserves inverses. Continue to the top.

For pure generic heads with faces written using conversions, use [tree fullness](../../lax-sc-completeness.md) (Theorem 1, variable form). At the common strict faces choose raw representatives from the bottom up at the already chosen lower boundary. For an operation use the same total with those raw faces. For an identity tag use the identity on a representative of the common strict face. These have the required labels by 1. The operation retains its strict mark test and the identity is marked. This is the only generic realization step. It can equivalently be included as a hypothesis on the generic labels. No assertion of strict-image fullness on a computad is used.

Induct on typing, allowing a raw telescope on the same variable list with corresponding declaration labels and required marks. Translate a type to a raw type with its label, and a term to a raw term at **any prescribed raw type** of the required label, preserving its label and requested mark.

* For an arrow translate the base and get both endpoints at that base. For a variable correct the boundary of the given variable. Conversion leaves the required label unchanged.
* For a tuple proceed in declaration order, using the raw type obtained by substituting earlier choices into the next declaration. Its label is correct by substitution. Apply the actual head or the pure generic representative above and correct the output boundary. The generic mark test still succeeds with at least the same marked arguments. For destructors obtain the marked input at a raw type of the required label and apply the destructor, including for the two inverse laws.
* For a binder, the chosen parameters give a raw bound telescope with the corresponding labels by 2. Apply the induction under that extension to obtain the body at the specified raw type, or the translated type for a type body. Apply the binding rule. By 2 the result type has the required label, so boundary correction finishes. Successive dependent slots work in the same order.

Choose the original raw context and type themselves at the end. This proves return in all finite contexts and degrees under 1–3.

## 7. Verification scope

The [script](semistrict-surface-heads-r3-check.py) checks the syntax of the unit pair, raw and converted seams, path permutations, ambient substitutions, the two independent bit calculations and the finite equations for the action comparisons. The unbounded conclusions use the inductions in §§3–6. The counterexample is compatible with (H0). It uses a head in the seam and a binding rule inspecting a path in its own scope. It gives no negative conclusion for the specific kernel operations of S66(c).
