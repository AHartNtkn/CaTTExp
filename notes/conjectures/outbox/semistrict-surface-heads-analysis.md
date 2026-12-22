# Cylinder actions for free operation symbols

## What the hypotheses say

There is a typing problem with C2. With the **full squares and literal identities** in the question, the answer to Q1 for ordinary signatures is yes under H0, for a restrictive reason explained below. There is also a result independent of the choice of degeneracies. **For object-valued signatures C1 alone forces every head to be nullary.** A version for bounded dimensions applies when boundary actions respect signature order. In particular this settles Q3, including infinite sets of object formers. The proof includes destructors and marks. The extension to binders with an action only on free parameters is false.

The distinction between an identity cell and a unit comparison affects the scope of these answers. A version allowing arbitrary dimensions, with a *weak* reflexivity substitution instead of the tuple specified in C2, is discussed at the end.

## 1. Check the degeneracy before applying the action

For $f:x\to y$ the stipulated substitution into the cylinder would have to supply
\[
                 1_f : (f;1_y)\longrightarrow(1_x;f).
\]
The type of $1_f$ is $f\to f$. Moreover there is **no identity on any term** having the requested type. The two composites have different ordered arguments. No conversion is available in T, where C2 is required. An invertible comparison between the composites exists by the coherence rule on the arrow disc. It is not an identity in T. Requiring a subsequent invertible comparison of the *output* does not type the *input* tuple.

The same issue occurs in every full square. For a variable $z$ of dimension $m>0$ the two sides carry $z^0$ and $z^1$ respectively, whiskered against the boundary transport on opposite sides. Explicitly start with $P_0=z^0$, $L_0=z^1$. At level $i$ paste the comparison of the target $i$-face on the right of $P_i$ and that of the source $i$-face on the left of $L_i$, using the indicated whiskers to fit the boundaries. At $i=m-1$ this is temporal composition. After identifying the ends, the occurrence of $z$ is in the first temporal factor of $P_m$ and the second of $L_m$. The lower boundary comparisons use earlier variables only. In particular the two sides differ literally, even if the variable is a loop. The same test works at the outermost retained whisker if some levels are omitted. The only way the two sides can both be the variable itself is to omit **all** the whiskers. The displayed full-square convention retains the boundary comparisons even at identity components.

Consequently, if the existence of the specified all-identity substitution is part of C2, a head satisfying it with full squares can have only object parameters. There is no inference here from a false premise about a particular application. The test is on the generic arity, before one can even form the specialized term in C2.

For object-only arities an object expression is a variable or a tree of object-valued symbols on objects. No coherence or destructor returns an object. Equality on these trees is literal equality. For typed substitution this follows immediately by induction on equality. Here is an additional way of seeing rigidity even for raw congruence. Interpret raw expressions as multisets of trees. Variables give singletons, and an object symbol gives a singleton labelled by the symbol and its ordered tuple of recursively evaluated multisets. Take union on the two moving slots of a binary product, using just the slots at the product's output dimension. Use zero for identities and all other coherences and destructors, and zero for positive-output symbols. The binary case is recognized by its arity and output dimension alone. A head of (ii) has arity of smaller height than its output, so there is no collision. For (i) the two words have the same occurrences of the top variables with multiplicities, by the ordinary strict projection or directly by A and U. This interpretation works at every variable assignment, hence respects substitution and congruence. It distinguishes all object trees.

It follows that no head application changes its arguments in a typed conversion. Each object argument is already a raw term. Invoke the opaque case, item 2 of the question. More explicitly abstract the finitely many distinct applications used in the derivation, closing under their instantiated declared types. Install a variable with the same mark at the first stage where its dependencies are present. Order by context prefix and then by subterms and signature dependencies. An occurrence in a declaration is abstracted before that declaration. All occurrences with the same symbol and object arguments use the same variable. Expand substitutions before this step, so that one abstracts applications at their actual arguments. Coherence generic endpoints are head-free. The remaining equality and typing steps are head-free, with the same destructor premises. H0 gives a raw inhabitant at the abstracted old type. Substitution of the actual applications in telescope order restores the original type literally. This proves the assertion for the stated full-square, all-identity reading, without a dimension bound. Q2 is conditional on insufficiency and does not arise in that reading.

The companion kernel input *semistrict-surface-heads-degeneracy.ktt* checks the first obstruction directly. The native checker accepts the identity at its own type and a coherence at the square type. It rejects both the identity on $f$ and the identity on the first composite at the square type, with the expected type mismatches. This is a raw typing test only.

## 2. A theorem using C1 alone

Here the cylinders may use genuine weak reflexivity. In particular this result still applies if untouched faces are omitted. The operations are exactly the free symbols of the prompt. Their only rules are application, substitution and the specified marks. As usual the boundary cylinders are constructed over the prefix where each variable is declared.

**Dimension-raising lemma.** Suppose the cylinder actions used for the output boundary of a head do not use that head. This holds, for example, when those actions are fixed in the preceding signature. If $h$ is a symbol with a nonempty arity and output dimension $m$, a term witnessing C1 requires some symbol of nonempty arity with output dimension strictly greater than $m$.

Suppose there is no such symbol. Work over the generic cylinder of the arity and distinguish the literal application
\[
                             D=h[\iota^0].
\]
Let $z$ be the last parameter. The expression $D$ contains $z^0$. No earlier boundary cylinder can contain it. Give $m$-terms integer weights as follows.

* Variables have weight zero. An application of an operation symbol has weight one just when the whole application is $D$, and zero otherwise. This is a test on expanded syntax in this one context.
* A coherence of dimension $m$ adds the weights in the ordinary strict $m$-positions of its generic value, with multiplicity. Project the Gray tensor to the cartesian product. An identity contributes zero. For $m=0$ there is no coherence to interpret.
* A chosen inverse in dimension $m$ negates the original weight. Inverse-law destructors in dimension $m$ have weight zero.

We claim every $(m+1)$-term preserves this weight on its endpoints.

1. For a variable of an end copy, its type uses the prefix before that parameter, so neither face contains $D$. For a cylinder variable of dimension $m+1$, its two faces are made of a variable of dimension $m$ of weight zero and earlier boundary comparisons. The comparisons do not contain the last parameter. Even for the comparison of $z$ itself the two copies are variables, and whiskering them with the boundary data introduces no $D$. At $m=0$ the two endpoints are just the object variables.
2. A symbol in dimension $m+1$ is nullary by supposition. Its type is closed, so neither endpoint contains $D$.
3. For a coherence, give its generic $m$-generators the weights of the corresponding arguments. Each generic $(m+1)$-generator has equiweight faces by the induction hypothesis on its argument. Thus any strict $(m+1)$-cell in the projected generic tree has equiweight faces. Indeed composing at a lower cut adds weights on each side and temporal composition concatenates equalities. Evaluation of a head-free generic $m$-term after substitution computes exactly this sum, by induction on that term and the substitution law for counts of ordinary strict positions. Hence the actual endpoints have equal weights. At $m=0$ the argument simply uses connectedness and equality along each edge.
4. Inverting an $(m+1)$-cell reverses the equality. In an inverse-law cell on an $m$-term, the two sides have weights $-w+w=0$ or $w-w=0$ and zero. These are all destructors. Marking adds no constructor that changes a boundary.

For the cylinder of $h$ itself each side carries the end application once. In the object case these applications are the whole sides. In higher dimension the other contributions are the boundary actions. By the hypothesis on the chosen actions these introduce no $D$, and the two copies and cylinder variables supplied to them do not contain $D$ either. Consequently the required endpoints have weights one and zero. This proves the lemma.

If the dimensions of non-nullary operations are bounded and the hypothesis holds for every head, choose a non-nullary head of maximal dimension. The lemma contradicts maximality. This gives conservativity by the nullary instance of §1.

**Why the qualification matters.** For arbitrary simultaneous choices the calculation instead requires the boundary transports to compensate for the one-unit difference. This is a genuine possibility. For an object operation $F(x)$ with a marked arrow $p(x):F(x)\to C$ to a constant object, the action on $F$ can use $p(x^0);p(x^1)^{-1}$. Its contribution contains $p(x^0)$ itself. At the cylinder of $p$ this term is on the opposite side from the first end application. In particular the count gives no contradiction there. The object-output theorem below has no such hypothesis.

## 3. Object output and the fallback

If every symbol returns an object, use §2 with $m=0$. There is **no boundary action at all**. Every derivable arrow preserves the colour which tests for $h[\iota^0]$. C1 asks for an arrow changing that colour. Consequently every symbol is nullary, even for an infinite signature. Conversely a nullary object symbol has the constant action, with all comparisons identities. In particular strengthening the action to a coherent functor does not introduce any positive-arity examples. Conservative return reduces to adding one fresh object per used constant and applying H0 as in §1. This settles Q3 independently of C2.

## 4. Binding a body changes the question

If congruence includes the bound body and only the **free** parameters receive an action, even a fully coherent such action does not suffice. Take a single object-valued binder $B$ binding the whole line
\[
             a\xrightarrow f b\xrightarrow g c\xrightarrow k d
\]
in a premise consisting of a term of type $a\to d$ in that line. Use closed bodies over that line, with no free parameters, and no equations or further fields. Equivalently this is a family of constants indexed by literal closed derivations in the bound telescope, with congruence in the index. Substitution fixes a closed body. Its action on free parameters is constant, uniformly the identity with all higher units. The two bodies $(f;g);k$ and $f;(g;k)$ become equal by (i). In the empty context there is a surface arrow between the two resulting objects. In T colour the first literal object red and every other object blue. No arrow changes colour, by the $m=0$ proof. Thus even composition and every higher compatibility for the free-parameter action leave this counterexample intact.

No condition solely on that action distinguishing the good cases from this example can be obtained by asking for more functoriality on the same terminal domain. A binder theorem needs a condition on changes of the **body** or an explicit restriction of congruence there. The example concerns the optional general binding formulation. It makes no assertion about a representability signature with additional factorization and comparison operations.

## 5. Scope of weak reflexivity

A usual weak repair supplies a typed reflexivity substitution, with a unitor comparison already at $f$ and higher comparison cells at subsequent variables. Another variation skips boundary factors at untouched terms. The distinction is present in the recursive naturality construction of Benjamin, Markakis, Offord, Sarti and Vicary, *Naturality for higher-dimensional path types*, <https://arxiv.org/abs/2501.11620>, especially the type and whiskering constructions. Nothing in that reference gives a literal identity of the two displayed composites in this raw syntax.

A weak repair permits dependent arities that the all-identity substitution excludes. Section 1's rigidity argument does not apply then. In particular H0 supplies inhabitation at a prescribed old type, with no assertion that the chosen witness extends a prescribed system of cylinder comparisons. For the unbounded, weak-reflexivity version I do not have a proof of sufficiency or a counterexample for ordinary operations. The fallback and the binder counterexample are independent of that issue.
