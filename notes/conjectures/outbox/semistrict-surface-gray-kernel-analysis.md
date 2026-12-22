# Wide units and the diagonal braid

## Answer and scope

**Q1 is false. The first inner cut is 1 and the first failing type dimension is 5.** More generally, for every $j\ge1$, already $U,I_j$ fail in dimension $j+4$. Thus no tail of inner interchanges works with units, even without associativity. The example and separation work for both support rules. The lower bound and positive results below use the variable rule.

The companion *Wide associativity and units by separate composition cuts* proves the fallback in all dimensions, including the return at compound attaching maps. It also proves the dimension bound used below. The classification in §4 uses the immediate-face reading of the exchange rule and specifies the convention on applied coherences.

## 1. An explicit raw term

Use local dimensions, then suspend $j$ times. Thus a local object is a global $j$-cell and local horizontal whiskering uses cut $j$. Take a globe with top $x$, put $e=1_x$, and adjoin $a,b:e\Rightarrow e$. We will identify the two generators only after constructing a raw term. Write $;$ in execution order, $h=e;e$, and
\[
 R,L:h\Rightarrow e,\qquad D:e\Rightarrow h
\]
for the right and left unitors evaluated at $e$, and the backwards right unitor evaluated there. Use separate generic right and left unitor heads over an arrow. Put
\[
 X_a=a\mathbin{\triangleright}e,\qquad Y_b=e\mathbin{\triangleleft}b .
\]
Both are endomorphisms of $h$. The following instructions specify the heads, including where to form them. A double arrow in the instructions supplies a local 3-cell in either required direction, chosen independently.

* Over the generic 2-disc $c:p\Rightarrow q$ take the coherence
  \[
  R_p;c\ \longleftrightarrow\ (c\triangleright 1);R_q .
  \]
  Use its left analogue too. These faces literally agree in type, have equal strict value and use the whole disc. At the scalar they give $R;a\leftrightarrow X_a;R$ and $L;b\leftrightarrow Y_b;L$.
* Over the local point take $R\leftrightarrow L$ and $D;R\leftrightarrow 1_e$. They are parallel there. By composing and whiskering the first comparison with the left analogue, obtain $R;b\leftrightarrow Y_b;R$.
* Over the two horizontally adjacent 2-discs take the usual exchange between the two orders of the whiskered steps. Specialize to obtain $X_a;Y_b\leftrightarrow Y_b;X_a$. This is an inner square. Its strict image is the identity on the full paste.
* Use only binary pastes, ordinary binary associators and unitors in both orientations, and whiskering of comparisons. These structural comparisons are taken on the generic string or disc, respectively.

Here is the complete path up to the indicated rebracketings. Write $P(a,b)=a;b$. A link through a subexpression uses its surrounding whiskers.
\[
\begin{aligned}
 P(a,b)&\leftrightarrow 1_e;(a;b)
 \leftrightarrow (D;R);(a;b)
 \leftrightarrow D;(R;(a;b))\\
 &\leftrightarrow D;((R;a);b)
 \leftrightarrow D;((X_a;R);b)
 \leftrightarrow D;(X_a;(R;b))\\
 &\leftrightarrow D;(X_a;(Y_b;R))
 \leftrightarrow D;((X_a;Y_b);R)\\
 &\longrightarrow D;((Y_b;X_a);R).
\end{aligned}
\]
Follow the prefix backwards with the events in the opposite order, moving $Y_b$ past $R$ first in the *forward* prefix for $P(b,a)$, then $X_a$. This gives $E(a,b):P(a,b)\to P(b,a)$. Fix left-associated binary composition of the links. All these heads are on single outer hom arities after suspension. In particular even the full-support test sees the whole ordinary generic cell in each case.

## 2. Why the wide calculation works

Only U and the specified exchange are needed.

1. Generic unitors, their backwards versions, and the exchange are identities by (ii). For the exchange use $I_j$. In particular $R,L,D$ all convert to $1_e$. The head over the point comparing $R,L$ now has, by congruence in its generic type, the type of the endo head on $1_e$. That head collapses by (ii). The same calculation applies to $D;R\leftrightarrow1_e$.
2. **Before specializing** the naturality head, its left face converts to $c$ by (ii) on the unitor and the temporal unit. Its right face converts to $c$ by those rules and the wide equation $c\triangleright1\approx c$. The common type converts to the type of $c$. Thus the head is congruent to the endo head on the disc variable, which is its identity by (ii). The argument works on the other side and in reverse. This is where literal equality of types would block the proof.
3. One must still handle the rebracketings. **With A**, their generic heads collapse directly by (ii). **Without A**, a generic associator need not collapse. The following detail supplies the requisite higher cell instead.

For the third step, work in the converted theory. Every rebracketing displayed above contains $D$ or $R$, each convertible to a temporal identity. A generic associator with one factor an identity, compared to the identity on the resulting two-factor string, has a local 4-cell in either direction **in the surface**. Indeed specialize first on the arity of the remaining two composable 2-discs. The two 3-terms are parallel by U and have the same strict value. Take the coherence at that converted type. The common value uses both discs, including for full support. Substitute the actual two factors. This also works if both surviving factors later specialize to identities. Use the same argument for any binary unitor at a converted identity. In matching a particular associator to this application, use congruence on its whole tuple, including the entries $h\approx e$, $X_a\approx a$, $Y_b\approx b$. Thus the two surviving arguments can be supplied as a literally composable pair. Every lift is performed before the possibly nongeneric substitution.

To see explicitly that this suffices, every vertex up to the exchange converts to $a;b$, every vertex on the other side to $b;a$, and these convert by the specialized exchange equation and wide U. A whiskered replacement of a link by an identity lifts one dimension by whiskering the comparison by the fixed factors. Identity preservation in U turns the resulting whiskered identity into the identity on the whole vertex. The successive links in a composite can be changed one at a time, using binary whiskering of 4-cells and composition. U reduces the composite of identities. No equality between two parenthesizations of three surviving nonidentity factors is used. Hence on the diagonal we get a surface 4-cell
\[
                   E(a,a)\longrightarrow 1_{a;a}.
\]
With A the two ends are even definitionally equal. This argument uses the surface rule allowing a head with a surface-typed generic type. For the A case all the equality calculations can be done using raw heads.

## 3. Separation at the very same boundary

Here is a model proof independent of the particular writing of the braid. In global dimension $n=j+2$ interpret cells as finite lists of colours, in dimension $n+1$ as colour-preserving bijections of positions, above that by identities only, and below $n$ by singletons. It is a model of the **raw** kernel. We recall the verification because a word problem in the strict image cannot separate the terms.

Project each generic Gray value to its ordinary strict value by tensor-to-product. On a tree this is a tuple recursively over the columns traversed. A strict $n$-cell uses an ordered collection of generating $n$-positions, with concatenation at the temporal cut. Use those positions to concatenate input lists, choosing any fixed order for other generic heads. A generating $n+1$-cell relates two positions. In each class joined by such cells, modulo the equalities between parallel bijections forced by $n+2$-cells, the generating transport is a string. Each strict $n$-cell uses at most one position per class, and the two $n$-faces of any higher cell use the same classes. To check these assertions, desuspend in each column of the ordinary free hom product until the positions are objects. In a tree its successive object pairs have a string of parallel edges linked by 2-cells given by the objects and edges of the desuspended column. The 2-cells force their bijections equal. An object selects just one position there. Reassembling products keeps the columns separate. Equivalently, in dimension zero use the whole connected tree as one class, then pass to disjoint classes in the individual columns at each suspension.

Give the entries at one position per class distinct temporary colours, disjoint across classes, transporting them along those bijections. Evaluate an $n+1$-head by matching temporary colours on its two boundary lists. The preceding facts guarantee existence and uniqueness. This is independent of temporary names and commutes with every recolouring. For an $n+2$-head the two bijections agree since both preserve the distinct temporary colours. Higher heads are forced. This verification is inductive on formation, using additivity of strict generating counts under substitution and evaluation of a head on its argument tuple. At $n$ use temporal order for binary composition. The chosen matching for an identity fixes every position.

On two distinct singleton colours the value of $E(a,b)$ must exchange the two positions. Recolour them alike. The underlying exchange persists, whereas the identity fixes both positions. Neither orientation has a raw filler. The final finite context has only the $j$-globe and one extra scalar. In particular the obstruction does not use an object-level Gray exchange.

### Which braid?

The problem's description by source and target does not prescribe a constructor tree. The binary writing above collapses for $A,U,I_j$. For the writing with a single unbiased five-input outer composite the answer to the **definitional** question is no, even wide. Give a term of dimension $n+1$ the sum of weights of its arguments of that dimension, plus one for an arity of five temporal $n+1$-discs. Take natural-number weights, singletons below and unique fillers above. The binary operations add contributions and identity has weight zero. The laws hold by commutativity and the unit of addition. A head collapsed by (ii) in this dimension has no $n+1$-slot, since its tag is an identity on the tree, with support of dimension at most $n$. The weight ignores the generic type, so head congruence preserves it. At every assignment this separates the five-input writing from the identity. The unbiased paste itself compares to the corresponding bracketed paste by the generic string coherence. Definitional separation of a specified spelling is different from separation by absence of a higher inhabitant.

## 4. Bounds and decision regions

For $I_0$ the two walks of the directed Gray square give the reverse 3-type by conversion. No raw reverse exists by the directed square. Through dimension two every type inhabited after conversion has an ordinary strict witness by projection. An ordinary edge path lifts by composing edges, and an ordinary 2-path lifts as a string of whiskered generating steps, fitting the intermediate 1-path writings by coherences over their flattened lines. Thus three is sharp.

Without $I_0$, for types through dimension $j+3$ when the least exchange is $I_j$, only the wide A,U equations are needed. The rank argument in the companion proves this assertion. In particular the lower bound is four **inclusive** for Q1. Combining the bounds gives the following results.

### Q2

For precision I read the two unequal cases of the stated one-step law with $k=\min(|a|,|b|)-1$ as the common cut of execution, using the iterated $k$-faces of the higher argument. For (ii) I take the axiom on the displayed application of the accepted generic coherence, including when the tuple is typed using conversion. No arbitrary untyped substitutions are used. The distinction matters in the last two negative cases. Write $J$ for the positive exchange cuts present.

| Laws, in order of precedence | Universally conservative? | Reason |
|---|---|---|
| $I_0$ present | No | Directed square, first failure 3 |
| U present | Exactly when $J$ is empty | A,U companion and §§1–3, first failure $\min J+4$ when nonempty |
| No U, A present | Exactly when $\#J\le1$ | *Associativity with one inner interchange* and the first example in *Two orders of a shared boundary* |
| Neither U nor A | Exactly when $J$ contains no $a<b<c=b+1$ | *One or two inner exchanges without unit or associativity equations*, §5 and the second example in *Two orders of a shared boundary* |

Thus the maximal sets are $\{A,U\}$, each $\{A,I_j\}$, and the inclusion-maximal positive exchange sets avoiding the displayed triples. Equivalently for the latter, start with an infinite increasing sequence of positive integers. Its first gap may be one, each later gap must be at least two. Keep exactly those sequences in which no missing positive integer can be inserted preserving these inequalities. This is a local test at the proposed insertion and the first gap. Finite sequences always allow a large new cut.

**Scope of the answer.** With the additional restriction to *kernel-typed tuples in the axiom (ii) itself*, the two no-unit negative results need another argument. Kernel substitution closure by itself is sufficient for the uses of substitution in the proofs. If “analogous” is expanded to impose exchange even at all smaller common cuts, the positive proof for arbitrary triple-avoiding $J$ uses a height condition that no longer holds. For that enlargement the no-A, no-U sets of at least three cuts avoiding the displayed triples are left open. The main answer, the sharp first failure for Q1, the no-tail result and the fallback are independent of both choices.

### Q3 and checks

For any of the positive rows use the algorithm of §8 of the A,U note. A certificate uses only finitely many laws. Collect their indices, check the corresponding positive condition and use that finite theory. This works even for nonrecursive maximal sets when laws are supplied in the proof. With explicit equality proofs the maximum over all accepted strings of bounded length is a uniform total recursive time bound. No improvement on the generic bound is established.

The companion source named *semistrict-surface-gray-kernel-braid.ktt* gives the binary path at $j=1$. The native checker accepted all 33 items including both diagonal checks. This checks raw typing. Conversion, nonexistence and the general theorems are paper arguments. The occurrence proof adapts the list argument of Response 1 and the weight invariant there. The terminal rank argument adapts Response 19 of round 3. Pinned sources for these inputs are in the A,U note.

The standalone check *semistrict-surface-gray-kernel-check.py* enumerates the orbit of each two-row disk by ordinary flips, checks the edge set and all its proper faces above the gluing cut, and checks the seam and stationary-side calculations of both overlap families. Run with Python 3.10 or later and assertions enabled. It gives 686 disks (133 with all flips at their highest common cut), 5,488 writings, 6,860 undirected edges and 64 overlap contexts. In the overlap tests the two intermediate faces are required to differ literally before the specified lower equation. This tests precisely the reason for the qualification on (ii).
