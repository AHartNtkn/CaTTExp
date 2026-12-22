# The first obstruction to translating closed binders

**Q1 fails at β on a 2-cell.** The failure occurs inside the output type of the outer β. That type contains a copy of its body and an explicit copy of the body's target. The two copies impose incompatible parameter lengths on a projection. Even arbitrarily many comparison pastings cannot repair this conflict.

**The sharp bound for Q3 is β on maps, with both displayed dimensions of η.** All dimensions of Λ, laws, inverses and the stated cone rule can be retained. The translation in §§3–5 works in every ambient dimension.

**Q1(a) has a positive answer independently of translation.** Parallel closures admit invertible comparisons in every positive dimension. **Q2 has a negative answer for independence of choices.** Two invertible repairs of the very same meeting can give parallel 2-cells with no 3-cell between them. The companion *Parallel comparisons and the dependence on choices* proves both results.

## 1. Which syntax is at issue?

Use execution order for composition and write $\beta_k$ for β on a **body** of dimension $k$. Its own dimension is $k+1$. There are two scopes in a closed output.

* A declaration names a head with parameter arguments over $P$. Its ordinary arguments, for example the model supplied to a projection, can use the formal argument slots.
* For an undeclared occurrence the canonical output closes the open occurrence over the shortest supporting prefix of the output scope. This scope includes the formal argument slots. The closed result is then instantiated. Substitution preserves every head, including its parameter length.

In particular, if an index depends on a formal slot, **no head declared over $P$ can supply that index**. Erase the proposed declaration before actual instantiation. Its index depends only on $P$, whereas the required open index contains the slot. Occurrences in the ordinary arguments do not help, since erasure preserves the distinction between the index and those arguments. The canonical occurrence is forced, with its own canonical index and no declarations of its own. This last point concerns the copy in the output, even when the separately checked body in the enclosing index has declarations.

This is the shortest-prefix output rule of the question and of the map-level problem it extends. The scope restriction matters. Copying the stored closed body verbatim into the output, or accepting a declaration parameterized by formal model slots, would be different rules.

For insertion use the syntax of Q1. One retains the input operations and their premises, recursively inserting comparisons by composition and whiskering, including structural cells for their boundaries. The proof below permits arbitrary such pastings, in either direction, even inside the body. It uses just two consequences.

1. The original β occurrences still occur with their binding scopes. Inserting comparisons cannot replace a bound sort in an index by an ambient variable or rewrite a telescope.
2. A 2-cell used in a paste occupies a cell slot with both bounding 1-cells. In CaTT this follows directly from the substitution into the pasting context. Its top variable has a type whose ends are earlier variables. The substitution supplies those ends explicitly, even for a unitor, a whiskering, or composition with an identity. The same applies in higher dimensions. We may suppress such arguments in mathematical notation only.

In particular abstracting the original subderivation into a new binder and evaluating some other body in its place would require an additional translation operation. No normal form assumption on the inserted comparisons is needed.

## 2. A forced inequality inside a 3-cell

Work over one object $A$. Here are three successive telescopes, each with just one arrow.

$$
 \Delta=(X,x:A\to X),\qquad
 D_X=(Y,y:X\to Y),\qquad
 U_Y=(Z,z:Y\to Z).
$$

Use the telescope as a subscript for the corresponding projected ∀. In the scope $A,X,x,Y,y$ put

$$
 g=\Lambda_{U_Y}(y\,{;}\,z),\qquad
 p_Y=\pi^{U_Y}_{(Y,1_Y)},\qquad
 c=x\,{;}\,(g\,{;}\,p_Y):A\to Y .
$$

Indeed $g$ has source $X$, and $p_Y$ has target $Y$. Over the generic $\Delta$ take the inner model $\tau=(X,1_X)$ and form

$$
 a=\Lambda_{D_X}(c)\,{;}\,\pi^{D_X}_{\tau},\qquad
 b=c[\tau],\qquad
 d=\beta^{D_X}_{1,c,\tau}:a\Rightarrow b .
$$

Both $a,b$ go from $A$ to $X$. Thus $d$ is a legal 2-cell body for the outer binder. At $\sigma=(A,1_A)$ form the open 3-cell

$$
 T=\beta^\Delta_{2,d,\sigma}:
  (\Lambda_\Delta d\mathbin{\triangleright}\pi^\Delta_\sigma)*\beta^\Delta_{1,b,\sigma}
  \ \Rrightarrow\
  \beta^\Delta_{1,a,\sigma}*d[\sigma].
$$

Take as the requested open term **the identity on $T$**. This forces the type of $T$ to be used by an ordinary CaTT substitution. In a presentation requiring well-formed output types at every head the failure already occurs at $T$ itself. One may also use $d*1_b$ as the body to make the inner paste explicit.

### The two routes to the same projection

Consider a proposed closed occurrence of the outer β. Let $p$ be the size of **its** parameter context, whatever ambient data it has abstracted. In its output there are then two ordinary slots $X,x$ at positions $p+1,p+2$, numbered from one. Use these names for the slots until the final substitution.

The right-hand vertical composite in the display requires $d$ at the model and its target $b$ at the same model. Inspect the occurrence of $p_Y$ in the target of $d$.

| How the target is obtained | Scope where the projection index is closed | Last required position |
|---|---|---|
| Explicit 1-cell argument $b=c[X,1_X]$ of the paste | $P,X,x$ with index $U_X$ | $p+1$ |
| Type inferred for the 2-cell argument $d$ | First close $d$ over $P,X,x$, then close the projection in its output over $P,X,x,Y,y$ with index $U_Y$ | $p+3$ |

For the first row, the telescope of the projection contains $X$ as the source of $z$. The model $(X,1_X)$ is an ordinary argument. The index needs $X$ and does not need $x$. It cannot be declared over $P$.

For the second row, the inner β index includes $D_X$ and the body $c$, which uses $x$. It too cannot be declared over $P$. Its own parameter prefix therefore ends at $x$. In its result the projection index depends on its own first model slot $Y$. Closing that index extends the prefix by one. Supplying $Y:=X$ sends the parameter list to $(P,X,x,X)$, where $P$ denotes its prefix arguments. The first row has list $(P,X)$. Supplying the outer actual arguments changes the entries of both lists and preserves their lengths.

The two projections have the same erasure and distinct closed syntax. Hence the substitution for the vertical composite fails the type check on its 2-cell argument. In particular, the proposed outer head cannot supply the typed face required by the identity.

### Why the failure holds for all choices and insertions

**Ambient factorization.** The occurrence of $x$ in $c$ and the source $X$ in $D_X$ use the outer bound variables. No substitution for parameters over the ambient context can have introduced these occurrences under the binder. Likewise $Y$ in $U_Y$ belongs to the inner binder. The same forced occurrences exist before substituting the ambient parameters, even if a parameter supplies an entire subterm independent of the binders. Extra parameters increase both positions together. The example does not rely on a preferred closure of $A$ or on choosing a small $P$.

**Inserting inside the 2-cell body.** Follow the original inner β into the copy of the translated body exposed in the outer output. At the first paste using that 2-cell, its target is an explicit 1-cell argument. If no paste intervenes this is the outer cylinder paste itself. In particular a proposed $d*J$ needs the target of $d$ **as the middle argument of that very composite**. The forced output of $d$ still contains the projection with the extra inner slot. The matching argument in the enclosing output has only the outer slots. Equality of the 1-cell expressions requires equality at the indicated projection position. The two rows apply even when that argument was a specially chosen nonminimal closure in the stored body. Erasure followed by output closure sees only its open expression.

More generally, for any extra lower-dimensional pastings, follow the projection through their pure argument tuples. The projection is still applied at the indicated sort, and its own telescope still mentions that sort. On the explicit side any undeclarable head in that position has prefix length at most $p+2$. On the inferred side the inner index still uses $x$ and the projection needs $Y$, giving at least $p+3$. If the surrounding expressions differ already on erasure, the required equality fails earlier. This covers changing bracketings, whiskering a larger piece, and pasting inside the original map expressions. Introducing an inverse through a destructor also requires the input globe, including its faces.

**Inserting outside the 3-cell.** The same argument applies to the first paste using $T$, or to its identity if no comparison precedes that use. Its substituted globe must contain its actual right-hand 2-face. A head formation rule that merely returns a raw type without checking it therefore gives no escape.

All the arguments are local to the two β rules, the projection, and syntactic equality. The index is the obstruction even with all inverse rules and the cone rule available. No assertion about nonexistence of a higher cell between already typed parallel cells is involved.

**Control calculation.** With $c=x\,{;}\,y$, the two paths both give $x\,{;}\,1_X$. The lower $\beta_a$ can be declared over all of $P$, so that its own target is the written $a$ even with unused parameters. The accompanying Python calculation constructs the two vertical substitutions $\beta_a*d$ and $d*1_b$, checking the target of each β against its explicit map argument before and after instantiation. It tests this control and the nested example for $1\le p\le64$. It models the relevant syntax and substitution only. The proof for arbitrary prefixes and insertions is the scope argument above.

## 3. The positive fragment and its representatives

Keep $\beta_1$ in both directions, η on maps and 2-cells in both directions, Λ in every dimension, the laws of all retained pairs, and the inverse operations with their laws. Use the cone rule of the question if present. We construct the translation for arbitrary derivations, including context and type formation. As usual expand admissible open substitution inferences first. Choose a representative of each judgement boundary, shared by all its uses.

Write $C$ for shortest-prefix closure, $U$ for erasure, and $I$ for the open syntax with the specified insertions. We maintain

$$
 \widehat\Gamma\vdash\widehat t:\widehat A,\qquad
 U\widehat t=I(t),\quad U\widehat A=I(A),\quad U\widehat\Gamma=I(\Gamma).
$$

The closed choices are stable under adding trailing declarations. The erased choices commute also with insertion of unused variables before a bound telescope. These are two different induction assertions.

**Low terms.** Objects and maps close exactly by $C$. Their binder data contain only objects and maps. The pure CaTT support conditions bound the dimension of the arity by that of the head. Indeed in the full case each boundary covers the arity, in the composition case the two boundaries cover the codimension-one boundaries, and induction on the pure boundary terms gives the bound. Thus higher operations cannot enter a map through a pure argument. The map and object cases of an inverse operation, if admitted, use the corresponding low globe.

Close each index over its supporting prefix and check its ordinary arguments in the actual scope. Model entry sources are earlier sorts or ambient objects. Substitution into these types selects a supplied sort or leaves the ambient object alone. Closing an ambient object before adding trailing variables gives the same written term as closing it afterwards, by induction through any nested ∀. Consequently π takes the chosen model and returns the chosen sort, and a map abstraction has the chosen weight and ∀ as endpoints. Its body is checked in the prefix with the generic model appended. No equality of closed bodies across insertions *before* that model is required.

**Pure templates.** If $D$ is a binder-free CaTT template, then $\widehat{D[\tau]}=D[\widehat\tau]$ by induction on the pure syntax. This applies to the type of each successive argument and the output. In particular any translated paste can occupy a higher slot of a pure head. The proof needs no arbitrary-depth naturality theorem.

**Available declarations.** To realize a desired written output term over the parameters, descend through pure syntax, declare its binder heads with their parameter arguments, and recurse through their ordinary arguments. The required occurrences must already have the specified erasures in that scope. An entire Λ with its bound body is available there. A projection or β with still generic ordinary model slots can have its head specified there when its index is over the parameters. Section 2 exhibits the exact limitation of this observation.

## 4. The map β and its two laws

Work over the shortest prefix $P$ supporting the whole application, **including the model**, then weaken. Use the chosen closed model telescope. Put

$$
 m=C(\Lambda c)\,{;}\,C(\pi_\sigma),\qquad
 R=C_{P,\Delta}(c)[1_{\widehat P},C_P\sigma],\qquad
 N=C_P(c[\sigma]).
$$

The raw heads $b:m\Rightarrow R$ and $\bar b:R\Rightarrow m$ use the same written faces. Declare the abstraction and projection head of $m$ at their chosen prefixes. The generic instantiated face is closed in the output scope in exactly the order $P,\Delta$, giving $R$. Both $R,N$ have literal type $C_PW\to(C_P\sigma)_j$ and erasure $c[\sigma]$.

Use $b,\bar b$ directly on equality. Otherwise fix one $j:R\Rightarrow N$ and its **literal reverse paste** $\bar j$ as follows.

* For a variable target $B$, use $H=\forall(Y,y:B\to Y).Y$. At $(B,1_B)$ let $p$ be its projection. Take β on $R\,{;}\,y$ and $N\,{;}\,y$ with the same declared abstraction $h=\Lambda_H(R\,{;}\,y)$. The respective outputs are $R\,{;}\,1_B$ and $N\,{;}\,1_B$ by declaration over the parameters. Paste the inverse right unitor at $R$, reverse β to $h\,{;}\,p$, forward β to $N\,{;}\,1_B$, and the right unitor at $N$.
* For a ∀ target use $\eta_R^-$ and $\eta_N$ with the same declared $\Lambda(R\,{;}\,\pi_{\rm gen})$. Their common abstraction is over the parameters and the erasures agree there.

Use the same heads and partners in reverse order to form $\bar j$. Every step is marked. The two contractions $j*\bar j\to1_R$ and $\bar j*j\to1_N$ are constructed by reassociating around the innermost adjacent pair, whiskering its law, and using unitors, successively outwards. Structural pairs have their cancellation by pure coherence. Every binder pair uses the same faces and the same two heads in its law. These are marked contractions and DES supplies the higher inverse data.

Return $b*j$ and $\bar j*\bar b$. For the law at $m$ paste the following chain of 3-cells, with the associativity and unit steps displayed by changes of parenthesization and identity factors.

$$
 (b*j)*(\bar j*\bar b)
 \longrightarrow b*((j*\bar j)*\bar b)
 \longrightarrow b*(1_R*\bar b)
 \longrightarrow b*\bar b
 \longrightarrow 1_m .
$$

For the other law the required end is $1_N$.

$$
 (\bar j*\bar b)*(b*j)
 \longrightarrow \bar j*((\bar b*b)*j)
 \longrightarrow \bar j*(1_R*j)
 \longrightarrow \bar j*j
 \longrightarrow 1_N .
$$

The raw law at $R$ uses the same output closure as $b,\bar b$ and declares those two heads with the common ordinary slots. In both chains the original law occurs once. The other steps account for transporting its boundary through the comparison and cancelling the introduced pair. On equality simply use the raw law. This specifies $I$ on the laws as well as on β, by erasing the displayed recipes. It also specifies the choice when a law appears as input to a further rule.

These same chains work at any dimension in an iterated hom whenever the raw pair and its laws are typed with the required faces. For any marked $j$ one can also take its DES inverse as $\bar j$ and the two DES laws as contractions. Thus the repair itself has no dimensional cutoff. At §2 the required raw face fails before these chains can be formed.

**Stability of the decision.** Scan the generic map body through pure tuples and ordinary arguments. At a binder test whether its index contains any reference to the generic model, counting under binders with the appropriate shift. The index is tested as a whole. If such a reference occurs, the corresponding head of $R$ has prefix longer than $P$, while that of $N$ has prefix at most $|P|$. If none occurs, induction on the scanned positions gives equality, since both sides insert precisely $C_P\sigma$ at the model variables. This criterion is invariant under order-preserving ambient weakenings. Both erased comparison recipes use only the common open map and its target constructor. Their erased reverses, and the two fixed law pastings, have the same weakening property. Fix one bracketing and cancellation order throughout.

## 5. Completing the induction

* **η on maps.** Declare the two chosen low faces. For **η on a 2-cell** $\gamma:f_0\Rightarrow f_1$, first translate $\gamma$. In the output use literally $\widehat\gamma$, the chosen two map η's, and the chosen $\widehat{\Lambda(\gamma\mathbin{\triangleright}\pi_{\rm gen})}$. They are available over the parameter prefix. In particular the last term contains the repaired body under Λ. Its erasure agrees with abstraction of $I(\gamma)$ whiskered by the generic projection, by weakening stability. The reverse and both laws can name these same heads and faces. No β-like specialization occurs.
* **Λ in every dimension.** Take the least prefix supporting the abstraction, including the body type. Translate the body in that prefix extended by the generic telescope. Declare the chosen abstractions of each of its proper faces, including all repeated lower occurrences. For a face $s$ the declared term erases to $\Lambda(I(s))$, exactly what the body requires. If that abstraction uses a smaller prefix, this equality follows from the erased weakening assertion applied before the generic telescope. In particular the abstraction of a repaired paste is a single head. There is no distribution of Λ over composition in this argument.
* **Cone.** Use common canonical entry sources, even when they contain binders. A model morphism for the stated telescope supplies maps on sorts and squares on arrows. The square boundaries consist of low entries, components, and pure compositions or units. Translate the squares by the term induction, preserving any required invertibility mark. Their chosen boundaries are precisely the required ones by the low and pure cases. The output uses only the selected component and the two projections at the supplied models. Their heads can be fixed over the parameters. Thus the cone, its reverse and their laws need no further insertion. For a pair of already differently written entry sources $B_1,B_2$, a model can also be transported by precomposing an arrow $B_1\to X$ with the comparison $B_2\to B_1$ constructed in the companion. The translation avoids any change of the open model by making the common choice when forming the telescope.
* **DES.** The input globe, including the marked cell, is supplied as arguments. Supply its translated globe, even when the marked cell is one of the law pastings of §4. The inverse type just reverses the corresponding boundary. DES laws use the same input, its chosen inverse and pure pastes. The invertibility premises persist because every repair uses marked cells, the mark is closed under the indicated compositions and Λ on marked bodies, and the ordinary mark rules apply to the translated arguments.
* **Contexts, types and the remaining terms.** Extend contexts in order with the translated types. Use star and translate both ends of each arrow. A variable reads its preceding declaration by end-extension stability. Pure heads use the template identity of §3 on each argument type and on the result. The open insertion operation acts componentwise in these cases.

For precision, define the erased recipes first on the formation trees, using the syntactic scan, and check their weakening property by induction. The only conditional recipe is §4. For the closed construction use dimension and then the size of the fully annotated formation tree, with the context already translated. Proper faces have smaller dimension. Same-dimensional body and argument premises are smaller trees. For η on a 2-cell the abstracted whiskering in its result has dimension two, below the dimension of the η head. For a cone the square arguments are proper premises. Law witnesses use the already chosen lower pair, and any extra structural operations are direct closed constructions. Low telescope extensions use §3. All prefix choices are stable under adding trailing declarations. This proves the simultaneous typing and erasure assertions, including when the translated terms occur in variable types.

Thus the greatest initial segment of the displayed β and η dimensions supporting Q1 has bounds $(1,2)$. Allowing $\beta_2$ breaks it even without η, laws, cone or DES. The first failing head is of dimension three. Taking its identity raises the ambient dimension to four only to force an explicit check of its returned type.
