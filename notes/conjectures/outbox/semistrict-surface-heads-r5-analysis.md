# R5 · Two independent comparisons for FULL

**Q1 is false at dimension 1, already over the empty context, for both (a) and (b) of the correction at d5173a0d.** One use of U in a FULL body suffices. The two maps being compared will be points of a lax limit. A second lax limit turns their distinguishability into failure of existence of a map. There is no mismatch of marks.

I use the raw soundness supplied in §3 item 8 of the question, specifically its interpretation by the stated universal constructions. I use it once, on an ordinary marked initial model and two diagrams of parallel arrows. The three negative sequents alone would be a weaker input. No soundness of conversion, completeness of the interpretation, or interpretation of arbitrary new binders is needed.

**Q2.** The problem is the independent choice of FULL's comparison back to a map into the subobject. Section 5 gives the local triangle that removes this example. Section 6 gives a stronger sufficient change to FULL with a conservativity proof for the whole signature. The distinction matters. Universal properties of objects alone do not imply coherence of chosen witnesses. Q3 is conditional on not settling Q1.

## 1. The closed type

Write composites in execution order. Use the legal positive telescope

\[
 D=(X:\star,\ a:\top\to X,\ s:X\to X\ {\rm inv},\
                    r:s\Rightarrow s\ {\rm inv}).
\]

Both ends of the marked operation are pure. The marked cell has the earlier operation itself for each boundary. Put \(M=\mu D\), with generic entries \(z,S,R\). Thus \(z:\top\to M\), \(S:M\to M\) and \(R:S\Rightarrow S\), the last two marked by BREP-mark. In particular \(z=\Lambda a\). Define over \(x:\top\to M\)

\[
 t(x)=x\,;\,{\rm rec}_{(M,x,1_M,1_{1_M})},\qquad
 c_0(x)=1_{t(x)},\qquad c_1(x)=1_{t(x)}\,;\,1_{t(x)}.
\]

Here rec is the leg at the displayed model. Its source is \(M\). Both bodies are marked for every point, just by the coherence test. U on the globe of a map, followed by substitution, gives \(c_0\approx c_1\). The apparent redundancy in \(t\) is useful in §2.

Let \(F_b={\rm Full}(M;x.c_b)\). For each choice suppress \(b\), and write the FULL rules as

\[
 i:F\to M,\quad jh=\langle h\rangle,\quad
 e_h:(jh);i\Rightarrow h,\quad d_f:j(f;i)\Rightarrow f .
\]

Use \(f=jz,\ m=f;i,\ n=jm\). There are **two** marked cells
\[
 E=e_m,\qquad H=d_f\mathbin{\triangleright}i,\qquad
                 E,H:n;i\Rightarrow m .
\]
Take the following marked loop on \(z\), restoring the index on the output.
\[
 \delta_b=(e_z^{-l};E^{-l});(H;e_z).
\]
These are literal boundaries. No triangle relating \(E\) and \(H\) occurs in FULL. Congruence, including in the parameters of the comparison heads, gives \(\delta_0\approx\delta_1\).

For \(P,Q:\top\to C\) write \(U(P,Q)\) for the unmarked limit on two objects and two parallel arrows, evaluated at \((\top,C,P,Q)\). The four entries of a cone from \(W\) are \(w:W\to\top,\ y:W\to C,\ u:y\Rightarrow w;P,\ v:y\Rightarrow w;Q\). For a loop \(d:P\Rightarrow P\) put

\[
 B(d)=\Lambda(1_\top,\ 1_\top;P,\ 1_{1_\top;P},\ 1_\top\mathbin{\triangleleft}d)
       :\top\to U(P,P).
\]

Set \(p_b=B(\delta_b)\), \(V=U(p_0,p_1)\). The counterexample type is
\[
                         \boxed{\top\to V}.
\]
All of this is raw. In the surface theory \(p_0\approx p_1\), so \(B(1_{p_0})\) at \(\top\to U(p_0,p_0)\) converts to the boxed type. At dimension zero the only type is \(\star\), inhabited by \(\top\) even in the empty context.

## 2. Freedom of the raw comparison

Here is a substitution issue that would invalidate a simpler independence argument. Assigning different values at two distinct **closed** expressions is insufficient. They might both be substitutions into a single generator with parameters. We will change a whole component of the family of raw comparison generators.

Index FULL instances \((L;x.c)\) over all contexts by ambient reindexing. Join each index to each of its substitution instances, and take undirected connected components. The following facts hold on the component of \((M;x.c_0)\).

1. The ambient object is literally \(M\).
2. The body is an identity on a map, and the component does not contain \((M;x.c_1)\).

To prove both, use the larger family whose bodies have the pattern
\[
 1_{\,x\,;\,{\rm rec}_{(Y,x,u,v)}} .
\]
Here the recursor is for a single bound sort \(X\), then an unmarked operation \(a:A\to X\), a marked \(s:X\to X\) and a marked \(r:s\Rightarrow s\), with target the single sort \(X\). Take \(A\) independent of \(X\) and otherwise leave \(A,Y,u,v\) unspecified. The pattern is preserved **and reflected** along each well-typed substitution. In fact the occurrence of the fresh \(x\) at the point entry pins down the recursor node and all nodes above it, including the identity and composition. An outer variable cannot be replaced by anything containing that \(x\). The left factor is pinned down in the same way. In the recursor index the bound variables \(X,s\) are fresh in turn, so an outer substitution cannot produce any of the indicated bound-variable endpoints or the target sort. Telescope lengths, marks and the one-object target shape are fixed. This argument uses capture-avoiding substitution on the full argument lists, before any conversion. It works for a substitution from a larger context too.

Independence of \(A\) from \(X\) is preserved and reflected because the new \(X\) cannot occur in any replacement for an outer variable, and no node containing it can disappear. Typing the point entry forces \(A=\top\) and \(Y=L\) literally. Hence the telescope is \(D\), and typing the left factor at the domain of the recursor forces \(L=M\). The outer vertical composite in \(c_1\) excludes it. This proves the claims.

The use of components is a metaproof about free generators. No binder tests a body, computes a result type from its spelling, or exposes the component as data. All terms of §1 are ordinary instances of the rules in the question. One can partition the indexing presheaf into the indicated component and its complement **before** giving the following two assignments of terms to the same raw rules.

## 3. A second reading of any raw derivation

Form a closed marked automorphism of the identity and its action on any \(h:W\to M\).
\[
 A=\rho_S^{-l};((R\mathbin{\triangleright}S^{-r});\rho_S),
 \qquad
 T_h={\rm ru}_h^{-l};((h\mathbin{\triangleleft}A);{\rm ru}_h).
\]
Here \(\rho_S:S;S^{-r}\Rightarrow1_M\) is DES and \({\rm ru}_h:h;1_M\Rightarrow h\) is the right unitor. Thus \(T_h:h\Rightarrow h\) is marked by ordinary inverse and whiskering rules.

Read raw syntax recursively, leaving variables, pure coherences and the head rules unchanged on the recursively read inputs, with the following one exception. On the component in §2 read \(d_f\) as
\[
                       j(T_{f;i})\,;\,d_f .                       \tag{1}
\]
The right side uses the already read parameters and the original output constructors. Do not iterate the assignment on inserted syntax. The lifted loop is based at \(j(f;i)\). Its boundary premise holds because the property is an identity, and FULL's last sentence marks the lift. Hence (1) has precisely the required type and mark. All other \(d\)'s retain their original reading.

For precision, the induction justifying this use of the raw rules is as follows.

* First commute reading with simultaneous substitution, lifting substitutions through the binders. In the exceptional case the same clause is used on both sides by the component argument, and the inserted expression is a fixed template in the translated inputs with closed \(S,R\). This proves the substitution equation by structural induction. The decision of component is always on the input side.
* Read contexts in declaration order and a tuple in that order. The substitution equation gives the exact type of each next entry. Pure arities and their tests are unchanged. Marks of coherence applications persist since an argument formerly marked remains marked, and adjoining more inverses preserves invertibility. DES applies to the translated marked input. Translate an evidence tree node by node, using the same monotonicity at its coherence steps.
* In FULL, the formation, point, inclusion, lift, \(e\) and higher lift comparisons retain their templates. The comparison for a lifted cell uses \(e\) on the boundary maps. It does not identify \(d_f\triangleright i\) with \(e_{f;i}\). The separate rule with conclusion \(d_f\) is exactly the case checked above. The written final-factor premises of FULL and SUB persist because no map constructor is replaced. Reindexing the property at a point commutes with reading. SUB's component premises, the groupoid witness and all its marks are transported on the very same diagrams.
* The BREP and DESC shapes are built on head-free diagram syntax. Every chosen pure term is fixed, and application to the actual diagram commutes with reading. Bound sorts, polarity, sources, targets and marks are preserved. The change inside a parameter replaces a 2-cell by a composite with the same translated boundary. It introduces no new free variable, no new fixed object at a sort position and no change at a pure diagram head. Generic-model operations, cone and transfor entries, strong comparisons, restriction, lift data and their mates are read componentwise. This also applies recursively to the hom data of Fib. In particular one need not compare two choices of \(\Pi\). In the higher rules the named structural maps, \(\Lambda,\pi,\beta,\eta\) of BREP, restriction and gluing are unchanged constructors. Their required cylinders and coherences are the same rule instances on the read data. None has a prescribed side which inserts the exceptional FULL comparison on its own. If a term using that comparison is supplied as data, its occurrences on the substituted sides are read by the substitution equation.

This is induction on raw rule instances, including their mark premises. It does not claim that a translation preserves a surface conversion. Nor does it posit any stability under *change of body by U* for the raw choice (1). The actions discussed in §1 of the question are properties to prove. They supply no extra equations in §2.

There is also a semantic way to see the freedom in (1). On this component the full subobject is the entire object. In the ordinary full-inclusion interpretation take inclusion, lifting and \(e\) to be identities there. The comparison from lifting back to \(f\) can be the identity, or the automorphism induced by \(A\) at \(f\). The latter is natural by whiskering the invertible transformation of the identity, including on higher cells. Inverse laws for that comparison separately still hold. This explains why merely supplying naturality in maps and separate inverse laws would miss the triangle.

## 4. Separation, including both corrections to DESC

Work in the standard raw interpretation of §3 item 8. Take \(G=B(\mathbb Z/2)\), the one-object groupoid. There is a model of \(D\) at \(G\) with the unique point, identity endofunctor, and natural automorphism of the identity with value \(1\) in the additive group. Write \(J:M\to G\) for the interpretation of recursion at that model. These are semantic tests, with no new constants in the type.

For any point \(h\) of \(M\), the loop \(J(T_h)\) has value \(1\). Indeed the strong recursion square for \(S\) identifies \(JS\) with \(J\) (here \(JS\) denotes \(S;J\)). Its compatibility at \(R\) identifies the image of \(R\) through that square with the specified natural automorphism at \(J\). Evaluating at any point gives \(1\), since conjugation does nothing. Whiskering \(R\) on the right by \(S^{-r}\) still gives \(1\) after \(J\). To see this, the same square and \(S;S^{-r}\simeq1_M\), or its other inverse law up to equivalence, give \(J S^{-r}\simeq J\). The remaining factors in \(A,T_h\) are conjugations. This calculation uses the ordinary initial-model interpretation of the generic marked entries. It does not require an equation for a syntactic recursor.

For a point of \(U(z,z)\), project to its cone \((w,y,u,v)\) and put
\[
                    I=J(v)-J(u)\quad\text{in }\mathbb Z/2 .
\]
The two arrows have the very same endpoints. Use the same composition identifications for both. This value is constant along **every directed arrow** of the limit. The two comparison squares, after \(J\), give equations in a groupoid with only identity higher cells. Both labels change by the same target contribution from the change of \(w\) through \(z\), minus the same source contribution from the change of \(y\). Subtraction cancels both. This argument also applies to an isomorphism of cones. In particular the full \(\beta\) comparison gives \(I(p_b)=J(\delta_b)\), with the harmless common unit identifications understood.

A point of \(V\) forces \(I(p_0)=I(p_1)\). Its two legs give arrows from one point to the two points precomposed with the same \(w:\top\to\top\), and \(w\simeq1_\top\). This explains the use of the second limit. Merely exhibiting unequal loops would only have given a higher-dimensional obstruction.

Suppose a raw inhabitant existed. Read it both identically and by §3, then interpret both raw derivations in **the same** model. Under the second reading the only changed part of the displayed target is \(d_{f_0}\) inside \(\delta_0\). The inserted factor projects to \(j(T_m)\triangleright i\). The FULL comparison on the lifted cell says precisely that its projection followed by \(e_m\) agrees up to an invertible cell with \(e_m;T_m\). Hence its label after \(J\) is \(1\). Whiskering distributes over composition up to the usual invertible comparison, which becomes equality of labels. Thus the two readings force
\[
             J(\delta_0)=J(\delta_1),\qquad
             J(\delta_0)+1=J(\delta_1).
\]
Impossible. No assumption on the original value of either \(d\) was made.

**Scope of the correction.** For (a) the raw induction uses just the object and arrow parts of DESC and their higher morphisms. For (b) write a bar for reading. At *every* higher index the new map has the following read type over \(\overline{\gamma(y)}\).
\[
 \overline{E_v}:
 \big(\overline{\gamma(x)}\otimes D^{d-1}\big)
       \times_{\overline{\gamma(x)}}\overline{E_x}
       \longrightarrow \overline{E_y}.
\]
Indeed the tensor with the fixed walking cell here is the same fixed cylinder construction on the read parameter, its projection is read along with it, and the pullback is the same limit construction on the two read maps. Restricting along a face and forming the map to the base commute with reading by the substitution equation. The boundary data therefore have exactly their required types by induction on the index. The marked comparison at a marked variable uses the same factorisation through the read distinguished lift, with the same parity choice, so the mark and all conditions on morphisms persist. This keeps the lax base direction and the cartesian fibre direction separate. No tensor of two variable objects has been introduced. Thus the argument applies to both corrected signatures with the stated raw soundness input. It neither relies on the withdrawn rule nor independently proves the semantic descent theorem.

All choices allowed in the question work. The induction fixes every chosen pure term, and the only limits observed here are on graphs, where the equations used are the two individual arrow squares. Higher comparisons in the target groupoid can only witness equality. Neither the finite computation below nor a claim of uniqueness of all possible actions is the source of non-inhabitation.

## 5. The local repair

Require a marked triangle
\[
               (d_f\triangleright i)\ \Longrightarrow\ e_{f;i}
\]
with its higher compatibilities, or specify \(d_f\) by full faithfulness **over** that comparison. With the triangle each \(\delta_b\) is joined to \(1_z\) by a marked 3-cell. Replace \(H\) by \(E\), associate, and use the two DES left inverse laws and unitors. In the cone defining \(B\), use identities at the objects, the unit squares on the first leg and this whiskered 3-cell on the second, with the unit comparisons on its sides. By \(\beta\) and \(\Lambda\) on cells this joins \(p_b\) to \(B(1_z)\) invertibly. A cone for \(V\) now uses the identity first leg and the resulting comparison from \(p_0\) to \(p_1\) whiskered by \(1_\top\) on the second. This is a raw solution of the particular type.

No FULL or SUB written-factor test was used to obtain a property mark. Even for \(m=f;i\) the property is already marked. The defect concerns the *choice of a comparison*. Its premise is available in both presentations. The conditional question about a failure solely from a written mark rule therefore does not arise. The triangle alone is not my sufficient hypothesis for global conservativity.

## 6. One sufficient FULL rule change for the entire conservativity question

Here is a deliberately strong option if an unconditional **return theorem** is wanted. It changes the scope of FULL. It is a relative fullness rule for the **contextual model** (so it also applies to choices of operations), in addition to ordinary full subobjects of individual objects. It has a cost in new generators. Whether the local triangle by itself suffices globally is left open. A smaller surface-only alternative at the end leaves the raw signature alone.

### The base of the relative rule

Fix a split algebra \(P\) of the rule presentation in which the requested word and coherence equations hold strictly. Here is a precise way of specifying the base, including an option that makes no choice of a semantic strictification theorem.

* Use sorts for contexts, substitutions, types, terms with boundary, and the auxiliary data of the rules. Interpret telescope extension and substitution strictly. Interpret a rule with inputs as an operation on those data wherever its premises hold, with the specified boundary. Keep auxiliary relations such as marks and admissibility as predicates. Include the pure arities and computed diagram operations, with the chosen terms of this instance of the question. For rules with syntactic side conditions one may index operations by the admissible shapes, with the formal parameters as slots. Require every instance of the original rules to be valid on interpretation, including under extension by arbitrary interpreted parameters. Require the sorts of types to be star and globular arrows with their displayed faces. One can equivalently use sorts of parallel boundaries in each dimension.
* Impose (i) and (ii) as equations at their generic arities, and their substitution instances. All operations are functions on their inputs, including the bound data of binders. In particular all instances of surface equality have equal values. Do not add a general rule identifying terms with the same strict Gray image. To handle the raw-expression convention for congruence, take the equational part on scoped expressions **before** restricting to defined tuples. In particular, impose equality at defined endpoints of a congruence derivation even if an intermediate expression is undefined. This convention also applies after plugging formal parameters into such a derivation.
* For a uniform syntactic choice take the **presented algebra**. Use formal applications of the operations of this many-sorted presentation, with the structural substitution laws. Close the domains and predicates under the rule implications and take congruence by the stipulated equations, simultaneously. More explicitly, start with the nullary data and variables in extensions, add an operation value on each tuple in its domain, add required boundary and substitution equations and predicates, identify outputs on identified inputs, and repeat to the least closed system. Concretely one may keep a sort of scoped codes for each degree with total syntactic substitution, and predicates recording which codes are actual cells at which boundaries. Equations on codes are closed under all operations and substitution, predicates under passage to equal codes. A code at two boundaries forces equality of the boundary tuples, by the functionality rule for source and target. This is a simultaneous positive closure on codes and judgements. Take classes of defined codes. This is the term construction for partial operations with specified domains. Equality here is sorted, including equality of the boundary indices of identified cells. A context is a list of extensions, and an arrow type is a boundary tuple, so identification of boundaries entails componentwise identification. Auxiliary data given by whole towers may be treated as compatible families, closing under the corresponding family of premises. Use a larger universe if needed. The construction only uses the **old** operations. No judgement of inhabitation in the new theory enters this specification.

All that will be used about \(P\) is rule interpretation, strict equations, and a generating set for its globular cells over each context. Use as generators the operation outputs other than identities, binary compositions and whiskerings, including primitive coherence applications and all binder outputs. Include variables, which already have lifts. Take applications with their arguments, including reindexed applications. In the presented algebra these generate under identities, binary composition and whiskering. Indeed push substitutions into arguments, then decompose the outer word operations. Equivalently use any generating set with this property in a chosen split base. Generators are needed for objects too.

### The additional FULL clauses

Maintain the evaluation \(q\) of raw syntax in \(P\). Add the following ordinary heads, with raw context of declaration \(\Gamma\) as arity. Applications elsewhere always take actual raw substitutions into that arity.

1. **Lift generators once.** Over \(\Gamma\), for a generating cell \(g\) over \(q\Gamma\), take **one** representative with value \(g\). For an object its type is \(\star\). In positive dimension use one chosen raw globe for its boundary with the specified values, constructed below. Reuse an existing representative when available. There is no requirement to represent a generator at every presentation of its boundary.
2. **Fill the fibres.** For literally parallel raw \(u,v\) with \(q u=q v\) over \(\Gamma\), give a marked comparison \(u\to v\) over \(1_{q u}\). Include the object case. Repeat in every dimension.

The new heads have the indicated values under \(q\), extended by substitution. The comparison mark is valid because its image is an identity. Generator lifts need no mark. They have no reduction or conversion rules. One can freely attach them in stages, using a separate ordinary symbol for each declaration. Do not treat an arbitrary change of a symbol's *declaring context* as a new equation between symbols. Congruence on its argument tuple is the ordinary head congruence of R5. Once an arity is available, the construction below makes its declarations in increasing cell dimension. Iterate over newly available raw contexts and parallel pairs. Every finite request appears at a stage, and the assignments extend the previous evaluation. This also describes the schema without requiring decidable equality or a search for existing representatives.

This is the generating-set version of asking that the projection be surjective on generators with contractible fibres. Clause 2 alone would miss operations on bound presentations with no raw instance. Clause 1 alone at one boundary gives no way to prescribe another boundary. Neither clause is a type conversion rule or asks whether a specified raw type has a surface inhabitant.

### Proof of return

First, a raw cell over \(a\) can be put at **any** prescribed raw boundary over the boundary of \(a\). Starting at dimension zero correct its source face by precomposition from the requested face to the existing one, and its target face by postcomposition in the opposite direction. At step \(i\) the \(i\)-faces are literally parallel to the requested faces because lower faces have been corrected. Use clause 2 for these comparisons. Whisker at cut \(i\), using temporal products at the top and identity padding as appropriate in a hom. The globular boundaries of these operations retain the corrected lower faces. The value stays \(a\) by strict units, including the whiskerings by identities. Continue to the top. This uses no interchange equation and no reflection of marks.

Induct on dimension over a fixed raw context. Objects have representatives by clause 1. Given the assertion through dimension \(n-1\), represent a desired \(n\)-boundary by choosing its lower faces in order, representing both faces at each stage at the same already chosen lower boundary. This justifies the choice in clause 1 for dimension \(n\). Get representatives for general \(n\)-cells by induction on a generating expression. For a product or whiskering, choose a single raw presentation of its common lower interface by the lower-dimensional assertion. Correct the operands to that interface by the preceding paragraph, choosing the remaining faces over it in increasing dimension. Apply the ordinary raw product or whiskering. Identities use the already lifted base. A generator uses its one lift. Finally correct to any prescribed raw boundary. In this induction corrections of an \(n\)-cell use only clause 2 on faces of dimensions **below** \(n\).

Now interpret a converted derivation over a raw context with raw goal in \(P\). The new heads have the assigned interpretations with exactly the interpreted boundaries. In the presentation by codes, expand a new head in a scoped expression by its chosen value code with the argument list substituted. This commutes with substitution also on the intermediate expressions of an equality chain. The new heads occur only as arguments in instances of (i) and (ii), whose generic pairs are pure. Thus the original equations suffice after expansion, including for congruence under the new heads. All original rules hold there, and conversion preserves the interpreted type by the equations and congruence. The resulting cell has as boundary the values of the actual raw goal. The preceding construction returns a raw term at that very goal. This proves conservativity for the enlarged raw theory, for all finite contexts and degrees, with the original unrestricted surface congruence. The proof treats either corrected DESC in exactly the same way. For the example above the two loops have equal values, so clause 2 directly supplies their missing comparison.

**Cost and limits.** This extends FULL to the level of models and can require infinitely many symbols. It guarantees return relative to the enlarged raw theory. It does not prove that this enlargement is conservative over the original raw theory (the example proves it cannot be), or that the usual weak semantic model admits a split interpretation satisfying the strict equations. With the presented base, any strict model of the presentation receives its evaluation, so the added operations remain interpretable in every such model by composition. No assertion of non-degeneracy is inferred just from a formal quotient. If changing the surface instead is acceptable, the much cheaper established policy of §3 item 2 is to allow conversion with all heads and bound bodies opaque. That policy has return over the original raw theory but changes the requested congruence.

## 7. The fallback fragment also fails

There is a shorter example in a nonempty context for DES, empty-bound-context BREP and FULL alone. It has an elementary model proof independent of §3 item 8. Use the context \(L:\star,\ z:\top\to L\) and take
\[
                   c_0(x)=1_x,\qquad c_1(x)=1_x;1_x .
\]
Use the rest of §1 literally with \(L\) for \(M\). The property is always marked. The substitution component of the first index consists exactly of bodies \(1_x\) at arbitrary objects. The identity node over a bound variable is both preserved and reflected, and every such index is an instance of the one at a variable object. Again the other composite is outside it.

Here are details of a model for this smaller raw theory.

* Use small groupoids, functors, natural transformations and only identity higher cells. Interpret contexts by assignments of the displayed data. Variables above dimension two require equality of the already parallel faces. A declared mark on a functor requires an equivalence. Interpret ordinary coherences through the strict 2-category. Equal-image coherences go to identities, operations to the indicated pastings. This respects the Gray criterion by the strict projection. An inverse test with marked inputs gives equivalences at dimension one and all higher cells are invertible. Choose adjoint equivalence data once for each equivalence, and actual inverses of natural isomorphisms. This validates DES and finite evidence.
* For an empty-bound-context limit use the groupoid of the specified cones from the terminal groupoid. An object consists of the vertex entries and the leg isomorphisms satisfying the equations at the 2-generators. An arrow consists of a tuple of isomorphisms on the object entries commuting with the leg isomorphisms. It is invertible componentwise. In a strict 2-category the prescribed pure cone images evaluate to the pastings of these leg isomorphisms, by induction over the diagram terms. Thus a higher generator beginning in dimension two asks for equality of its two pastings, then only identities. Similarly in the transfor shape the first new components are the vertex isomorphisms and its next components impose exactly those commuting squares. A second transfor requires equality on the vertex isomorphisms. Above that everything is forced. This follows also by dimension counting in the displayed tensor generators, projecting Gray interchanges to strict interchange. It works for all the permitted filler choices. Marks on positive-dimensional diagram variables impose no extra restriction on the cone components, all of which are isomorphisms or higher identities.
* A functor from \(W\) to this groupoid is exactly a cone of functors from \(W\), by evaluation at objects and arrows of \(W\). A natural transformation is exactly a transfor by the same evaluation. This gives \(\pi,\Lambda\), strict comparison identities including on all cells, and naturality by precomposition. For the empty diagram choose the terminal groupoid. The strong-model comparison for the empty bound context is trivial.
* For FULL take the actual full subgroupoid on the points where the interpreted property is invertible. There is no need for repleteness here. Written composites ending in the inclusion land in that subset literally, with any indicated bracketing. A qualifying map factors by restriction of its codomain, since the generic point premise holds at each object. All transformations between such maps lift unchanged. Use identity comparisons for \(e\) and for the lifts. With literal subsets and restricted codomains \(j(f;i)=f\).
* For the independent comparison \(d\) choose the identity except on the first component above. On it choose the following natural automorphism of the identity of \(L\), evaluated at the functor \(f\). At an object \(b\), if the centre of \({\rm Aut}(b)\) has exactly two elements, use its unique nonidentity element, and otherwise use the identity. Conjugation along every arrow identifies these centres and preserves the choice. Thus this is natural, even under isomorphisms of groupoids. It gives an invertible comparison at every \(f\), natural under precomposition and along transformations of \(f\). Separate inverse laws hold strictly.

The assignments commute with substitution by evaluation. In the last clause this follows from the split into substitution components just proved. This is a choice of values for the given independent generators of the free raw rules. In particular there is no syntactic test in either property, and the **types** of all outputs are the original templates. No term can use the model's choice procedure as an operation.

Evaluate at \(L=B(\mathbb Z/2)\) and its unique point. Now \(\delta_0\) has value \(1\) and \(\delta_1\) has value \(0\). The difference of the two leg labels is invariant exactly as in §4, here with \(J\) the identity. So \(V\) has no point. This proves the negative answer at dimension one also for Q3. The groupoid model is used only for the fragment. It would be invalid to infer non-inhabitation for a larger signature just from non-inhabitation in this model.

## 8. Checks

The companion file `semistrict-surface-heads-r5.ktt` checks the closed construction, the marked input to the twisted lift, its output boundary, the original diagonal and the expected raw type mismatch. The twist template is checked with \(S,R\) abstracted as marked parameters of exactly their generic types. The native slice at the time of writing does not implement the R5 mark propagation through FULL on cells. The inference in (1) uses the explicit last sentence of FULL. The failed diagonal alone would prove nothing about other raw terms.

Run `kcheck semistrict-surface-heads-r5.ktt` and `python3 semistrict-surface-heads-r5-check.py` from the directory containing the files. The finite check enumerates the groupoid calculation and exercises reindexing of the two patterns. The substitution and dimension inductions above are the unbounded arguments.
