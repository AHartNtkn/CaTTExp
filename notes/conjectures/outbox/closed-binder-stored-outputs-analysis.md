# Stored outputs for closed binders

**Q1.** Use Position with literal closed interfaces. Without declarations the usual closed shape conditions suffice. With declarations there is an exact local system of equations on the stored terms. Erasure alone is insufficient, even for a single declaration. **Stored with (U) fails even without declarations**, at β on a map.

**Q2.** There is a substitution-preserving section of erasure for the positional rule. It needs **zero comparisons**, in every dimension. The key freedom in the question is that the parameters can be a context $P$ with a substitution $\rho$ into it. To translate, abstract the ambient parts of an already translated body, sharing parameters only as forced by typing. The companion *Choosing the parameters of closed binders* proves this, including the treatment of marked arguments and the construction of the declarations. Thus the fallback in Q3 does not arise.

These are results for the signature in the question. In particular conversion is literal, all the arguments of a coherence are present, and the bound model variables have no mark requirements. A restriction to initial segments of the actual ambient context **for the translating occurrences themselves** would change the problem. The shortest-prefix conventions in the question govern the computation of an output.

## 1. A unique lookup can be wrong

Use $S=(X,x:A\to X)$ and write $U=\forall S.X$. In the context $A,Z$ of two objects let $U_1$ and $U_2$ be the applications of its heads over $(A)$ and $(A,Z)$ to the respective variables. Extend to
$$
 P=(A,Z,f:U_2\to A).
$$
Use $S$ itself as the bound telescope, weight $U_2$, and store $c=f\,;x:U_2\to X$ with its actual type. Take **no declarations anywhere**. Apply map β to $(A,1_A)$.

* The index is typed. The only written representative of $U$ in its dictionary is $U_2$, including in the tuple of the composition. The copies of the composition also agree. There is no π in the dictionary. The argument telescope is $S$.
* The generated abstraction has the stored weight and body. In its own dictionary $U_2$ occurs as the weight. Its output is $U_2\to U_2$ by reuse of the weight at the generated result object. The outer template likewise writes $U_2$ at the middle object of the composite.
* The generated projection has **only** $S$ and the sort selector as own data. Its open index needs $A$ alone and contains no occurrence of $U$. Its prefix therefore ends at $A$, even with the extra prefix rule. Its own dictionary has no $U$. It returns $U_1\to X$ at the formal model.

Every lookup in these indices satisfies (U). In particular the generated indices themselves pass. The application is accepted, but its composite face supplies a projection out of $U_1$ where one out of $U_2$ is required. Supplying the actual model preserves that disagreement. The example refutes inheritance even at an object which the outer dictionary knows **uniquely**. The additional prefix rule examines the projection's telescope, while the offending object occurs in its **result**.

## 2. Position made precise

Use levels, or identify expressions up to renaming of bound variables. Ignore the unused tag and declaration variables when taking scopes. A stored term includes its entire closed application tree. In particular, a parameter argument that disappears on erasure still counts for support.

Use the following conventions for the positional templates.

1. A model block is the stored $\Delta$. Give each block its own renaming from $\Delta$. A copy at a model is ordinary closed substitution for that block. In particular the second model in a cone starts again at the first sort of $\Delta$. Use the displayed square types of the question, with these substitutions and the actual component variables. All other own arities are empty or the specified input globes for inverses.
2. Copy weights, cells and all their faces from the indicated positions in the tags. To generate a head use the corresponding sublist of data, making the tag of a face from that face and its type. Take the shortest prefix supporting these **closed** data, including their types, instantiate by the prefix variables and use no declarations in the fresh index. For η's new body, first form the generic projection by this rule, then the pure whiskering with the stored cell, then its abstraction. Use the same construction for its faces. Inverses take their input globes explicitly.
3. Allow exactly the declaration operation in the question at depth zero of the output. It replaces the head and parameter tuple at that position and retains the node's own arguments, recursively decorated. The traversal is of the open template. In a copied application, inherited parameter arguments belong to its head specification, not to the open ordinary argument list. Placeholders inside a copied tree leave the corresponding written data alone. Declarations have no effect inside a generated index. A declaration of the enclosing head supplies that entire index. Check erasure before instantiating any ordinary slots.

In particular generating a projection and generating its source separately use literally the same $\Delta,j$. Shortening twice to the support of a sublist gives the same answer as shortening directly. No weakening or substitution enters a closed label.

As usual require the indicated copies to be defined in their scopes. In the ordinary closed shape convention, ambient sources, $W$ and the η input are over $P$ already in closed syntax. For example, an extra unused argument equal to a bound sort can prevent a purportedly ambient term from being copied over $P$. Testing independence just on erasure misses this. Section 4 gives the exact criterion for raw templates, including when an override supplies a head in place of a default.

### Default instances

For a fixed written telescope let $B$ be the default ∀. Require the body's actual bottom type to be $W\to X_j$, and the η input's to be $W\to B$, with closed equality. For a higher cell this refers to its common bottom boundary. These tests and ordinary index typing suffice without declarations.

Indeed the projection at a formal model $s$ has type $B\to s_j$. Write $F(d)=\Lambda d\mathbin{\triangleright}\pi_s$ and $G(d)=d[s]$ using composition on maps. Both send a globe of bodies to a globe on $W,s_j$. For $G$ this is the substitution lemma. For $F$ first induct on dimension in the abstraction rule. The two abstractions in its type are the ones constructed separately from those faces, by the prefix observation above. Whiskering then has the specified globular boundaries by its pure template.

For clarity, at stage $i$ of the β recursion on $d$ of dimension $n$, the two cells $L_i,R_i$ agree below dimension $i$. For $i<n$ their $i$-ends are respectively
$$
 (L_i(s_i d),L_i(t_i d)),\qquad
 (R_i(s_i d),R_i(t_i d)).
$$
Here the functions on the right use the same initial $i-1$ cuts. This holds first for $F,G$. At cut $i$ the required connectors are exactly the already constructed β's on $s_i d,t_i d$, from the indicated $L_i$ to $R_i$. The new common ends are $L_i(s_i d),R_i(t_i d)$. Higher faces commute with this cut by the boundary formula for the fixed composition, with the same connectors by globularity. This proves the invariant and finally parallelism. All claims are about written terms, including the tuples of the pure operations. No associativity conversion is used.

For η use $F(d)=\Lambda(d\mathbin{\triangleright}\pi_{\rm gen})$, $G(d)=d$ and the same argument through cut 1. Here the endpoint test at $B$ types the generic whiskering. For cones the two projections have common source $B$, and $h_j:s_j\to t_j$ is precisely the missing map. The two arrow entries of each square have sources $s_l,t_l$ or the same ambient object. In the latter case the right side is simply the second entry. This proves formation of the entire morphism context, including arrows unused in the output.

The reverse heads swap the same faces. Generating the two heads in a law gives exactly these boundaries by the same prefix observation, so the composite and identity are parallel. An inverse reverses its supplied globe and its contractions use that globe and the corresponding inverse. The syntactic mark is tested on the given cell, with Λ inspecting the body at the supplied parameters. Equivalently one can run the stated syntactic mark rules on erasure. Marks persist under typed substitution by induction on the mark rules. This proves default presupposition by substitution of the arguments in each generic construction. It also proves that no inheritance hypothesis about dictionaries is needed.

## 3. Why an extra check is necessary

If Position checks only open shapes, take $P=(A,Z,f:A\to U_2)$, $S$ as above and η on $f$. The default object is $U_1$. The generic projection cannot compose with $f$, and the written $f$ cannot occupy the prescribed face at $U_1$.

Even with the default endpoint test, allow an erasure-only declaration. Use $P=(A,Z)$, $S$, $W=A$, body $x$ and map β. Declare **only the middle object** of the composite to be $U_2$. It is a well-typed declaration over $P$ with the required erasure. The generated Λ and π still meet at $U_1$. The explicit object argument of the composition is wrong. This example also applies to Stored with (U). Thus with declarations the check must cover occurrences inside the tuples of pure heads. Conversely it would be too strong to require every chosen term to equal the default. For example one can consistently change that object and both adjoining endpoints.

## 4. Exact local condition for either computation

Here is a way to state the **weakest** check as equations on decorations. It is useful when retaining the freedom to mix declarations or to reuse only parts of a generated index. It does not require the existence of one lift of each open expression. Even two uses of an identical open subexpression can have different lifts.

Fix the raw computation, including the choice of defaults, and the ordinary requirements on closed indices, scopes, erasures and marks. For Stored one may additionally fix (U) if desired. Use a head only with a well-formed formal arity, as required for a telescope. The criterion below is relative to these conventions. It tests actual uses, so in the version with declarations there is no preliminary demand that the *undeclared* result would have worked.

**Data for the equations.** Record the closed label and the **whole parameter tuple** of each binder position selected by the rule. A position is selected by provenance or by the stated lookup, fallback and override operations, including their prefix choices. A pure node records its fixed pure label. A variable records its level. A stored tree taken whole provides these records also for its children. For matching two copies of the same open term, compare the records at corresponding open positions, descending through ordinary arguments. For a type do this at both ends and recursively in the base. This is exactly closed equality by unique parsing. It suffices to compare the binder records when the other syntax is fixed by erasure. For hidden parameter arguments compare their full closed syntax, even if no open position represents them.

Give a variable the boundary in its scope. Give a node with selected label $h$ and complete tuple $v$ the boundary $B_h[v]$, where $B_h$ is the written result pattern of that label **using its own data**. Reading this pattern is a syntactic operation. In particular a reused node's boundary is never obtained by searching the outer dictionary for its open boundary. Write $b(q)$ for this annotation, and write $D_{h,r}$ for entry $r$ of the full arity of $h$, parameters included. Use the following finite list of equalities.

* At each argument incidence equate the records of
  $$
      b(v_r)\quad\text{and}\quad D_{h,r}[v_{<r}].
  $$
  Include the incidences in the parameter tuple and in every pure tuple, even inside a reused term relocated to a new scope.
* At each arrow $u\to_C v$ equate the records of $b(u)$ and $b(v)$ with those of $C$. Include the base recursively. Apply this also to the types of successive slots and fresh index entries in their preceding scopes.
* Require the local label conditions at each selected head, including its actual selector, the stipulated erasure test, and the required marks at marked inputs. Use the same equations recursively for fresh labels. For a known head with the same label its formal certificate can be shared. Reusing an index with a different former requires the certificate for **that former**.

For instance, write the actual decorated map β result as
$$
       (m\,;p)\;\Rightarrow\;r
$$
over $W'\to Y'$. Write $D,E,F$ for the object arguments of the composition, in order. After checking the argument lists of $m,p,r$ the entire remaining test is
$$
 b(m)=(D\to E),\quad b(p)=(E\to F),\quad
 D=W',\quad F=Y',\quad b(r)=(W'\to Y').
$$
Only comparisons of the binder records inside these objects can be nontrivial. In a law with written pair $a,\bar a$ at written ends $u,v$, the corresponding two critical tests are $b(a)=(u\to v)$ and $b(\bar a)=(v\to u)$ with their full bases. Demanding that $a,\bar a$ originate in a single stored index would exclude good mixed laws.

To compile this test, take the open formation tree of the generic templates and decorate its positions. Each use of syntactic conversion in that tree gives just the record equalities above. Expand hidden tuples from their stored arities. A missing level, shape mismatch or unavailable record fails. Once a pair of records is equated there is no obligation to compare either to any *other* occurrence with its erasure. This is a constraint on choices in the index, not an appeal to a closed typing oracle. For example in §1 it contains $U_2=U_1$ at the domain of the projection. For the two models it compares the actual boundary of **each** entry with the source in its own block. If a fresh telescope mixes reused and newly closed pieces, compare each piece at the boundary given by its own label in the new prefix. A reference to $E_k$ in a nested application is shifted or substituted in its tuple, never in its label. The argument equations check its new slot type. Neither equality of entire dictionaries nor agreement on unused subterms is necessary.

**Finiteness.** Here are details of the recursion behind this description. Validate input syntax from its strict subindices outwards, caching parameter contexts and checked labels. A declaration can retarget an index, so at each original index allow all applicable former/selector requests encountered for it. Its own declaration list can redirect only into strictly contained data. For fresh default indices there are no declarations. The new parameter context is an already processed prefix, possibly of a block currently processed left to right. Its entries need not be expanded anew. A reused label is already available, including when reached inside a relocated tree. For a fallback, use the following decreasing rank on the **open** request before giving actual arguments.

Take the maximum rank of binder occurrences in the open own data, including all tag types and ordinary argument subtrees, plus a positive cost of the requested former. A binder occurrence contributes its request rank and the maximum for its ordinary arguments, combined by maximum. Pure syntax takes maxima, with empty maximum zero. Use costs 1 for ∀, 2 for π, $3+n$ for $\Lambda_n$, $5+2n$ for $\beta_n$, 4 for cone, and $8+2n$ for $\eta_n$, with one extra for a pair law. Both directions have the same cost. Inverses on explicit globes have only pure operations and the lower inverse request in their laws. Fresh copies of occurrences in the data have smaller rank. Generated requests take subdata, with strictly smaller cost, except that η puts a π in a new abstraction's data. That adds at most 2 to the maximum there, covered by the displayed costs. Whiskerings are pure. Faces are in the tags. Models at this stage are slots, so no large actual substitution is involved. Reclosing over a prefix just renames the free levels of the open request. Additional hidden closed trees from reuse have already processed labels. These observations give finite recursion also for mixed telescopes. Rechecking a tuple in a different scope traverses finite syntax and reads formal patterns, without recursively validating their instantiated results.

**Exactness.** Given the equations, read each selected tree from its leaves up. The argument equations give a substitution into the selected arity in order, so the node has precisely its annotated boundary. The arrow equations then form the type. The same induction extends successive contexts and validates fresh labels in the order just given. Substituting an actual tuple in the resulting derivation is legitimate independently of presupposition. Induction on the derivation substitutes through each argument list, retains every label and its local certificate, and uses associativity of simultaneous substitution in the result pattern. The marked-input case uses stability of the mark. This proves sufficiency. Conversely inversion of typing gives exactly these equations, since each boundary is unique and equality is syntactic. For necessity for presupposition itself, take the head at the identity substitution of its full formal context. A failed result equation makes its returned type ill-formed there. A failed arity equation means there is no such formal telescope in the first place. This proves maximality among local admissions of genuine heads with the fixed computation. It makes no claim about admitting inert strings with no well-formed arity. In particular for Stored plus (U) this is the weakest additional condition, and the same test can be used on Stored alone.

This characterization would have little force for translation without a way to satisfy the equations simultaneously. The companion constructs a family of positional decorations for which **both records at every incidence are the same by substitution**, including when the incidence uses a lower raw β.

## 5. The examples

For K2 use the actual closed target $b=c[X,1_X]$ of the inner β. The inner generated projection for $D_X$ needs the prefix through $X$, the abstraction through $x$. Inside $c$ the projection for $U_Y$ keeps its original label through $Y$, with $Y$ subsequently supplied by $X$. The weight and the outer telescope use $A$. Thus the stored $a,b,d$ satisfy the default shape checks. In the two outer pastes the target of $d[s]$ and the instantiated end of $\beta_b$ are the *same* $b[s]$, including that projection's full tuple. The abstraction ends at the default ∀ over $A$, so both η directions and the identities also pass.

The declaration examples use precisely the freedom in §4. In a mixed law the two declared raw heads need only have the indicated opposite boundaries. In the map comparison one may override the copy on the instantiated side while the abstraction uses the stored body. In the η comparisons one may similarly change the direct copy of the map or 2-cell while retaining the abstraction of the stored whiskering. The common ends are unchanged. Using the other representative where an explicit face is required, or reversing a cell without reversing its required ends, fails the corresponding equation. In K3 the two uses of the source in the model and projection come from the same written entry. In K5 Position asks for $w:U_0\to V$ even when $v:U_4\to V$, so the proposed tuple fails at $w$. No restriction identifying these two entry sources is needed.

## 6. Scope of the executable evidence

Run `python3 closed-binder-stored-outputs-check.py` in the directory containing the notes. It checks the incompatible projection domain of §1 and a valid positional instance. It constructs typed parameter contexts by the companion's globe and equation procedure, checks both pastes of K2 over the formal slots and at the model, and compares whole applications under substitutions identifying objects and replacing maps and a 2-cell. It uses direct written templates for this fragment. The all-dimensional, declaration, mark and cone arguments are proofs on paper.
