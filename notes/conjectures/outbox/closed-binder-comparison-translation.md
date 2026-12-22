# Translating open derivations by repairing the output of β

**Q2 is true for the signature in the question.** It does not require a comparison at every dimension. Arrange for the translated derivation to agree literally on each shared higher boundary. There is just one rule where an output can force a different representative, and the term exposed there has dimension **one**.

This is a typing and insertion theorem. The companion **Closed binder comparisons fail at β** shows why it cannot be read as a theorem of coherent invariance under arbitrary choices of closure.

## 1. Precise claim and conventions

Write $U$ for erasure. For each well-formed open context $\Gamma$ we construct $\widehat\Gamma$ with the same ordered variables. For every derivable judgement we construct

$$
 \widehat\Gamma\vdash \widehat t:\widehat A
 \quad\text{from}\quad \Gamma\vdash t:A .
$$

On binder-free contexts $\widehat\Gamma=\Gamma$. More generally the types in the context are translated in their preceding scopes. There is an open insertion operation $I$ on these judgements such that

$$
 U\widehat\Gamma=I\Gamma,\qquad U\widehat t=It,\qquad
 U\widehat A=IA.
$$

The operation keeps each original head and its translated inputs. Its only additional pastings are the erased parallel comparisons of §3, at the interface between an instantiated β face and the representative required by its typing judgement. The construction uses the same rule on types, including variable declarations and body boundaries. In particular this answers the insertion question for comparisons **at the meetings used**. Requiring a globally defined comparison on all pairs as a separate part of Q2 would include Q1, which is false.

Use the displayed map-level β and η pairs and $\Lambda_n$ on every $n$-cell body, with the two faces $\Lambda_{n-1}$ on the corresponding body faces for $n>1$. The telescope has sorts and arrows from sorts or ambient objects to sorts. No cell-valued model slot is present. A pure CaTT head has binder-free arity and output template. Conversion is syntactic throughout. In particular an output declaration is checked by erasure **in the parameter scope**, prior to supplying any actual model. We will only declare occurrences available there, with model slots left as slots. Nothing assumes the ability to declare a head depending on a future model variable.

Use the term formation derivation with the premises for its types and arguments. Admissible substitution steps can first be expanded to the derivation of the substituted syntax, by the open substitution lemma. This is important. The theorem is about translated judgements, with no requirement that translating an arbitrary substitution and applying it to an already translated proof reproduce the translation of its conclusion.

## 2. The part that closes exactly

Write $C$ for ordinary shortest-prefix closure with no declarations. For a binder head take the least prefix containing the free variables of its **index**, internalizing the recursively closed index there. Supply the prefix variables as parameters and close the ordinary arguments in their actual scope. For example the model of π is an ordinary argument, and the body of Λ is in the index. Work up to consistent renaming of bound variables. Prefixes include all intervening declarations, even unused ones.

Here are three elementary facts used in the proof.

**Pure templates.** Any componentwise translation $F$ on terms that fixes variables and acts on pure heads by translating the argument tuple satisfies

$$
 F(D[\tau])=D[F\tau]
$$

for binder-free syntax $D$ in the template context, in the ambient scope of $\tau$. This is simultaneous structural induction on variables, pure heads, tuples, star and arrows. For the variable case the result is the selected translated component. The lemma applies even when $\tau$ has binder terms. It makes no assertion for a template $D$ containing binders.

**Low dimensions.** Objects and 1-cells in open syntax use only variables, pure operations, ∀, $\Lambda_1$ and π, recursively including their data. Indeed pure operations of degree $d$ have arity of degree at most $d$ by the pasting support rules (companion §1). A model supplies only objects and arrows. The weight and entry sources are objects, and a map abstraction binds a 1-cell body. Ambient variable types may live in a larger context, but the type of a variable of degree at most one uses at most objects as endpoints.

In a context already translated correctly on object and arrow declarations, $C$ types these low terms exactly at $C$ of their types, and $UC$ is the identity. It is stable under **end extension** of the scope. Here and below the closure of a term in a shorter prefix is used in the longer context by weakening. To check these assertions simultaneously, use the following formation cases.

* A variable uses its preceding declaration. Extending the scope at the end does not change any least prefix of an existing index. A pure head uses the pure-template lemma, also on the successive types of its arguments.
* For ∀ close the entry sources in the required prefix. A source is an earlier sort or an ambient object, so weakening the latter past extra parameters or bound sorts leaves its closure unchanged. This includes recursively nested ∀ sources.
* For π the argument telescope has those very sources. Substituting earlier model values into an entry either selects a supplied sort or leaves an ambient object alone. Thus the closed model tuple typechecks successively. The source of the result is the least-prefix ∀ and the target is the selected model sort, literally.
* For $\Lambda_1$ check the body recursively in the chosen prefix extended by the telescope. Unused trailing ambient variables can be omitted before this check by open strengthening. The required body type has the closed weight weakened from that prefix and the bound result sort. The output closes the weight and ∀ at their own least prefixes, exactly their closures in the ambient scope.

The body in the last case is closed afresh in its actual index scope. We never identify its closed syntax across insertion of extra variables **before** the telescope. Only its erasure needs to agree under such renamings. These inductions apply also when the prefix contains higher declarations, which are copied from the already constructed context.

**Declaring an available term.** In an output template over the parameters, a well-typed written representative of the required erasure can be reproduced by declaring its binder occurrences. Descend through the common pure heads and tuples. Variables are forced. At a binder supply the desired closed head and parameter arguments and do the same for its ordinary arguments. Erasure checks each declaration and the chosen written typechecks provide the exact interfaces. This observation is used only where the representative is already available over the parameters. In particular for a Λ face the whole abstraction is there, including its bound body inside its closed index.

## 3. The comparison used at a β face

Suppose $u,v:D\to B$ are closed over the same context with literally equal endpoints and $Uu=Uv$. Use the following fixed choice $J(u,v)$ (companion §4). The choice is specified here to control its erasure under renaming.

* For $B$ a variable take $H=\forall(Y,y:B\to Y).Y$, $h=\Lambda_H(u\,{;}\,y)$ and $p=\pi^H_{(B,1_B)}$. Use β for bodies $u\,{;}\,y$ and $v\,{;}\,y$ with the same declared $h$ on the composite face. The two right faces at this model are $u\,{;}\,1_B$ and $v\,{;}\,1_B$. In particular the second Λ declaration agrees on erasure already over the parameters. Paste
  $$
   J(u,v)=\rho_u^{-1} * \beta_u^- * \beta_v * \rho_v ,
  $$
  with $\rho$ the right unitor. Both β faces involving $h\,{;}\,p$ use precisely the same syntax. The output subterms $u,v$ are over the parameters and can be declared there. The wrapper telescope is binder-free.
* For $B$ a ∀ take η at $u$ followed by reverse η at $v$, each declaring the same $h=\Lambda_B(u\,{;}\,\pi_{\rm gen})$. For this choose the canonical entry telescope of $UB$ and declare the source of its generic projection to be $B$. In the application below $B$ is already canonical. The abstracted faces agree on erasure in the parameter context. No term depending freely on a future model is declared.

Call $J$ only on an actual mismatch. Its erasure is a fixed loop $j(w)$ on $w=Uu=Uv$. For a variable target it is the unitor expansion, reverse β and forward β for $w\,{;}\,y$ at $(B,1_B)$, and the unitor contraction. For a ∀ target it is η followed by reverse η at $w$. These are descriptions of syntax, without cancellation. In particular the loop commutes with injective variable renaming, including inserting unused declarations before bound variables. The choice depends on the object constructor, which such a renaming preserves.

With the Q3 laws each of these particular **erased** loops admits a 3-cell to the identity. In the ∀ case use the η law. In the variable case reassociate, apply the β law to the middle pair, use the unit coherence and cancel the inverse unitor against the unitor by pure coherence on the walking arrow. This calculation takes place after erasure. It neither compares distinct closed β heads nor supplies higher laws for κ.

## 4. Where to insert

At a β rule with open body $c:W\to X_j$ and model $\sigma$, work first over the shortest prefix $P$ supporting the **whole application**, including the model and all typing data. This may be longer than the prefix supporting the abstraction. Use $\widehat P$ as the parameter context of β. Write $\Delta^0$ for its canonically closed model telescope. Define

$$
 \begin{aligned}
 m &= C(\Lambda c)\,{;}\,C(\pi_\sigma),\\
 R &= C_{P,\Delta}(c)[\mathrm{id}_{\widehat P},C_P\sigma],\\
 N &= C_P(c[\sigma]).
 \end{aligned}
$$

Here $C_{P,\Delta}$ closes over the translated prefix with the generic model appended. The closed β head uses this generic body. Choose its composite face as in $m$, taking the least-prefix Λ and the corresponding π head with model argument slots. These are available before instantiation. The other face is the ordinary closure of the generic body in the output scope with the model slots, hence gives $R$ after instantiation. Equivalently it is obtained by closing the body with the bound variables renamed to those slots, in the same order and types. Therefore the raw instances have types

$$
 b:m\Rightarrow R,\qquad b^-:R\Rightarrow m .
$$

By §2 and closed substitution, $R$ and $N$ both have exactly the type $C_P W\to (C_P\sigma)_j$. The weight is ambient and the target is a sort slot. Their erasures are $c[\sigma]$. This check is the reason a **parallel** comparison suffices even for nested telescopes.

At the result-type premise the chosen representative is $N$. Deliver the following terms, weakened back to the ambient context.

| Interface check | Forward β | Reverse β |
|---|---|---|
| $R=N$ syntactically | $b$ | $b^-$ |
| $R\ne N$ | $b*J(R,N)$ | $J(N,R)*b^-$ |

The insertion is made where the rule's instantiated output meets its chosen type. A shared boundary in a context declaration, a pure argument or a body is always requested in the same form. This also handles a single β used against an identity or a variable with that boundary.

**Check on the proposed counterexample.** Here $P=(A)$ on both sides. Inspect the projection in $c$. Its index mentions the model sort $X$, so the parameter lengths of that projection in $R_1,R_2,N$ are respectively 2, 3 and 1. Both tests detect a mismatch. All three maps have type $A\to C(S)$, since both selected sorts were supplied with $C(S)$. Thus both repairs use the ∀ branch. Put $h_i=\Lambda_{C(S)}(R_i\,{;}\,\pi_{\rm gen})$ and $h_N=\Lambda_{C(S)}(N\,{;}\,\pi_{\rm gen})$. The actual chain, with the abstracted faces of η declared as shown, is

$$
 m_1 \xRightarrow{b_1} R_1
 \xRightarrow{\eta} h_1
 \xRightarrow{\eta^-} N
 \xRightarrow{\eta} h_N
 \xRightarrow{\eta^-} R_2
 \xRightarrow{b_2^-} m_2 .
$$

For instance the first reverse η takes input map $N$ and declares $h_1$. Its check uses $UR_1=UN$ over $(A)$, with no free model variable left. This gives a repair using map rules alone.

### Why the test is stable on erasure

A subtlety is that a subsequent Λ may be formed in a shorter prefix than its enclosing term. The erased choice to insert must survive the resulting renaming. Here is an exact test.

Scan the open generic body through pure argument tuples and the **ordinary arguments** of binder occurrences. At each binder test whether its index has any free reference to the generic model, counting references under inner binders with their correct scope. Do not descend into that index as if its internal binders were in the surrounding scope.

* If some test succeeds, the corresponding closed head in $C_{P,\Delta}(c)$ takes a prefix strictly longer than $P$. Substitution preserves the head, including its parameter count. At the corresponding occurrence of $N$ the count is at most $|P|$. The path to this occurrence consists only of fixed constructors and argument positions. It cannot disappear under substitution. Thus $R\ne N$.
* Otherwise each visited binder index belongs to the ambient prefix, and its closure and prefix arguments are unchanged by model substitution. For a model variable both constructions give the same component of $C_P\sigma$. Ambient variables agree as well. Induction on the scanned syntax now gives $R=N$.

Including the model in $P$ ensures the strict inequality in the first case. Merely using the free parameters of $c$ would not justify it. The scan characterizes the **interface test** and proves its invariance under injective renaming of ambient variables. It does not assert that shortest-prefix closure commutes with arbitrary renamings.

## 5. Higher boundaries and the induction

Define $I$ on open syntax by the above insertion choices. It fixes low terms, acts componentwise on arrows and pure argument tuples, and passes under Λ. It leaves η and its reverse as written. At β use the table of §4 on erasure, with the loop from §3, without recursively translating the generated comparison. These prescriptions commute with order-preserving weakenings of open scopes, including insertion before a telescope. This follows by structural induction, using the scan and the formula for $j$ in the only conditional clause. In particular a body translated in a supporting prefix has the same **open** result when weakened as the body translated in the larger scope.

We give the remaining formation clauses and check together that the result has the chosen type, erases to $I$, and is stable as closed syntax under end extension. Contexts are built successively by translating each declaration type in the preceding context. For terms in such a context use induction by dimension and then syntax size. Ordinary arguments of a pure head have at most the result dimension and are strict subterms. A Λ body is a strict subterm of the same dimension, now in a scope extended by low entries. Its abstracted faces have smaller dimension. All prefixes used in recursive calls are already available, and §2 constructs the low extensions. Types use star and the translations of their boundary terms. This also covers implicit boundaries obtained by reading the type of a variable.

* **Variables and pure heads.** A variable has its translated declaration type by end-extension stability. For a pure head translate the tuple in order. The pure-template lemma applied to each successive entry proves that the tuple is typed, and applied to the output proves the exact result type. In particular a pure head can use a translated β composite as a higher argument. There is no need for naturality of the head.
* **Low heads and β.** Use §§2–4. The β choice is stable under end extension because it was made in the supporting prefix of the application. Its chosen type is exactly the componentwise translation of the open type, including the ordinary pure composite on the other face.
* **η and reverse η.** Take the prefix of the whole application. Its input $f$ and the abstraction $\Lambda(f\,{;}\,\pi_{\rm gen})$ in its type are low. Declare their exact §2 representatives over that prefix. Their erasures are the required ones. There is no instantiated body on the output. The resulting head has the chosen type in either direction.
* **$\Lambda_n$ for $n\ge2$.** Choose the least prefix $P$ of the open abstraction with its typing data, including the telescope, weight and body boundary. Translate the body $d$ in $P,\Delta$ with the canonical low extension. This supplies a typed closed body with erased term $I(d)$. Suppose $d:s\to t$ in its iterated arrow type. For each required face choose **the previously specified translation of the abstraction**, $\widehat{\Lambda_{n-1}s}$ and $\widehat{\Lambda_{n-1}t}$, computed over $P$. Do the same for all lower occurrences in the type. They are already typed by lower dimension and are over the parameters, so they can be declared. To verify the declaration for $s$, the body premise gives erased face $I(s)$ in $P,\Delta$. The chosen face erases to $\Lambda_{n-1}(I(s))$ there with the telescope bound, even if that face was itself built over a shorter prefix $Q$. Indeed the open weakening from $Q,\Delta$ to $P,\Delta$ preserves $I$ by the preceding paragraph. The same check applies to $t$ and every lower face. The repeated lower boundaries are literally the same chosen translations, so the declared type is well formed. The new head erases to $\Lambda_n(I(d))$ and has exactly the chosen output. Since the supporting prefix is unchanged under end extension, the closed result has the required stability.

For example at $\Lambda_3$ the body may have a β as a 2-face. Its translated face can be a pasted term. The required output face is the chosen $\Lambda_2$ **of that repaired body**. No equality or comparison between two β heads, and no distribution of Λ over a paste, is used.

Finally the star and arrow clauses form well-typed translated types by the term clauses. The context extension clause then provides the variable case for every further declaration. Every use of a prefix may be weakened to the ambient scope by the established end-extension property. This proves the claim in §1. For binder-free entry types the variable-target wrapper has binder-free entries and the η branch reuses an existing telescope. At degrees at most two the proof uses no higher binder head than $\Lambda_2$. This gives the translation requested in Q4 as well.

The restriction to the displayed rules matters twice. If β itself specializes an arbitrary higher body, $R$ and $N$ in §4 can be higher cells. If model entries have higher attaching terms, the successive model-slot argument of §2 need not give literal equality. Neither generalization is part of the stated translation theorem.
