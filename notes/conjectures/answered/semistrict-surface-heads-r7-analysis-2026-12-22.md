> **Filed 2026-12-22 (thread "Settle what the surface may identify", ledger S66(c)).** This is the researchers' response to r7 as sent, [pinned at 51f4c83e](https://github.com/AHartNtkn/CaTTExp/blob/51f4c83e/notes/conjectures/outbox/semistrict-surface-heads-r7.md). The prompt stays in the outbox and is revised in place, at Anthony's request (he tells the researchers to reread it).
>
> **Claims.** Q1 is false in dimension 1, and so is Q2 (i), the ≈_{AU} version. A user scheme P has a universal clause whose parameter telescope has a marked entry. Two pieces of evidence for one cell, (S-coh′) at a coh whose generic face is a binary composite and at one whose generic face is a variable, are congruent by clause (ii). So the projections of the two neutral instances are ≈, but they are separated in the raw theory by an interpretation that reads the evidence's "bit". No rule of §2 is at fault. Three possible restrictions are named, and no claim is made about any of them: universal clauses only with property-scheme results; the arguments of neutral proof-relevant eliminations rigid, evidence included; or a coherent action on those eliminations.
>
> **Checks run on filing.** `kcheck` on the .ktt: 13 items, 0 failed. The script: 768,000 evidence substitutions and 27 clause (ii) cases, passes. Independent check of the counterexample: correct (`../../reviews/semistrict-surface-heads-r7-analysis-check-2026-12-22.md`, PR 1994), with one small repair at conjugated evidence: translate all R-evidence to the intro of its projected field. Comparison and the chosen restriction: `../conservativity-reduction.md` §9, "Neutral proof-relevant eliminations".

# R7 | A neutral universal instance with two different projections

**Q1 is false as posed, in dimension 1.** The same example works for the AU relation. It uses the user schemes explicitly allowed in [R7 §1.2](https://github.com/AHartNtkn/CaTTExp/blob/51f4c83e/notes/conjectures/outbox/semistrict-surface-heads-r7.md), in particular a universal clause with a marked parameter. It uses neither an opaque definition nor an independently chosen comparison of a lifting rule. The distinction from the earlier attack on projections is important. Here **the two pieces of evidence are different**, the projections take the evidence, and congruence **of the evidence itself** is used.

I use item 10 of R7 as the supplied non-degeneracy result. The raw separation below is a translation to that result, so it has the same dependence on non-degeneracy as an argument by substitution into that item. It needs no assertion about the faithfulness of the semistrict quotient or about the resolution for distribution.

## 1. Conventions on schemes

Here is the precise interface of §1.2 used in the answer.

* A universal clause has a parameter telescope \(\Pi\), a term \(s\) over it and a scheme \(R\). It supplies \(R\)-evidence at the instance of \(s\) for each substitution into \(\Pi\). In a marked entry the substitution includes the evidence. An instance of a universal clause of a **variable** is neutral. There is no recipe at that variable specifying the value of its universal clause. Projecting an existential field of the instance therefore has the instance, including its parameter substitution, in its syntax.
* A clause of a context extension can have type \(\star\). I first use this to make the separator particularly short. Section 5 gives the version with only positive-dimensional clause cells.
* The generic check (S-coh′) has an evidence constructor. In a substitution give the cell and that constructor. In a presentation writing the cell on the evidence as well, use the constructor applied to the cell. In either presentation the evidence in the two substitutions below is related by congruence. No identification of two different proof methods is needed.
* A declaration is fixed before using the theory. I give all the user declarations in this example. There are no extra closure or entailment rules, opaque declarations or postulates. Every built-in rule, including all the binders, remains available. A claimed theorem allowing user schemes has to hold already for this list.

These are the ordinary telescope and substitution readings of R7. For cross-checking, the [scheme definition and projections, §§2 and 9.5–9.6](https://github.com/AHartNtkn/CaTTExp/blob/99b76975/notes/mark-schemes.md) write a universal clause as \((\Pi,s,Q)\), with a product over substitutions in the tower interpretation. The [kernel description, §3.9](https://github.com/AHartNtkn/CaTTExp/blob/99b76975/spec/03-invertibility-markings.md) distinguishes universal elimination from introduction. The [finite Agda fragment](https://github.com/AHartNtkn/CaTTExp/blob/99b76975/src/CaTTExp/Gray/MarkSchemes.agda) writes the generic evidence as `cohS`. It does not implement general universal clauses. The paper argument uses R7's (S-∀).

## 2. The raw context and type

Use these finite, nonrecursive schemes. Free displayed endpoints in each definition are the faces of the generic cell.

\[
\begin{array}{ll}
 Q(a:p\Rightarrow q) & = \exists b:p\Rightarrow q,\ \exists c:p\Rightarrow q,\\
 R(f:x\to y) & = \exists Z:\star,\\
 P(f:x\to y) & = (\exists Z_*:\star)\ \text{and}\
                      (\forall \delta:\Pi,\ f\text{ carries }R),\\
 \Pi & = (i,j:\star,\ p,q:i\to j,\ a:(p\Rightarrow q)^Q).
\end{array}
\]

The two fields of \(Q\) are unmarked. At **every** 2-cell \(a\) the pair \((a,a)\) is intro evidence for \(Q\). The scheme passes (S-coh′) as well. At a generic identity take that identity twice, and at a coherence one can take the coherence twice. The universal clause is constant in its displayed **term** \(s=f\). Its witness is allowed to depend on the parameter. The ordinary field \(Z_*\) of \(P\) is included to make the treatment of direct projections and the property condition explicit. All clauses are finite context extensions, with the usual suspensions if required.

Work in
\[
                         \Gamma=(x,y:\star,\ f:(x\to y)^P).
\]
Write \(d=f\,;\,1_y\). On the one-arrow pasting disk \(D=(i,j,h:i\to j)\) put \(w=h\,;\,1_j\). Take
\[
             a_0=\operatorname{coh}_{D,w\to w}[x,y,f],
             \qquad a_1=1_d .
\]
Both terms have **literally** the type \(d\Rightarrow d\). The first head is accepted in the coherence case, since both sides use the full disk and have the same image. The second is the usual identity head \(\operatorname{coh}_{D,h\to h}\) at \(d\). Its generic face is a variable. The first head's generic face is a binary composite. Substitution changes neither generic face.

Use \(\delta_i=(x,y,d,d,a_i;\,\mathrm{cohS})\) as the two substitutions into \(\Pi\), with (S-coh′) at their last entry. Let \(e\) be the variable evidence for \(P(f)\). Define
\[
       E_i=\mathrm{inst}(e,\delta_i):R(f),\qquad
       Z_i=\pi_Z(f;E_i):\star,\qquad B=(Z_0\to Z_1).
\]
Here \(\mathrm{inst}\) is (S-∀). It is an evidence expression, not a new operation symbol. Neither \(E_i\) is an intro with a chosen \(Z\), a certificate, (S-coh′) for \(R\), or a conjugation. It is the result of eliminating a neutral assumption. In particular (S-coh′) at the **parameter** does not supply a value for the **result** of the universal clause.

One can also take the raw type \(B_{\rm lim}=(\lim Z_0\to\lim Z_1)\), where each limit is BREP with empty bound context and the indicated one-object diagram. This version uses a §2 former in the goal.

### Surface derivation

Apply §3(ii) to the reflexive word pair \(w,w\) with the displayed substitution. It gives \(a_0\approx 1_d=a_1\). Even a convention requiring distinct generic words can use \(w\to h\) for the first head and put \(q=f\) in the first tuple, converting that entry by U. The reflexive version suffices under R7.

All entries of the two tuples, **including the evidence**, are congruent. Apply congruence first to (S-∀), then to (S-proj). Thus \(E_0\approx E_1\) and \(Z_0\approx Z_1\). Convert \(1_{Z_0}\) to \(B\). For \(B_{\rm lim}\) use BREP congruence once more. All parameters, both projections and the goal were already typed in T. In particular there is no substitution typed only after conversion hidden in this derivation.

## 3. The raw separation

I give the interpretation in some detail since independent values assigned to the two **closed instances alone** would not give a substitution argument. The distinction will be between two kinds of **parameter evidence**, tracked through substitution. It will never be a test added to T.

### 3.1. A bit on an input derivation

Keep an auxiliary bit for a \(Q\)-marked variable. An environment for a telescope gives one bit per such variable. At a substitution use the bit of the supplied evidence at that entry. For \(Q\)-evidence define \(\chi\) by the following clauses.

| evidence | bit |
|---|---|
| variable | its environment bit |
| (S-intro) | 0 |
| (S-coh′) at \(a=\operatorname{coh}_{J,u\to v}[\gamma]\) | 1 if the generic source \(u\) is a variable, 0 otherwise |
| (S-conj) | bit of the evidence transported |
| other neutral supplies of \(Q\) by the fixed built-in rules | 0 |

For a suspended declaration one may use the identical test on the suspended generic source. The important comparison is
\[
                             \chi(\delta_0)=0,\qquad
                             \chi(\delta_1)=1.                          \tag{1}
\]
Here and below the bit of a tuple with the indicated \(Q\)-entry means the bit of that entry. The mark test has **succeeded** in both cases. The bit is read by the metatheoretic interpretation after that test.

In this signature there is no universal clause returning \(Q\), no user field marked \(Q\), and no user certificate to reduce. In the last row a neutral supply means, for instance, the mark of a generic leg when such a mark is present. These named supplies are stable under substitution. A projection given by a recipe is expanded before applying the table. In particular a transported field uses its transported evidence.

**Substitution check for the bit.** The variable case is the definition of the induced environment. In (S-coh′) the coherence head is already present before the substitution. The generic source tested in the table is in its bound disk or pasting context, not in the argument tuple. It cannot change when the tuple is reindexed. An intro stays an intro. Conjugation uses the induction hypothesis, even if the cell produced by transport is a composite or contains destructors. Thus
\[
              \chi_\rho(e'[\sigma])=\chi_{\sigma^*\rho}(e').
                                                                    \tag{2}
\]
An arbitrary parameter term might be a variable before substitution and a coherence afterwards. Testing its root without the evidence distinction would fail (2). In particular a variable specialized by **intro** at \(a_1\) has bit zero. A variable specialized by the generic check at \(a_1\) has bit one. R7 keeps precisely this evidence in the substitution.

### 3.2. Interpreting the universal evidence by three fields

Replace \(P\) by a fresh purely existential scheme
\[
                    P^*(f)=(Z_*:\star,\ Z^0:\star,\ Z^1:\star).
\]
Leave \(R,Q\) alone. Take the suspensions of this replacement at other heights. The direct projection is the first field. For an instance of the universal clause translate its \(R\)-evidence by
\[
   \big\langle\mathrm{inst}(e',\delta)\big\rangle_\rho
     = \mathrm{intro}_{R}
           \big(\pi^{\,\chi_\rho(\delta)}(\langle f\rangle_\rho;
                                               \langle e'\rangle_\rho)\big).
                                                                    \tag{3}
\]
On the right the superscript selects one of the last two fields. They have exactly the type of the \(R\)-field, since the tested term is the very cell carrying \(P\). The same type agreement holds after suspension. In particular projecting (3) uses the **specified reduction for intro evidence** and yields the selected field. No projection with an arbitrary interpretation at built evidence has been postulated.

For a \(P\)-variable use the \(P^*\)-variable. A conjugation transports the three fields, with their fillers. The fields are independent and have the same boundary recipe. The direct field commutes with projection. At the universal field one first transports the parameter backwards, evaluates, then transports the result forwards. The backwards transport leaves the bit unchanged by the conjugation row of the table, and the result transport is exactly the one for the selected field. The parameter telescope is independent of \(f\). When suspended it can have the common exterior boundary, and the same argument uses conjugation of the marked entry along the boundary transport. In the object case the field itself need not move at all. This verifies (3) also if the universal instance of conjugation is written in its expanded form.

As in the scheme rules, there is no general intro discharging a universal clause by a single witness. If a generic recipe supplies a universal family, its two entries in (3) must be specified. For the object version neither \(P\) nor \(R\) has generic coherence evidence, since a coherence does not have type \(\star\). The generic test at the base dimension fails. There is no universal recipe in these declarations. Neutral supplies at marked outputs are interpreted by the corresponding output with the replaced scheme. All ordinary existential recipes are translated fieldwise. For example a \(Q\)-projection at (S-coh′) is the specified clause term, unchanged by the bit calculation.

### 3.3. Exact scope of the substitution calculation

For a raw expression \(v\) over \(D\) and \(\sigma:C\to D\), the substitution formula, with the environment displayed, is
\[
 \langle v[\sigma]\rangle_\rho =
              \langle v\rangle_{\sigma^*\rho}[\langle\sigma\rangle_\rho].
                                                                    \tag{4}
\]
Here one translates the entries of a telescope in order, extending its environment as one goes. The target of the interpreted substitution is the interpretation of \(D\) **at the induced bits**. A variable with scheme \(Q\) still carries actual \(Q\)-evidence in the translated substitution. It also sets the bit for the translation of later expressions. This is an indexed interpretation, not a claim that a single open raw term can inspect a bit.

The new case of (4) is exactly (2) in (3). At the selected projection the two substitutions use the same field. At an ordinary projection use the variable case or expand its recipe, using the conjugation calculation above. On ordinary constructors (4) follows by substitution in the arguments. One must check the scopes of binding constructors for this last assertion. A binder that abstracted an arbitrary \(Q\)-marked variable in a body and then specialized it at two unrelated bits would invalidate this reasoning. The next section checks the scopes.


## 4. Checking the raw rules and concluding

### 4.1. The binding check

Here are the details of the simultaneous induction on raw formation, typing, marks, evidence and substitution. In a context with given bits interpret every declaration at the bits of its prefix. In a free substitution use the bits of its entries as in (4). Under an extension by declarations with no \(Q\)-marked input the previous bits simply persist. In the following checks the distinction between a *substitution argument*, an *index of a computed shape* and a *variable abstracted over a body* matters.

1. **Pure arities and marks.** Globular typing, the variable rule, and arrow formation commute with the interpretation. The generic ends of (coh) have an \(\mathfrak F\)-readout. They are built out of the pure operations with the specified DES convention. There is no readout rule interpreting a freely projected new object of a neutral user scheme as a generator of a pasting disk. The argument substitution can contain any term, including the new projections. The generic Gray test is unchanged, and substitution into the generic boundary only uses the tuple. The same is true for the pure templates with marks on slots. In particular bits on a generic \(Q\)-slot are never used to compute a pure head's generic faces. Map every mark list by the replacement of \(P\), keeping its position. The tests for inv, ps, the relative tests, the clock, and the built-in object data use exactly the same factors, directions and supplied inverse diagrams on the interpreted data. The case of a user scheme was checked in §3. DES retains the translated evidence and its four specified boundaries. No use is made of a judgment identifying two DES terms.
2. **Positive contexts.** No (SORT), (OP), companion or (CELL) of §2.2 binds a variable carrying the user mark \(Q\), including at a nested occurrence. The mark table is explicit. A base model, its comparison, the base substitutions, and all occurrences of the model variables therefore translate in one environment, regardless of which model is later substituted. The allowed object constructions in the two positivity grammars are retained. The only changed neutral term outputs in the example are projections in the user evidence rules. An object projection used as a fixed parameter stays fixed, since the interpretation cannot add free model variables to an expression independent of them. The induction preserves the outer constructors of the listed positive expressions and the required base comparisons. This argument also covers the \(!\)-substitutions in companions.
3. **BREP.** Take the diagram context first. Its index boundaries and the shape templates are pure. Translating a shape or a generic substitution into it just replaces the scheme names on the designated slots and translates the actual arguments, including their evidence. This is proved by induction over the face terms. At a variable the clause selects the designated leg. At a coherence it substitutes into the same pure \(\Pi\) template, with the translated tuple. The argument for a transfor is the same induction relative to its earlier faces. In particular, a marked diagram leg may be a neutral source of evidence, but a BREP body is abstracted over the **positive model telescope**, never over arbitrary values and witnesses of the diagram's marked slots. The diagram substitution \(\theta\) already gives their values. The leg, the cone data at a model morphism, the pair \(u,w\), \(\Lambda\) and the cell versions now have their displayed types after translation. For β the right-hand body is exactly the substitution of the translated model into the translated body by (4) and step 2. The same reasoning applies to evaluation at \(G\), and the BREP-mark rule only gives the marks of the positive context. These checks allow arbitrary occurrences of the projections in bodies.
4. **FULL and SUB.** The free point of FULL and the test point in FULL-uni are unmarked as far as \(Q\) is concerned. Thus both the body at a composite point and its property evidence translate by (4). A written inclusion factor and the identity factors skipped by the mark rules remain such factors. A projection being replaced inside an argument does not remove an outer composition, identity or inclusion head of the rule. FULL-lift preserves the prescribed projection boundary. The treatment of property permissions is detailed below. SUB has only the empty and inv tests. Its levels, shape parameters, generic cells, cell premises, and all projected boundaries of lifts are preserved, including tail tests and SUB-cons.
5. **Fibrations and descent.** The generic pairs, adjunction data, units, triangle and whiskering tests do not bind \(Q\)-evidence. Translate them at each finite level. The index uses pure faces. Assemble the boundary restriction of \(E_v\) by the same substitutions on the translated lower data, preserving the one identification on the whole boundary. The marks of the profile, cocartesianness tests, restriction map, and comparison of a lift translate with them. The additional comparisons for total profiles, truncation and localisation use the same pullbacks, markings, maps and specified witnesses. In particular quantifying over a base change is not abstraction over a \(Q\)-marked parameter.
6. **Truncation and slots.** The truncation data and the hom-at-points premise substitute only the displayed generic variables. The tests of T-init inspect the sort grammar, the parameter marks and the listed operations. These are preserved as in step 2. Planar composites and their arities keep their input order. The generic planar and tensor coherence rules use their prescribed projections, with no binding of a \(Q\)-marked parameter in an arbitrary body. The canonical maps, slot tests and gap evidence use the same factors and shape variables. Thus the argument uses the raw planar rules without requiring a cylinder theorem for multimaps.

For these checks use the supplied pure choices verbatim, renaming any affected scheme decorations together with their arities. If a table indexes by marks, use a fresh name for the replacement so this relabelling of the used entries is injective, and copy the entries on the image. The pure choice checks and prescribed images are unchanged. Complete unused entries by any allowed choices. Equivalently use the same declaration name with the new list of fields in the interpreting signature. No two independent choices have been equated. The target appeal to item 10 is for admissible choices, not for a special normal form of \(\Pi\). For an explicit scheme presentation using inlined lists one may distinguish the replacement by extra unused duplicate fields.

There is no other binding of an arbitrary marked input in this signature except the displayed universal clause itself. There (3) is the interpretation, rather than a translation of a body at one arbitrarily chosen bit. This explains why (4) suffices in the presence of the other binders. In particular simply doubling an arbitrary operation symbol at two different argument spellings, without (2) and the binding check, would not establish a translation.

### 4.2. Property conditions

No appeal to FULL at a new proof-relevant scheme is required by the example. For the induction on a proposed raw proof one should also check that it cannot use an unjustified property permission.

The definition asks for **derivable** compatible uniqueness in all dimensions. For unchanged built-in permissions there is nothing to prove. Ordinary unchanged schemes retain their permissions. For a proof of a property permission involving \(P\), include its witnessing derivations in the induction, before the use of that permission. One can see directly how to transfer such a proof. The direct projection of \(P\) translates to the first projection of \(P^*\). Arbitrary triples of fields in \(P^*\) are allowed as the two input evidences in the translated comparison problem. To compare a given pair of single fields, take the constant triples repeating them. This gives the comparison of the first fields. For prescribed higher comparison boundaries repeat the same prescription on the independent fields, with the same repeated faces. If the original formulation also asks for comparisons of the universal results, the repeated data give the same prescribed comparison at either bit. Thus the comparison problems for a single field are retracts of the translated problems. Take three copies of the resulting single-field comparisons to obtain the assertion for \(P^*\). This reasoning works levelwise on the suspended field types as well.

More explicitly, in the generic proof of uniqueness one may take the two evidences on two copies of the generic marked variable with an invertible change between them, transporting back by (S-conj). Specialize the translated copies to the same cell with the two intro triples and take the reflexivity change. If the transport uses weak reflexivity, use its specified filler at the first field to return to the original field, with the corresponding fillers on the prescribed boundary. One can equivalently formulate the derivable comparison with two evidence parameters for one cell and substitute the two triples directly. No induction step assumes uniqueness on the basis that a declaration is called a mark.

In the unsuspended object example such a derivable permission for \(P\) would in particular compare arbitrary objects in the target, including \(\top\) and the empty initial object. The same direct obstruction holds for \(R\). The reasoning uses well-founded witnessing derivations as required by “derivably in T”. It does not admit circular permissions in which an appeal to FULL for the very scheme being certified is its own justification.

### 4.3. The contradiction

After interpretation the source context is just
\[
                         (x,y:\star,\ f:(x\to y)^{P^*}).
\]
The two projected objects are literally the last two fields of this variable by (1) and (3). In the interpreted theory use the closed substitution
\[
               x=y=\top,\qquad f=1_\top,\qquad
             \mathrm{intro}_{P^*}(\top,\top,0),\quad 0=\mu(X).
\]
The three fields are unmarked. This substitution is raw. A hypothetical raw inhabitant of \(B\) would give a **closed map \(\top\to 0\)** in the interpreting raw theory. This contradicts item 10. For \(B_{\rm lim}\), precompose by \(\Lambda\) of the identity cone at the first object and postcompose by the leg at the second to obtain exactly the same contradiction.

Only non-degeneracy at a pure old goal in the target theory with ordinary existential marks is used. In particular there is no need for a nonstandard interpretation of all of DESC by a two-element poset. Such a poset would have a problem even with the coproduct instance of descent.

Dimension zero cannot fail. The only such type is \(\star\), inhabited by \(\top\) in every raw context. This proves minimality.


## 5. Version using only positive-dimensional clause cells

Here is a second formulation in case “clause cells” is read as excluding new objects. It also makes clear that the information stored at the universal result can be an ordinary map.

Replace the \(Z\) field of \(R(f:x\to y)\) by a single unmarked \(s:x\to y\) and the \(Z_*\) field of \(P(f)\) by \(s_*:x\to y\). Keep the very same universal clause, input scheme and two input instances. Use three parallel maps \(s_*,s^0,s^1\) for \(P^*(f)\). All of §3 applies, with (3) now intro of a parallel map. In the case of conjugation each parallel field is transported over exactly the same lower boundary cylinder. Thus selecting the field before or after the transport uses the same lid recipe. If the generic coherence check supplies a constant family by taking the same coherence at every parameter, use that same recipe in both slots. In the scheme presentation without universal intro the neutral instance is the only new case. The generic calculation for \(Q\) is unchanged.

For completely unrestricted \(x,y,f\), already the type \(s_0\Rightarrow s_1\) between the projections is separated. Substituting \(f=g\) and the triple \((g,g,h)\) for arbitrary parallel \(g,h:x\to y\) in its translation gives a raw \(g\Rightarrow h\), contrary to item 10. No new permission to introduce a user mark in a positive context has been used.

To get dimension 1, take \(\Gamma=(C:\star,f:(\top\to C)^P)\), using \(x=\top,\ y=C\) in §2. The points \(s_0,s_1:\top\to C\) give the old type
\[
                          \top\longrightarrow\operatorname{Hom}_C(s_0,s_1).
\]
Use the hom at points of §§2.2, 2.4. The identity at \(s_0\) gives a point of the endomorphism object and conversion gives the indicated type. Conversely a raw point of the interpreted hom gives a cell between the two interpreted points, using the defining hom projections and their boundary identifications. In the limit presentation the two end legs over \(\top\) are identified with its identity by terminality. Thus a raw solution would give a cell between **any two points of any object**, by the same triple substitution.

For precision this last consequence implies the forbidden general map comparison without a pointwise detection principle. Given \(g,h:A\to B\), take \(C=A\backslash B\). Curry \(g,h\) with empty remaining input list to nullary multimaps into \(C\). Extend these to maps \(I\to C\) by the recursor of \(I=\mu(X,x:(\,\triangleright X))\), and precompose by a DES inverse of the marked \(I\to\top\). A cell of the resulting points gives a cell of the two nullaries by precomposition with \(I\to\top\) and its generic nullary, using the inverse comparison and recursor comparisons at the ends. Insert this cell into the last slot of the evaluation \((A,C\triangleright B)\), and compose with the two currying comparisons to get \(g\Rightarrow h\). This uses the allowed last-slot action, the list-apex clause of BREP and the marked unit comparison of §2.7. It does not assume that comparing evaluations at all individual elements suffices to compare maps.

## 6. What fails and which questions this answers

**Q3.** The example does not use a failure of a mark premise to transfer. In fact \(Q\) already holds on *every* possible argument by intro, and both substitutions use exactly the same successful generic rule. Both \(R\)-instances are available in T. Neither the recognition of a trailing inclusion nor any other bracketing test in FULL or SUB is used. Closing such mark predicates under \(\approx\) does not address the failure. The bit in §3 is a way of interpreting a proof-relevant parameter in the **raw separation proof**. There is no bit guard on any rule or term of the source theory.

One may even add a rule giving evidence by transport along a written conversion proof in the surface, retaining the old evidence constructors. The surface derivation continues to use the original two pieces of evidence. They were present without that new rule. If closure is expressed by the usual explicit transport constructor on evidence in a raw comparison calculus, the bit clause for such a transport of \(Q\) is the conjugation clause, provided the transport acts on projections by the stated cylinder recipe. Merely saturating a permission and declaring projections of different proofs definitionally identical are different changes to a proof-relevant theory.

**Missing compatibility.** At a neutral universal clause the output is a family of witnesses at parameter substitutions. The finite projection recipes and (S-conj) say how to move a *given witness*. They do not compare the witness selected by a neutral family at the new parameter with the transport of the old selection. Here transporting the input along a comparison and then taking its bit preserves the old bit. Directly using generic evidence at the new coherence can give the other bit. Even an action that only moved inputs with their transported evidence would need compatibility with the particular **evidence congruence** imposed in §3. This is why a reduction covering just the §2 heads, or just the proof uniqueness of the built-in marks, misses the example.

One possible restriction to test in a subsequent question is to require universal instances to have property-scheme results, or to keep the arguments of neutral proof-relevant universal eliminations rigid, including their evidence. A third possibility is to require a coherent action on those eliminations for the actual evidence relation. These changes exclude this construction. I make no sufficiency claim for them.

**Scope of the answers.** This decides Q1 and Q3. The failure uses only clause (ii) on a reflexive pair, so Q2(i)'s AU variant is false too, with the same least dimension. Distribution and its operad are unnecessary. If “the formers (DES), (BREP) ... and (FULL)” means retaining §1.2 with its declared schemes and restricting §2, the object example still works, even using BREP explicitly in \(B_{\rm lim}\). The raw non-inhabitation for the larger theory implies the one for the smaller theory. Removing user schemes altogether would change §1.2. The other parts of Q2 are conditional on Q1 being out of reach. This result does not decide (G) in isolation or assert that any of the listed built-in lifting rules fails fibre uniqueness.


## 7. Checks and boundaries of the result

Run from the repository root with the native checker on the path.

~~~sh
kcheck notes/conjectures/answered/semistrict-surface-heads-r7-2026-12-22.ktt
python3 notes/conjectures/answered/semistrict-surface-heads-r7-check-2026-12-22.py
~~~

* [The native test](semistrict-surface-heads-r7-2026-12-22.ktt) checks 13 items. Both coherence heads are accepted at the literal common boundary. There is even a raw comparison between the input cells. The raw identity fails at the comparison type, also after substitution, because the two generic heads differ.
* [The finite calculation](semistrict-surface-heads-r7-check-2026-12-22.py) checks the induced bits and selected fields in 768,000 evidence substitutions and specialization of the reflexive clause (ii) in 27 cases. It includes repeated slots, intro and generic evidence on the very same cell, and transport. In particular the two different selected fields are present before identifying the parameters by (ii).
* Neither executable implements R7's entire theory. The universal elimination, the derivation induction and the non-inhabitation argument are on paper. The native test alone would not even be evidence of non-inhabitation of the input comparison type, since it also exhibits an inhabitant of that type.

The counterexample uses three specific features together. A parameter telescope can have a marked variable, (S-coh′) is an evidence form with its own projection recipe, and the result of a universal clause can have proof-relevant projections. Restricting parameters to unmarked telescopes, erasing the generic evidence constructor to an intro before **any** use of evidence, or giving neutral universal instances naturality as extra data would require separate analysis. None of those restrictions is in R7. In particular the computation of a projection **out of** generic evidence is respected here. That computation is not an equation replacing the evidence itself everywhere inside another substitution.
