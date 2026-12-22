> **Filed 2026-12-22 (thread "Settle what the surface may identify", ledger S66(c)).** This is the researchers' answer to the revised r7, [pinned at 541706ea](https://github.com/AHartNtkn/CaTTExp/blob/541706ea/notes/conjectures/outbox/semistrict-surface-heads-r7.md). The prompt stays in the outbox and is revised in place.
>
> **Claim.** Q1 is false in dimension 1, also for ≈_{AU}, by the right unit law at one arrow. An instance of a universal clause, at a parameter typed only by conversion, has a result that is a T-type. That is because FULL's body has an inferred, undisplayed boundary, and the result's rigid arguments match literally. A raw interpretation reading evidence labels separates the two sides. §4.1 avoids (S-coh′).
>
> **Checks run on filing.** `kcheck` on the .ktt: 27 items, 0 failed. The script: 882 clause substitutions and 745 binder tests, controls passed. The independent check finds the counterexample correct at argument level, and the universal clause inessential (`../../reviews/semistrict-surface-heads-r7-revised-analysis-check-2026-12-22.md`, PR 2081). The diagnosis and the chosen condition (displayed boundaries) are in `../conservativity-reduction.md` §9, "Erased boundaries".

# Revised R7 | A universal clause on endomorphisms

**Q1 is false in dimension 1**, also for the AU variant. The only surface step needed is the right unit law on a 1-cell. No two distinct rigid applications are identified. The new issue is that a term argument to FULL has an **inferred** type. A substitution can be illegal in T because of an equation on the faces of a parameter, while the result of the substitution, including the arguments of a rigid head, is already a T-expression. The recipe below exploits this without adding an equality premise to any rule.

I use [the revised R7](https://github.com/AHartNtkn/CaTTExp/blob/541706ea/notes/conjectures/outbox/semistrict-surface-heads-r7.md) at `541706ea`, including (INV-pt) and the quantifier over further pure mark rules, with §§1–3 as stated and item 10 for the raw separation. In particular the term \(s\) in a universal clause is a term over the indicated telescope. It need not be a word. I use a clause independent of the cell bearing the scheme. I use no suspension operation, scheme closure certificate, or additional rule. Fix the declaration list below. The assertion with user schemes must hold in particular for this list.

## 1. Three declarations, in order

**An auxiliary property \(H\).** On a 2-cell take the empty extension, with zero existential and zero universal clauses. This is a property by the definition in §1.2. There are no projections to compare, at any depth. Every 2-cell has the empty (S-intro) evidence. At a coherence-case head the generic check for (S-coh′) also succeeds, with no obligations. Use the corresponding evidence constructor when indicated. Like item 5, I distinguish evidence constructors in the raw syntax. Contractible uniqueness of a property does not give a definitional equality. In particular the evidence in a marked substitution and in a FULL introduction is written, even for a property.

**An opaque definition \(O\).** Its arity and declaration are
\[
        (U,V:\star,\ r,s:U\to V,\ t:(r\Rightarrow s)^H)
                      \ \vdash\ O:\star .
\]
Use body \(\top\) and no exported marks. In an application below I write every argument, including the evidence. Section 2.1 gives no equation with its body.

**Notation for ordinary expressions.** For *any* 2-cell \(a\) with \(H\)-evidence \(e\), put
\[
\begin{aligned}
 F_a &= {\rm Full}(\top\,;\,y.\ a\ H),\\
 J_{a,e}(x)&=\langle x\rangle_{F_a,e}:\top\to F_a
                 &&(x:\top\to\top),\\
 c_{a,e}(x)&=1_{J_{a,e}(x)},\\
 G_{a,e}&={\rm Full}(\top\,;\,x.\ c_{a,e}(x)\ H).
\end{aligned}
\]
The premise for \(J\) over a fresh \(w:\top\to\top\) asks for the mark of \(a\), since the first body ignores \(y\). Use \(e\) weakened to this context. The second body **uses** \(x\). Take
\[
 p=\langle 1_\top\rangle_{G_{a,e}}\,;\,\iota_{G_{a,e}},
 \qquad j=J_{a,e}(p),
 \qquad b={\rm FULL\text{-}mark}_{G_{a,e}}(p).
\]
The outer introduction uses empty intro at \(c_{a,e}(w\,;\,1_\top)\). The point \(p:\top\to\top\) literally ends in the required inclusion. Thus \(b\) is evidence of \(H\) at \(1_j\). Finally set
\[
                  Z(a,e)=O[\top,F_a,j,j,1_j\,;\,b].
\]
All these are abbreviations to expand before substitution. In particular \(Z\) is **not** an operation taking the disk of \(a\) as arguments. The disk displayed on \(O\) is the disk of \(1_j\). The cell \(a\) occurs as the term body of \(F_a\), and \(e\) occurs in the introduction into \(F_a\). There is no argument naming the two faces of \(a\) separately. In §2.4 the body is \(y.c\ {\rm ms}\), with no additional slot for the inferred type of \(c\). The hypotheses of the formation judgment are checked, of course.

**The universal scheme \(P\).** For a 1-cell \(g\), give it just the following clause. Write \(!_{A}:A\to\top\) for the empty-cone introduction with apex \(A\).
\[
 \begin{aligned}
 \Pi &= (i,k:\star,\ u:i\to k,\ a:(u\Rightarrow u)^H),\\
 P(g)&:\qquad \forall\delta:\Pi,\quad !_{Z(a,{\rm hyp}_a)}
                                      \text{ carries }{\rm inv}.
 \end{aligned}
\]
Here \({\rm hyp}_a\) is the evidence of the marked parameter. This is a finite parameter context and a single well-typed term over it, formed using only the preceding declarations. It uses no recursion. The universal test is constant in \(g\) and both its faces. Thus the parameter and test families along a change of \(g\) are constant. In particular their transport needs no action of \(O\) on a change of \(g\). There is no intro for \(P\). We will use a marked assumption.

## 2. Type and surface inhabitant

Work in \(x,y:\star,\ f:(x\to y)^P\). On the ordinary one-arrow disk \(D=(i,k:\star,h:i\to k)\) take the right unitor head
\[
 a_0={\rm coh}_{D,\ (h\,;\,1_k)\to h}[x,y,f]
                : (f\,;\,1_y)\Rightarrow f .
\]
This is the coherence case, with full support on both faces. Let \(e_0\) be (S-coh′) for \(H\) there. The raw goal is
\[
                          \boxed{\ \top\longrightarrow Z(a_0,e_0)\ } .       \tag{1}
\]
Section 1 formed this type for arbitrary faces. Neither the goal nor its context needs conversion.

In the surface use \(f\,;\,1_y\approx f\) to check
\(\delta=(x,y,f,a_0\,;\,e_0):\Pi\). This is the only conversion. Substitution into the clause now gives evidence of invertibility of \(!_{Z(a_0,e_0)}\). Apply (DES) for either inverse. It has type (1).

Here is a check on literal equality in that step. In the clause \(F_a\) becomes \({\rm Full}(\top\,;\,y'.a_0\ H)\). The intro with argument \(x'\) has evidence \(e_0\) weakened under its point binder. Consequently the second body is exactly \(1_{\langle x'\rangle_{F_{a_0},e_0}}\). Both the outer intro evidence and the FULL-mark tree are the ones in §1. The four entries before \(1_j\) in \(O\) are \(\top,F_{a_0},j,j\) on both sides. The parameter \(u\) has **no free occurrence** in this expanded test term. It occurs in the type of the parameter \(a\). The coercion rule changes no syntax of \(a_0\). This is why neither opaque congruence nor congruence of a neutral elimination is required.

## 3. Separation in all of T

We interpret raw derivations in the theory of item 10. Write \(0=\mu(X)\) for the empty initial model and \(K\) for the limit of the one-object diagram at \(\top\), with empty bound context. The latter is terminal up to equivalence and syntactically distinct from \(\top\). The key is to interpret some applications of \(O\) by \(0\) and others by \(K\), compatibly with the substitutions required by the rules. Testing whether an arbitrary actual argument happens to be a unitor would fail this check. There are two distinct safeguards in the following construction.

### 3.1. Two tests on evidence

Use labels \(n,r,b\) on evidence for \(H\). They are metatheoretic. No mark rule gains a test.

1. Label (S-coh′) by \(r\) exactly at the generic head \((D,(h\,;\,1_k)\to h)\) of §2, up to renaming. Other (S-coh′) evidence has label \(n\).
2. At a (FULL-mark) evidence node look at the **generic body of the indicated inclusion**, before plugging in the point. Label it \(b\) if the body has form \(1_{\langle x\rangle_{F,e}}\), where \(x\) is the point bound by that FULL, the inner introduction is into a FULL with sole test \(H\), and its premise evidence \(e\) has label \(r\). Ignore the spelling of \(F\)'s body and all implicit identity arguments. In every other case label this node \(n\).
3. Empty intro and conjugation have label \(n\). In particular a transported proof is not (S-coh′). A marked variable takes the label of the evidence given to it. There are no fields or universal clauses supplying \(H\) in our declarations, and \(O\) exports no mark.

The FULL-mark node here is the evidence of §1.2. It has the FULL whose mark rule is used, with its point and inclusion. Read the body inside that rule instance before substitution. This matters, for example, if the tested body ignores the point.

Two facts are needed.

**Exclusion.** In raw syntax a label \(r\) cannot be supplied at an endomorphism \(u\Rightarrow u\). At that head the actual faces are \(v\,;\,1_z\) and \(v\). The former strictly contains the latter. They cannot be identical finite terms. Raw typing is unique. This remains true for every substitution into \(D\), including substitutions containing former applications. No claim is made that the two faces fail to be isomorphic.

**Stability.** When substituting into the argument of a coherence, its generic head stays fixed. For the second test there is a separate issue. A free variable can become an introduction on substitution. It cannot become an introduction **at the fresh bound \(x\)** under the binder. In detail, lift the substitution under \(x\), renaming first. Every substituted free variable has image weakened from outside \(x\). If the body after substitution is an identity at an introduction at \(x\), it contains \(x\). Thus its identity head cannot have come from a substituted variable. Its argument contains \(x\) too, so the introduction head cannot have come from a substituted variable either. Its map argument is literally \(x\), which can only have been \(x\). The inner FULL parameter is displayed on the introduction. The test on its marks is fixed under substitution. The remaining test on the premise evidence commutes by the first test and the variable clause. This argument concerns the behavior of syntax under capture-avoiding substitution. There is no reduction of a β cell, an opaque head, or a destructor to a variable. In this signature the user schemes have no existential projections at all, and the one universal clause returns built-in inverse evidence, never \(H\). Hence computation of user eliminations cannot manufacture one of these term heads.

Equivalently, give auxiliary \(H\)-parameters labels, pulling them back along a substitution by reading the actual evidence. The two tests commute with that reindexing. For exclusion, a label \(r\) on an auxiliary hypothesis means it has been instantiated by the indicated head. At a free, uninstantiated hypothesis use \(n\). In particular a hypothesis of the type in \(\Pi\) can never receive \(r\) by a raw instantiation. No binder of §2 binds an \(H\)-marked variable. Thus in all body substitutions, even substitutions at arbitrary positive models, the labels computed before substitution are unchanged. The use of the bound \(x\) in test 2 is essential. Looking at the root of the *specialized* \(j\) instead would not prove this statement.

### 3.2. The translation

Keep \(H\). Replace \(P\) by the empty property on 1-cells \(P^*\), and send its evidence to empty intro. There is no field of \(P\) to interpret. At an application of the opaque definition set
\[
       [O[U,V,r',s',t\,;\,e]] =
       \begin{cases}
         0 & \text{if the label of } e \text{ is } b,\\
         K & \text{otherwise}.
       \end{cases}
\]
This has type \(\star\) in both cases. Removing the declaration of \(O\) this way uses precisely (op) with no exported marks. There is no rule requiring this reading to agree with the admission body.

At a raw instance of the clause of \(P\) the parameter has type \(u\Rightarrow u\). By exclusion its evidence has label different from \(r\). The indicated FULL-mark node in \(Z\) therefore has label \(n\). Hence for **every raw instance**
\[
               [Z(a,e)]=K,\qquad [!_{Z(a,e)}]=!_K .
\]
Interpret the resulting inverse evidence by one fixed proof of invertibility of \(!_K\). Take \(q:\top\to K\) by Λ on the singleton cone \(1_\top\). Any two maps into \(\top\) have an invertible comparison by Λ on cells on the empty transfor. Thus \(q\,;\,!_K\) compares invertibly to \(1_\top\). For \(!_K\,;\,q\) and \(1_K\) compare their projections into \(\top\) in the same way. This is a singleton transfor with invertible top component, so Λ on cells into \(K\) supplies the other invertible comparison. These are finite inverse evidence, used unchanged under weakening. Using \(K\) keeps the syntactic special case of (INV-pt) unchanged.

To be precise about computations, first read instances at conjugations by §1.2. They transport parameters back, take an instance and conjugate the answer. The inner instance still has a raw parameter of \(\Pi\), so the same argument applies. Translate the surrounding inverse-evidence operations as written. For the constant family the original parameter itself is also available as a lift. The translation does not require these choices to give equal DES terms. DES at the translated evidence is an ordinary DES application. There is no equation on it to check. With computed evidence expanded, the neutral \(P\)-source is a variable or, if allowed, a FULL-mark node. Neither can be replaced by nonneutral \(P\)-evidence by a §2 body substitution. There are no exported \(P\)-marks or user certificates.

Here are the remaining details of derivation induction. They specify the extent of the substitution claim, since a translation of just the two closed objects would not suffice.

- Work with expanded expressions over the goal context and its rule extensions. An ordinary explicit substitution into a telescope is checked entry by entry, with the label of each marked argument supplied at its variable. One can equivalently expand structural substitutions first. The only exceptional user telescope evaluated as a template is \(\Pi\), handled above. For ordinary binders no auxiliary label assignment is needed. Section 3.1 gives literal commutation at \(O\) with substitution for bound variables. At a neutral instance the target evidence is fixed and closed, so commutation holds there too. On introduction, conjugation and all built-in evidence trees use structural substitution. Computed user instances are expanded as above. Neither \(H\) nor \(P\) has a projection that can compute a term. In particular there is no general assertion that an arbitrary syntactic test on an open argument commutes with β.
- Variables, arrow types, pure coherence heads and their argument telescopes are interpreted entrywise. A marked hypothesis for \(P^*\) can be discharged by empty intro. The substitution into a marked slot still contains evidence. The generic Gray tests are unchanged, since neither FULL nor \(O\) nor the universal test is part of a pure generic face. Inverse and pseudo evidence use the same rules on the translated cells, including the relative and clock cases. An instance supplying built-in inverse evidence was checked separately. No use is made of a reflection principle for marks.
- In (INV-pt), the translated \(W,Z,\alpha\) still do not mention the fresh point \(w\). Translate the pseudo premise and apply induction to the inverse premise under \(w:\top\to[W]\). The resulting cell is literally \(w\,;\,[\alpha]\), since whiskering is structural. Reapply (INV-pt). Its new binder has no \(H\)- or \(P\)-mark. Even the decision procedure's exception at \(W=\top\) presents no new case. The only replaced object head is \(O\), and neither \(0\) nor \(K\) is the empty-diagram limit. The pseudo premise uses the translated original proof, without any appeal to the conclusion being established.
- Translate positive and diagram contexts entrywise. Replacing an object subterm by a closed constant cannot introduce a sort occurrence, and fixed objects are allowed. The two replacement objects have no parameter dependencies. The only new initial-model expression introduced by the two choices for the opaque object is the empty unbased one with no operations or cell entries, a free sort in (T-init). Parameter tests with witnesses retain the translated witnesses. The admissible entry marks and diagram marks do not include \(H\) or \(P\). Companion and base substitutions use the same commutation under ordinary binders. Computed shape expressions on the pure index are unchanged before substitution.
- Thus BREP including all β types, legs, cone cells and higher introductions can be reapplied with the translated bodies. FULL on \(H\) still uses the same property, and FULL on \(P\), if used, has \(P^*\) available. For a FULL introduction the generic marked premise is exactly at the translated body applied to the translated generic composite, by commutation under the point binder. A FULL-mark at \(H\) still has the displayed inclusion, and at \(P^*\) one can use empty intro. In particular translation of an evidence **argument to \(O\)** reads its source label before translating the argument. This avoids any need to recover labels in the target.
- SUB and its component tests, the walking-cell, pullback and fibration data, (FIB-tr) with its distinguished comparisons and lifts, descent including its one boundary identification, localisation, truncation and the planar and gap rules use their original constructors with the translated premises. Generic variables in these tests are not \(H\)- or \(P\)-marked parameters. The generic planar side conditions do not admit \(O\) in their templates. Tests of distinguishedness by an invertible comparison retain that comparison. Substitution of an arbitrary diagram into a chosen pure expression is just substitution into a term with no occurrence of the exceptional symbol. This covers the chosen expressions whatever their prescribed representatives.

In this induction possible extra *derivations* of a mark after translation cause no difficulty. One replays the given derivation. In particular no decidability or uniqueness of mark derivations is assumed. Structural substitution of a proof involving a formal marked hypothesis can always be performed in the source before this induction. The reason this suffices is that the substitutions one must still perform **in the target rule itself**, notably β, do not bind such a hypothesis. The universal test has its own check for all raw arguments. This distinguishes the argument from assigning unrelated values to opaque applications at two arbitrary spellings.

### 3.3. The contradiction and the dimension

For \(a_0,e_0\) the inner evidence has label \(r\). The outer FULL-mark node has label \(b\), with the bound point used exactly as required. So (1) translates to \(\top\to 0\). The translated context admits the closed substitution \(x=y=\top,\ f=1_\top\) with empty intro for \(P^*\). A raw inhabitant would contradict §4 item 10. No claim about a semantics of arbitrary opaque functions is needed.

The only degree-zero type is \(\star\), already inhabited by \(\top\) in every context. Thus 1 is least. This argument works for every choice in §7. The example uses only the one-arrow generic coherence, the terminal and empty constructions, FULL, an opaque object, scheme evidence and DES. The other rules matter in excluding a raw proof.

## 4. Q3 and scope

The failed raw premise is **typing the substitution into \(\Pi\)**. The two faces must literally be one \(u\). It is not a refusal to recognize a composite ending in an inclusion. Both FULL tests have empty-intro evidence everywhere, the point ends in the displayed inclusion without any rewriting, and (S-coh′) succeeds on the actual head. The interpretation reads proof constructors that already passed. The only use of conversion in the derivation is the ordinary typing of a cell at a different arrow type.

In particular even allowing the auxiliary property \(H\) unconditionally at every cell of the right dimension adds no needed witness. If one adds a separate evidence constructor for that permission or for a match modulo ≈, give that constructor label \(n\) and translate it by empty intro. If one broadens the permissible points in the same FULL-mark node at \(H\), keep the test on its generic body, which does not look at the point, and translate the evidence by empty intro. Neither change affects the exclusion at \(u\Rightarrow u\). Thus this is not a failure solely of a written-form mark match. Allowing *ill-typed substitutions* on account of convertible types is exactly the surface extension in question.

Two syntax choices are material to the result. Requiring a separately displayed disk of the tested cell in every FULL body, including its inferred endpoints, would put \(u\) back into the term in §2. Restricting the terms of universal clauses to a pure fragment would disallow the clause in §1. Neither restriction occurs in revised R7. The latter issue is separate from whether a more restrictive scheme language in another specification admits the example. I use the finite marked extension and (S-∀) of the question as written.

The new Q1 asks for conservativity **for every extension** by further pure mark rules. The empty additional list is already a counterinstance, with (INV-pt) present. For a nonempty example one can also add the pure rule from a typed 2-cell to its \(H\)-mark, justified by empty intro. Treat its evidence as \(n\) and translate it by empty intro. More generally the argument persists for extensions whose rules replay under §3.2 with no new binding or computation of the tested evidence. No assertion of non-inhabitation after every possible strengthening is needed to refute the universal claim. The clause defining \(P\) is an ordinary user declaration of §1.2, not a proposed extra pure mark rule. No step of ≈ reads a mark.

Q2 was conditional on Q1 being out of reach. The same negative answer already settles its AU part. The example makes no assertion against the smaller signature in Q2(ii), or against FU or gluing at supplied changes.


### 4.1. Variant avoiding (S-coh′) altogether

Before \(O\) declare a second opaque symbol
\[
          D\vdash m:(h\,;\,1_k)\Rightarrow h
\]
with body the right unitor and exported mark \(H\), checked by **empty intro**. Now use \(a_0=m[x,y,f]\), \(e_0={\rm opq\text{-}mark}_m\). In test 1 give \(r\) only to this exported evidence and give \(n\) to every (S-coh′). Keep \(m\) with its original declaration in the target. A substitution into its arity preserves the symbol and the evidence constructor. Its two raw faces are again \(v\,;\,1_z\) and \(v\), so all of §3 goes through unchanged. After the final closed substitution the unused \(m\) can be unfolded. In particular the mark on this new input is available by declaration, independently of any coherence recognition. The outer FULL-mark proof still uses an actual inclusion.

## 5. Reproducible checks

From the repository root with the checker on the path, run

~~~sh
kcheck notes/conjectures/answered/semistrict-surface-heads-r7-revised-2026-12-22.ktt
python3 notes/conjectures/answered/semistrict-surface-heads-r7-revised-check-2026-12-22.py
~~~

- [The kernel vignette](semistrict-surface-heads-r7-revised-2026-12-22.ktt) has 27 items and zero failures, including expected rejections. It uses the available inverse mark in place of the user property. It checks the two faces and the raw diagonal obstruction, formation at unequal faces of the nested FULL terms and the opaque result, and the faces of the separately sealed variant. The checker uses its own abbreviated evidence syntax. Separation specifically uses the user property because the built-in inverse mark can occur on bound variables.
- [The syntax test](semistrict-surface-heads-r7-revised-check-2026-12-22.py) checks literal substitution into the displayed tree, the exclusion and label calculation on 882 cases and the fresh-variable argument on 745 cases. It includes negative controls for storing the disk separately and recognizing an introduction without a bound argument. The binder stress cases are syntactic and need not be well typed.

The general scheme rules, surface derivation and all-rules separation are on paper. Neither finite test proves non-inhabitation.
