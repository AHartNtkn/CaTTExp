> **Filed 2026-12-22 (thread "Settle what the surface may identify", ledger S66(c)).** This is the researchers' answer to r7 with (D), [pinned at c52aa8b6](https://github.com/AHartNtkn/CaTTExp/blob/c52aa8b6/notes/conjectures/outbox/semistrict-surface-heads-r7.md).
>
> **Claim.** Q1 as quantified (over further pure mark rules) is false in dimension 1. A further rule with a generic premise over f : W → W uses its specialization at f := 1_W, where i ; f and f ; i become literally equal. Evidence repaired in the generic premise then specializes differently inside an opaque application. The case with no further rules is left open.
>
> **Checked** correct (`../../reviews/semistrict-surface-heads-r7-display-analysis-check-2026-12-22.md`, PR 2148). The check also finds that BREP/INIT has the same shape, so Q1 fails with no further rules. The design response, faithfulness modulo unfolding, is in `../conservativity-reduction.md` §9.

# R7 with (D) | Specialization of a marked family

**Q1 as quantified in §6 is false. The least dimension is 1.** The same counterexample settles Q2(i) for the same class of extensions. It uses one **pure mark rule** as permitted in [the request](https://github.com/AHartNtkn/CaTTExp/blob/c52aa8b6/notes/conjectures/outbox/semistrict-surface-heads-r7.md) §3 (version of PR 2119, commit `c52aa8b6`). All term formers are those of §§1–2. No rigid former is made congruent. The new rule has no pattern on the map it marks. This also answers Q3.

Q1 quantifies over all finite sets of further rules. One admissible extension therefore suffices for a negative answer. The case of the empty set remains separate. The example needs no change to the text of (D), including its exception for mark leaves. The separation uses the non-degeneracy in §4 item 10 at the same strength as item 5.

The idea is that specialization need not reflect raw typing. With \(i=1_W\), the two expressions
\[
                     i\,;\,f \qquad\text{and}\qquad f\,;\,i \tag{1}
\]
are convertible at a variable \(f:W\to W\). At \(f:=i\) they are **literally equal**, even with all their boundaries displayed. A rule can use a premise over \(f\) and use its specialization in a second premise. Repairing the first premise by composition with a coherence can change the specialized evidence in a rigid argument of the second premise.

## 1. The extension

Declare \(H\) on 2-cells to be the closed scheme with no clauses, as in §4 item 5. Write \(\epsilon(t)\) for its empty (S-intro) at \(t\). This is a property. Its semantic structure at any subject is the empty tuple. Its raw evidence has constructors, including evidence exported by an opaque declaration. Section 1.2 includes the evidence in substitutions, and §3 distinguishes (opq-mark) as neutral. In particular \(\epsilon(t)\) and the exported evidence of \(H\) at \(t\) are different arguments to a rigid former.

### 1.1. One further rule

Use arbitrary \(\Gamma\vdash W:\star\), \(i=1_W\), and a fresh \(f:W\to W\). Take the following premises.
\[
\begin{array}{ll}
 \Gamma,f:W\to W &\vdash a:(i\,;\,f)\Rightarrow f
                       \quad\text{with evidence }e\text{ of }H,\\
 \Gamma,b:((i\,;\,i)\Rightarrow i)^H &\vdash F:\star .
\end{array}                                                     \tag{2}
\]
In \(\Gamma\) put \(t=a[i/f]\), \(d=e[i/f]\) and abbreviate the two **ordinary substitutions**
\[
              F_0=F[t,\epsilon(t)/b],\qquad F_1=F[t,d/b].
\]
In both substitutions the judgment at \(b\) has exactly the boundary \((i\,;\,i)\Rightarrow i\). The maps on the prefix are identity substitutions. Complete the rule by
\[
\frac{(2)\qquad
      \Gamma\vdash l:F_0\to\top\ {\rm inv}\qquad
      \Gamma\vdash V:\star\qquad
      \Gamma\vdash p:V\to F_1\ {\rm inv}\qquad
      \Gamma\vdash z:V\to\top}
     {\Gamma\vdash z\ {\rm inv}} .                               \tag{3}
\]
Use the normal evidence convention for the two inverse premises. One may also display the formation judgments for all the substituted expressions. Rule (3) takes an arbitrary map to the terminal object and witnesses that its domain is terminal up to equivalence. The equivalence \(p\) allows any presentation of that domain.

### 1.2. Checking the conditions of §3

*Soundness.* In the interpretation of item 10 the forgetful projection of the context extended by \(b\) to the same extension without its \(H\)-mark has singleton structure fibres. Indeed the product defining the fields and instances of the empty extension is empty-indexed. Both substitutions have the very same underlying cell \(t\) and the empty structure. Thus the pullbacks of the object \(F\) are equivalent, naturally in the context. This argument only uses interpretation of substitution for a family over that context. In particular, no semantic choice of a naturality operation for a new symbol is required. The equivalences \(p,F_1\simeq F_0,l\) exhibit \(V\simeq\top\). Every map \(V\to\top\) is equivalent to their composite, so \(z\) is invertible. This check works for open premises, and independently of which opaque symbols are later used. It gives the interpretation of the rule by the existing property of being invertible.

*Syntax.* The conclusion is a property mark and adds no term. Its subject and type are the last premise verbatim. Neither the result nor any index in the rule is computed by inspecting syntax. The only instantiations are substitution at \(i\) and substitution at a marked variable by the specified terms and evidence, as in §1.2. The rule works with arbitrary \(a,e,F,l,V,p,z\) of the displayed judgments. In particular it does not ask for a unitor, an identity, an opaque application, any specific evidence constructor, equality of two writings, or a term that checks at two types. Even \(p\) can be any equivalence. The premise contexts extend by fresh variables and both instantiations commute with substitution on \(\Gamma\). The rule is one finite schema.

All terms, including those in the premises, use (D). The conclusion can be used by the pure mark leaf of (D) at \(z:V\to\top\) with mark inv. Section 3 does not prohibit a bound premise in a pure mark rule or require all its generic variables to be unmarked. The rule concludes only the built-in mark inv. It creates no closure or entailment rule for \(H\). In particular it does not identify evidence inside any rigid argument. Rule (3) never reads an opaque body.

## 2. The type

Use the following two opaque definitions of §2.1. They are independent, and both bodies check without any previous opaque definitions.

1. On \(D=(X,Y:\star,h:X\to Y)\), declare
   \[
                       R[X,Y,h]:(h\,;\,1_Y)\Rightarrow h
                          \quad\text{with mark }H .
   \]
   Use the right unitor coherence with those faces as body, with empty intro evidence. Both faces have full support and equal strict image. Write \(\rho(h)\) for its (opq-mark) evidence at the application of \(R\).
2. On \((X,Y:\star,u,v:X\to Y,\ c:(u\Rightarrow v)^H)\), declare \(O:\star\) with body \(\top\) and no marks. Write \(O[X,Y,u,v,c;d]\) with the marked substitution explicit.

For the example set \(W=\top\), \(i=1_\top\). Drop only fixed object parameters on \(R\). In the **raw** syntax let
\[
\begin{aligned}
 r &= R[\top,\top,i]:(i\,;\,i)\Rightarrow i,\\
 A &= O[\top,\top,(i\,;\,i),i,r;\epsilon(r)],\\
 B &= O[\top,\top,(i\,;\,i),i,r;\rho(i)] .
\end{aligned}
\]
Here the third argument in both lists is the composite \((i\,;\,i)\), the fourth is \(i\), and the fifth is \(r\). Both evidence subjects are \(r:(i\,;\,i)\Rightarrow i\), with the same scheme \(H\). Only the evidence constructor differs. The question of inhabitation is
\[
            \boxed{\quad l:(A\to\top)^{\rm inv}\ \vdash\
                                   \top\to B .\quad}               \tag{4}
\]
The displayed substitution domains are weakened as appropriate in this context. No equality of \(A\) and \(B\) is used.

### 2.1. Surface derivation

In (2) choose \(a=R[\top,\top,f]\), \(e=\rho(f)\). Their original source is \(f\,;\,i\). Apply the two unit laws
\[
                       f\,;\,i\ \approx\ f\ \approx\ i\,;\,f
\]
to the term judgment and to the subject of the evidence by the last conversion rule of §3. The premise now records the source \(i\,;\,f\). This is the only use of conversion.

Choose the raw body
\[
            F=O[\top,\top,(i\,;\,i),i,b;{\rm hyp}_b].
\]
After substituting \(i\) for \(f\), even the source written **by conversion** is exactly \(i\,;\,i\), the source of the application \(R[\top,\top,i]\). Every object, face, rule name and mark of the specialized evidence agrees with \(\rho(i)\). In particular this uses the original exported mark at its original type *after specialization*. The two substitutions in (3) give literally \(F_0=A,\ F_1=B\).

Use \(l\) from (4), \(V=B,\ p=1_B,\ z={!}_B:B\to\top\), the empty-cone introduction. The identity is inv. Rule (3) gives \(z\) inv. Either inverse from (DES) has type (4). The derivation works without distribution and without clause (ii).

Notice where (D) applies. The open judgment over \(f\) cannot occur as written in a raw goal. It does not occur there. Its **specialization** is a legal raw judgment with that very display. Even if one kept the entire derivation of (3) as evidence on DES, its occurrence would be in the inhabitant alone. Nothing here requires omitting a premise in a rigid application.

## 3. Raw separation

Use exactly the declarations above, with no other user schemes, certificates or extra rules. I translate a raw proof into the original theory **without (3) or \(O\)**. Keep \(H\) and \(R\). The translation is a syntactic proof transformation. Its interpretation of the opaque symbol need not agree with the sealed body, which has no rule connecting it to the application. This is separate from the semantic soundness check of (3).

### 3.1. The invariant at the generic premise

Call an \(H\)-evidence argument *selected* if its constructor is (opq-mark) of \(R\). All other constructors are unselected, including \({\rm hyp}_b\), empty intro, (S-coh′), (FULL-mark) and conjugation, even conjugation of selected evidence. Read the constructor in the source before performing any translation. This is an analysis of proofs in the metatheory. Rule (3) does not use this classification.

**Lemma.** In every *raw* instance of (2), \(e\) is unselected and \(e[i/f]\) is unselected.

Indeed, selected evidence can occur only on \(R[X,Y,h]\), whose raw target is \(h\). By unique typing, if its type is \((i\,;\,f)\Rightarrow f\), then \(h=f\), \(X=Y=W\). Its raw source would have to satisfy the syntactic identity
\[
                           f\,;\,i = i\,;\,f .
\]
The first factors are a fresh variable and an identity head. This is impossible, including when \(W=\top\) or when other assumptions give cells between the two composites. Specializing \(f\) does not substitute into an \(H\)-marked variable. In particular it cannot change an \(H\)-hypothesis to (opq-mark). No constructor of \(H\) computes to that exported evidence under substitution. There are no user projections, universal clauses or certificates in this signature. This proves the lemma.

The converse inference from specialization to the generic context fails. The evidence \(\rho(i)\) is selected at the required specialized boundary. It has no such raw generic antecedent, although the surface exhibited one.

### 3.2. Translation on expressions and substitution

Let \(0=\mu(X)\) with no operations and let \(K\) be the limit of the singleton diagram at \(\top\) with empty bound context. Write \([\,\cdot\,]\) for the translation.

- Replace an \(O\)-application by \(0\) for a selected evidence argument, and by \(K\) otherwise. Both are closed objects weakened into the translated context. There are no exported marks of \(O\).
- Translate every retained \(H\)-evidence argument by empty intro on the translated subject at its translated boundary. In particular, when translating an application of \(O\), **first** read its source argument as above. The test is never performed on the erased evidence.
- Keep all remaining constructors and translate their complete judgments, including the bodies and boundary annotations. Keep inv leaves at their translated subjects. Section 3.3 gives the derivation justifying each such leaf.

Here is the required substitution statement. For substitutions on ordinary bound variables, and also on \(H\)-marked variables supplied with **unselected** evidence, translation commutes with evaluation, using empty intro for the supplied \(H\)-evidence. In particular for a body \(F\) as in (2) and either \(d'=\epsilon(t)\) or \(d'=d\) from a raw use of (3),
\[
         [F[t,d'/b]]=[F]\big[[t],\epsilon([t])/b\big].
                                                               \tag{5}
\]
This is equality of fully displayed expressions. The prefix variables are unchanged. For an identity on a prefix one may use its identity substitution, since the translated body already uses empty intro at every occurrence of an \(H\)-hypothesis.

To prove this, lift the substitution under fresh binders and induct on expressions with their recorded judgments. A selected argument remains an export of \(R\). An unselected argument remains unselected. The only root that could be replaced is a hypothesis of an \(H\)-marked variable, and the substitution condition is precisely what that case needs. In particular an intro at a variable that is replaced by a term headed by \(R\) stays an intro. This proves the \(O\)-case. At an \(H\)-evidence argument retained elsewhere, both substitutions give the empty intro on the same translated subject, by induction on the subject and its type. All other constructors use substitution on their recorded parts. A displayed domain, binder context or boundary is translated by the same induction. The fixed types of \(R\) involve only variables and pure heads. There are no eliminations of \(H\) with a term result. Thus no computation at substituted evidence can supply an extra term case. This proves (5) by the lemma and also gives \([t]=[a][1_{[W]}/f]\).

There is deliberately **no** claim of commutation with an arbitrary substitution of selected evidence into an \(H\)-marked variable. In fact for the \(F\) of §2.1 that claim would identify \(0\) with \(K\). The relevant checks are as follows.

1. At \(O\) itself the result type is always \(\star\). One checks an object at that type directly, with no substituted body equation. The only other opaque symbol \(R\) has unmarked arity.
2. No positive context, point binder, component test, fibration test or diagram of §2 binds an \(H\)-marked variable to be instantiated by such evidence. For example the marked entries of Δ and Θ in BREP do not include \(H\). FULL can **test** \(H\), but substitutes for an unmarked point. Its \(H\)-proof arguments can be replaced by empty intro.
3. The added rule does bind \(b^H\). Its two substitutions satisfy exactly the restricted statement (5). The other new binder \(f\) is unmarked.
4. In any pure generic coherence template there is no \(O\) and no elimination of \(H\) producing a cell. Marked arguments in a substitution still have evidence, with empty intro for \(H\). The template itself requires no test on the label of such an argument. No user scheme in the example substitutes into a clause body.

Ordinary structural substitutions into derivations may be expanded in the source first. Equivalently one inducts on checking the resulting expression and the finite derivations of the mark leaves. The list above concerns the evaluations that still have to be checked *inside the rules*. Substitution as a metatheorem does not require the proof transformation itself to be a homomorphism for all substitutions.

### 3.3. Rule induction

The nonstructural step is (3). By induction its premises give
\[
               [l]:[F_0]\to\top,\qquad [p]:[V]\to[F_1]
\]
with inverse evidence. By (5), \([F_0]=[F_1]\) literally. Compose \([p]\,;\,[l]\). The composite has inverse evidence by the composition clause. Any two maps \([V]\to\top\) have an invertible comparison, by Λ on cells for the empty diagram and the empty transfor. Conjugating gives inverse evidence for \([z]\).

For clarity, this also gives the **literal mark** if the translated derivation is to reuse a bare inv leaf. Form
\[
                     {\rm Full}(\top\,;\,x.\ [z]:[V]\to\top\ \mathrm{inv})
\]
with constant body. Use the inverse evidence just obtained in (FULL-uni) at \(1_\top\), weakened under the point binder. Apply (FULL-mark) to \(\langle1_\top\rangle\,;\,\iota\). Its conclusion is exactly \([z]\) inv, since even the displayed type is constant in \(x\). This is the constant-body argument of [R6 §6.2](../answered/semistrict-surface-heads-r6-analysis-2026-12-22.md). Thus (3) disappears from the target proof. The argument works even when this mark is used inside another instance of (3), by induction on the given finite proof.

For the other steps the following details check that the interpretation is for the whole signature.

- At the hypotheses and substitution rules translate the telescopes in order. The two exceptional evidence and opaque cases are those of §3.2. The \(H\)-mark on \(R\) remains valid and empty intro is always available. There is no existential field of \(H\) to preserve. The generic coherence tests are unchanged. The arguments, with their required marks, are translated. The built-in evidence rules, including relative witnesses, clocks and DES, use the same constructors on the translated diagrams. In (INV-pt) the new point remains fresh and the translated premise is whiskering by that same point. Neither replacement object is syntactically the empty-diagram limit, so no new \(W=\top\) search exception arises.
- In a positive telescope a replaced object has become constant with respect to its sorts. This introduces no new dependency. Both choices are fixed objects, and the new initial model \(0\) has just one unbased free sort and no operations or cells. The singleton limit uses only \(\top\). Base-model comparisons, companion types, the models and model morphisms translate by ordinary substitution. The cone and transfor expressions on the pure index are unchanged before substitution. The variable-leg, model and β substitutions in BREP therefore give the translated instances of the original types, including under binders. This uses the ordinary-binder part of §3.2 and requires no action of an opaque definition.
- FULL at \(H\) has the same property available. Its intro premise translates at the stated generic composite. At other marks one uses the translated premise proof. Written inclusions in FULL and SUB remain inclusions and the skipped identities remain identities. Component and tail tests have the same translated generic cells. Truncation premises, including parameter witnesses, and the planar and gap tests are preserved. The generic planar side conditions cannot inspect \(O\)-applications in an argument tuple.
- Pullbacks, the fibration data at every level, the distinguished comparisons and lifts of (FIB-tr), the descent datum with its single boundary identification, and the localisation rules are reapplied to the translated premises. All their tests under fresh variables fall under ordinary substitution. The only inserted expressions replacing \(O\) are objects. No directed map or higher comparison head in a required pasting is replaced by a different operation. The same reasoning applies if the globe restrictions (GLB) and the relative groupoid intro of [spec §3.9](../../../spec/03-invertibility-markings.md) are included. Their groupoid, dimension and cell parameters and the inverse-marked comparisons do not substitute for an \(H\)-marked variable.

In particular the proof does not choose a preferred representative of any cone or shape value. A chosen pure expression is re-used with the translated arguments. The separation is uniform in §7's choices.

### 3.4. Contradiction

We have \([A]=K\) and \([B]=0\). A raw inhabitant of (4) would give
\[
                        l:(K\to\top)^{\rm inv}\ \vdash\ \top\to 0 .
\]
This context has a closed substitution. Take \(!_K\) for \(l\) and \(q:\top\to K\) given by the singleton cone \(1_\top\) for its inverse. The comparison \(q\,;\,!_K\simeq1_\top\) is the empty-diagram comparison. For \(!_K\,;\,q\simeq1_K\) compare their projections into \(\top\) by the same argument and lift the singleton transfor by Λ on cells. Its sole top component is inv. These are finite inverse evidence. Unfold the remaining opaque \(R\), if present, in the resulting closed derivation. This contradicts item 10.

The only degree-zero type is \(\star\), already inhabited by \(\top\). Thus dimension 1 is least.

## 4. Q3 and the boundary of the result

The rule does not match any particular written form of \(z\). It accepts every \(z:V\to\top\) on the same data. Its other map premises are witnessed equivalences. Even the subject \(a\) of the generic test is arbitrary at its stated type, and \(H\) holds everywhere by empty intro. There is no failed recognition of a mark to repair by recognizing more spellings. For example, close (3) on its marked subject by admitting any raw \(z':V\to\top\) with \(z'\approx z\). That version is already derivable by putting \(z'\) in its last premise. The failure occurs in the **typing of the generic premise**, before specialization. Admitting evidence at a different generic boundary by conversion is the new typing rule itself. Thus the conditional second demand of Q3 does not arise.

In §4 item 5 the displayed boundary of an illegal parameter would remain visible in a rigid application. Here the specialization is many-to-one on displayed boundaries. The display lemma correctly predicts that all judgments inside \(A,B\) are legal. It gives no lifting from a specified specialized argument to a generic one with that specialization. The raw generic premise has plenty of inhabitants, including the left unitor with empty intro. None gives the selected argument after specialization.

The question would change if further pure mark rules were required to remain valid after *every syntactic replacement* of a generic witness by one with transported evidence, or were restricted to rules with no such binding and specialization. Soundness in item 10 alone tests the empty scheme by its unique semantic structure. It does not impose that stronger condition on an opaque application in syntax. No conclusion about conservativity for just the built-in rules follows from this counterexample.

## 5. A version with just one ordinary binder

There is a second choice of a singleton extension, useful for isolating how little the rule needs. Declare \(H,R,O\) first. **Replace** (3) by its following fixed instance. Set \(W=\top\) and \(i=1_\top\). Retain only the first line of (2), with fresh unmarked \(f\). In the premises for \(l,p\) use these two object templates.
\[
  F_0=O[\top,\top,(i\,;\,i),i,t;\epsilon(t)],
  \qquad
  F_1=O[\top,\top,(i\,;\,i),i,t;d].
\]
Here again \(t=a[i/f],\ d=e[i/f]\). Keep \(V,z\) and the conclusion unchanged. There is no family premise or marked binder. The rule mentions \(O\) in its premises but makes no test on a supplied expression for the presence of this head. It remains sound by the same empty-structure argument, with no appeal to the body. Unfolding the definitions gives the corresponding instance with both objects \(\top\), where the conclusion has inverse evidence directly from \(p\) and the terminal comparison. The surface proof is identical.

There is an even shorter raw proof for this version. Replace \(O\) by the same two objects as before and **retain** every other constructor of \(H\)-evidence, translating its arguments. The lemma in §3.1 gives \(K\) for both templates in every raw rule application. For evaluation under unmarked binders the root test commutes with substitution, since no such substitution replaces an \(H\)-hypothesis. Of our two opaque declarations the only arity taking \(H\) is that of \(O\), whose result type is constant. There is no longer any use of (5) for a marked binder. Sections 3.3–3.4 apply unchanged. Thus even this version needs only specialization at a single ordinary map. The advantage of (3) is that it can be stated before any opaque declarations.

## 6. Reproducible checks

From this directory, with the repository's checker on the path, run

```sh
kcheck semistrict-surface-heads-r7-display-analysis-2026-12-22.ktt
python3 semistrict-surface-heads-r7-display-analysis-2026-12-22.py
```

- The [checker file](semistrict-surface-heads-r7-display-analysis-2026-12-22.ktt) passed 26 items, including two expected rejections at the generic left boundary. It also checks the specialized application, the two comparisons for \(K\) and their inverses, and the comparison used to transfer invertibility to \(z\). It uses the available inv mark on the opaque parameter. It does not implement \(H\), conversion or (3).
- The [finite syntax check](semistrict-surface-heads-r7-display-analysis-2026-12-22.py) distinguishes both written subjects and evidence constructors. It checks 163,220 candidate arguments to \(R\) and 12,768 instances of (5) on trees of sample arguments. A negative control checks that allowing the selected substitution would invalidate the equation.

These tests check specific syntactic steps. The rule induction and the use of item 10 for non-inhabitation are mathematical arguments.
