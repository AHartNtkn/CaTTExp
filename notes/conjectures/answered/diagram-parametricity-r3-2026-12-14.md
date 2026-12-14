# Reifying strong-cylinder tracks of coherence heads in a Gray-shaped CaTT

*A self-contained problem in the type theory of weak higher categories. §1 fixes the type theory, §2 the cylinder contexts and the statement, §3 what is known, §4 the questions.*

**What we are asking for.** In a CaTT-style theory whose side condition is read in the free strict Gray-enriched category (so interchange is directed), every coherence head should be natural along strong morphisms: given two instances of the head's arity joined by a cylinder whose 1-cell legs are arbitrary and whose higher tracks are invertible, the two instances of the head should be joined by an invertible track, built from the theory's own terms. We ask for a proof in every dimension, for every head, with compatibility with substitution and with composition of cylinders, or for the first head where it fails.

## 1. The type theory L

**Base: the Gray variant L of CaTT.** Contexts, types (`⋆`, `u →_A v`) and terms (variables, `coh_{Δ,B}[σ]` with Δ a globular pasting context) are those of CaTT (Finster–Mimram, LICS 2017, arXiv 1706.02866), with one change: the side condition on `coh` is read in the free strict Gray-enriched category 𝔉(Δ) instead of the free strict ω-category. For Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, 𝔉(Δ) has homs ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ) (Steiner's λ, ν and tensor). `coh_{Δ, t → u}` is allowed if either ⟦t⟧ = ⟦u⟧ in 𝔉(Δ) and t, u use every variable of Δ (coherence case), or ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ for the total cell τ_Δ (operation case). Interchange is therefore a directed cell, and its reverse is not derivable. On a single hom this is CaTT's rule. There are no definitional equalities other than substitution; every equation is witnessed by a cell.

**Intended model.** 𝒦 = Cat_(∞,ω), viewed as an oriented category in the sense of Gepner–Heine (*Oriented category theory*, arXiv 2510.10504): objects, functors, lax transformations and their higher cells, composition through Campion's Gray tensor (arXiv 2311.00205). L is sound there: its operation case gives the lax interchanger in the Gray orientation. Some variables carry **marks** (e.g. `inv`), interpreted as invertibility of the cell.

Composition, identities, whiskerings, associators, unitors and interchangers are all coherence heads coh_{Δ,B}[σ] over globular pasting contexts Δ. An L term is **invertible** if it has an L term in the opposite direction and L terms of the two cancellation types, recursively in every dimension (the usual coinductive notion of a weakly invertible cell, formulated with L terms).

## 2. Strong cylinders and the reification statement

Let Δ be a globular pasting context. The **generic strong cylinder context** C_str(Δ) consists of:
- two copies Δ⁻, Δ⁺ of Δ;
- for each 0-dimensional variable x of Δ, a 1-cell variable h_x : x⁻ → x⁺ (arbitrary, not invertible);
- for each positive-dimensional variable y of Δ, a **track** variable ŷ, declared invertible, of the cylinder type obtained by pasting the tracks of the boundary of y. In low dimensions, for f : x → x′ and α : f ⇒ g,
  ```
  f̂ : h_{x′} ∘ f⁻ ⇒ f⁺ ∘ h_x
  α̂ : ĝ · (h_{x′} α⁻)  ⇛  (α⁺ h_x) · f̂
  ```
  and in higher dimensions the track type of y is defined recursively by pasting the tracks of the globular source and target of y, with one fixed bracketing convention (any two conventions differ by invertible coherences).

C_str(Δ) is a finite context but in general not a pasting context. The two inclusions of Δ are substitutions Δ⁻, Δ⁺ : C_str(Δ) → Δ. For an L term t over Δ, the **track type** T(t) over C_str(Δ) is the type of the same shape as ŷ above with t[Δ⁻], t[Δ⁺] in place of y⁻, y⁺ and with the already constructed tracks of the boundary of t in place of the boundary tracks.

**Head-local reification statement (HR).** For every admitted head c = coh_{Δ,B} (in both the operation case and the coherence case), once tracks for the proper boundary subterms of c have been constructed, T(c) is inhabited by an L term over C_str(Δ) that is invertible. These choices commute with substitution, and for two composable strong cylinders the direct track and the pasted track are joined by invertible L terms, coherently in every dimension.

## 3. What is known

Proofs are in the previous round, available at <https://github.com/AHartNtkn/CaTTExp/blob/1d2e6b9964e1b661fc1eb020ddb9899886b4752b/notes/conjectures/answered/diagram-parametricity-r2-2026-12-14.md> (the earlier problem statement followed by Researcher Response 1; Part I and Appendix A.3 treat this statement).
- **(HR) is exactly what is needed** for every L term to have an admissible translation into spans and finite spines of models (strong transition maps): it is necessary (restrict the translation of the judgment Δ ⊢ c : B to one edge) and sufficient for the L fragment (induct on derivations, substituting translated arguments into the chosen head-local witnesses). With it, initial models of positive contexts translate to spans and spines via initial models over bases, and the limit form of initial models is sound.
- **The strict-image shortcut is false.** Relative coherence against images in the free strict ω-category fails in L: on D² ∨₀ D² the two composites (βg)·(pα) and (qα)·(βf) have equal strict images, but the free Gray-enriched category has a cell only in one direction. So (HR) cannot be derived from a strict-image coherence theorem.
- **Interchangers against an invertible track are reversible.** For a lax transformation η and an invertible arrow f with inverse g, η_f has inverse obtained from η_g by whiskering and the unit/counit cells; likewise for a Gray interchanger whose one input is an invertible track. The witnesses have globular pasting arities, so they are L terms.
- **Semantically the cell exists:** in every strict Gray-enriched category, the free Gray cylinder on Δ with the tracks inverted contains a cell between the images of c[Δ⁻] and c[Δ⁺] (the previous round's answer, Appendix A, gives the corresponding weighted-limit construction in 𝒦). The difficulty is purely syntactic: a cell of the free Gray cylinder is not yet a finite composite of admitted heads over globular pasting arities with the exact boundary c[Δ⁻], c[Δ⁺].
- **Related known results for the theory L⁺** (L plus inverses of invertible cells, with every mixed interchanger cell invertible): over every pasting context, parallel L⁺ terms with the same image in the free strict ω-category are joined by an L⁺ term when their dimension is at most 3, and, for terms without inverses, in every dimension when at most two summands of the context have positive dimension. L itself is full on pasting contexts: every cell of the free Gray-enriched category between images of two L terms is the image of an L term of that type.

## 4. Questions

**Q1 (main).** Prove (HR) for every head of L, in every dimension, including the substitution compatibility and the coherence for composable cylinders. Or give the least dimension and a head for which T(c) has no invertible L inhabitant.

**Q2 (main, the route).** Is there a reduction of (HR) to a statement over pasting contexts only, for instance by decomposing C_str(Δ) into globular pastings glued along invertible tracks and applying fullness of L and the reversibility of interchangers against invertible tracks? If so, state exactly what pasting-context coherence property of L (or of L⁺) it needs, in every dimension.

**Q3 (fallback).** (HR) for heads of dimension at most 3, or for Δ with at most two summands of positive dimension, or for operation-case heads only.

## 5. What counts as a solution

A proof or disproof of Q1 in every dimension; or a reduction answering Q2 together with a proof of the reduced statement; otherwise Q3.

# Researcher Response 1

## Strong-cylinder reification: the least-dimensional failure of the stated L

**Source:** `diagram-parametricity-r3.md`, supplied 14 December 2026.

## 0. Result and scope

For the self-contained term formation rules in §1 of the supplied file, **HR is false**. A least-dimensional counterexample is the unary composition head

\[
\Delta=(x:\star,y:\star,f:x\to y),
\qquad
c=\operatorname{coh}_{\Delta,x\to y}[\operatorname{id}_{\Delta}].
\]

The head has dimension **1** and its track has dimension **2**. The track type has a forward L inhabitant, but its opposite type has **no L inhabitant**. Consequently no inhabitant of the track type is invertible in the syntactic sense required by R3. Ordinary binary 1-cell composition gives a second counterexample at the same dimension.

The reason is precise: the stated terms are variables and `coh` applications. Neither listed coherence rule obtains an inverse from an `inv` annotation. Deleting such annotations therefore preserves every derivation. A finite strict 2-category then separates the forward and reverse track types.

**Scope distinction.** The repository's broader marked calculus has an additional inverse rule, (DES), in `spec/03-invertibility-markings.md` §§3.3 and 3.9. That rule is absent from R3's self-contained L grammar; R3 instead mentions inverses when describing L⁺. The theorem here does **not** refute HR for a language that imports (DES). If R3 intends that additional rule implicitly, the inverse-enabled HR problem is not resolved by this counterexample. Both the distinction and the precise point where the proof stops applying are established below. [R3, Marks]

| Question in R3 | Answer for the stated variables/`coh` grammar |
|---|---|
| Q1: HR for every head | False; the displayed dimension-1 operation head is a least-dimensional counterexample |
| Q1: substitution and composable-cylinder coherence | The conjunction fails already at the required inverse term for one cylinder |
| Q2: derive HR from the stated fullness and reversibility results | Those results cannot imply HR in this grammar; the missing inverse already fails over a marked globe |
| Q3: heads of dimension at most 3 | False; the counterexample has dimension 1 |
| Q3: at most two positive-dimensional summands | False; the unary arity has one suspension summand and no positive-dimensional desuspended factor |
| Q3: operation-case heads only | False; the counterexample is an operation-case head |

These are answers about the calculus explicitly presented in the attachment. They are not an assertion that the inverse-enabled project formulation has been settled.

## 1. The rules used in the proof

The attachment specifies the following data.

1. Contexts are finite CaTT contexts, with optional marks on declarations.
2. Types are `⋆` and dependent arrow types.
3. Terms are variables or `coh_{P,B}[σ]`, with P a globular pasting context.
4. The coherence case checks equality in the free strict Gray-enriched category and full variable support.
5. The operation case checks that the two endpoint images are the boundary of the total cell of P.
6. No definitional equations besides substitution are added.
7. An invertible L term must have an opposite-direction L term, followed by the specified recursive cancellation witnesses. [R3, §§1–2]

In particular, R3 does not list a rule with conclusion `a⁻¹ : v → u` from an assumption that `a : u → v` is marked `inv`. Restricting semantic valuations to ones where a has an inverse does not, by itself, add an expression for that inverse.

There is another possible reading of “declared invertible”: require the declaration itself to satisfy the later definition using actual L inverse terms. Under that reading the displayed generic cylinder is not justified by the listed finite declarations. The argument below also proves that its variable f̂ has no opposite-direction L term. One must therefore either read the mark semantically, as above, or supply an additional syntactic rule or inverse data; one cannot obtain the latter just by requiring it of a fresh variable.

This omission is not present in the broader project specification. Its (DES) rule produces left and right inverse terms and cancellation terms, and (DES-inv) propagates invertibility to the results. Section 3.9 identifies these operations with projections from the declared invertibility scheme. The R2 theory also listed inverses and their witnesses among its extra formers. These are additional syntactic rules, so the two specifications must be distinguished. [Marks, §§3.3, 3.9; R2, §1]

## 2. Mark erasure

For a marked context Γ, let EΓ be the context obtained by deleting its annotations. Its variable declarations, variable types, and declaration order are unchanged. Erasure acts identically on term expressions and types, and componentwise on substitutions.

**Lemma 2.1.** For the rules listed in §1 of R3,

\[
\Gamma\vdash t:A
\quad\Longrightarrow\quad
E\Gamma\vdash t:EA.
\tag{2.1}
\]

The corresponding assertions hold for well-formed contexts, types, and substitutions.

**Proof.** Induct simultaneously on the four kinds of derivations.

- A variable remains declared at its original type.
- Context extension, arrow-type formation, and substitution have the same ordinary typing premises after erasure. Any additional requirement that a substitution preserve annotations is removed when the target annotations are erased.
- For `coh_{P,t→u}[σ]`, the pasting arity P is unchanged. So are its variable-support sets, its free strict Gray-enriched category, the images of t and u, and the total-cell boundary. Either of the two original side conditions therefore remains true. The induction hypothesis provides the erased substitution.
- The substitution equations are equations of the same expressions and remain valid.

These exhaust the stated formation rules. ∎

The lemma is about **derivations**. It does not assert that a model of EΓ respects the semantic marks of Γ. The proof below first erases a purported derivation, then interprets that different judgment in a model of EΓ. The distinction is essential.

If (DES) is added, this induction fails at (DES): after removing the premise asserting invertibility, there is no rule deriving the inverse expression. Thus the lemma makes no claim about the project's inverse-enabled calculus.

## 3. The finite target

Define a strict 2-category S by the hom categories

\[
S(X,X)=1,
\qquad S(Y,Y)=1,
\qquad S(X,Y)=[1],
\qquad S(Y,X)=\varnothing.
\tag{3.1}
\]

Write p and q for the two 1-cells X→Y, and a for the unique nonidentity 2-cell in that hom category:

\[
a:p\Rightarrow q.
\]

Here is the complete list through dimension 2.

| Dimension | Cells |
|---|---|
| 0 | X, Y |
| 1 | 1_X, 1_Y, p, q |
| 2 | 1_(1_X), 1_(1_Y), 1_p, 1_q, a |

Vertical composition is composition in the displayed hom categories. Horizontal composition consists of identity whiskerings. All higher cells are identities. All associativity, identity, and interchange equations hold strictly; the accompanying executable checks every composable instance in these finite sets.

This is also a strict Gray-enriched category: each hom is an ordinary category with only identity cells in higher dimensions, and each defined enrichment composition has at most one nonterminal, nonempty hom factor. Its composition maps are therefore the unit maps for the Gray tensor. No nontrivial interchange is required.

The decisive calculation is

\[
S(X,Y)(p,q)=\{a\},
\qquad
S(X,Y)(q,p)=\varnothing.
\tag{3.2}
\]

### Why the stated L rules are sound in this target

An assignment to an unmarked arity P extends to a strict Gray-enriched map from its free category \(\mathfrak F(P)\). Interpret an operation-case head by the image of its total cell. Interpret a coherence-case head by the identity cell on its common endpoint image. Substitution transports these cells along the assigned terms. Both cases have the required source and target by the corresponding side condition. Induction on terms then supplies an interpretation of every L derivation. This uses exactly the free-category and side-condition semantics stated in R3.

There is also a direct realization in the intended category of higher categories: take X to be the terminal category 1, Y to be the category [1], and p,q:1→[1] to select 0 and 1. The natural transformation a has component 0→1. A transformation q⇒p would require an arrow 1→0 in [1], which does not exist. Thus the same obstruction can be read in the intended semantics after erasure.

## 4. An admitted head of dimension 1

Take the globular pasting context

\[
\Delta=(x:\star,y:\star,f:x\to y).
\]

Its total cell is f. Hence

\[
c=\operatorname{coh}_{\Delta,x\to y}[\operatorname{id}_{\Delta}]
\tag{4.1}
\]

is admitted by the operation case, with strict image

\[
\llbracket c\rrbracket=f.
\tag{4.2}
\]

Equation (4.2) is an equality of strict images. It is not a definitional equality of the expressions c and f.

Write c⁻ and c⁺ for the two endpoint instances of c. The strong-cylinder context in R3 has the following declarations, in dependency order:

\[
\begin{gathered}
x^-:\star,\ y^-:\star,\ f^-:x^-\to y^-,\\
x^+:\star,\ y^+:\star,\ f^+:x^+\to y^+,\\
h_x:x^-\to x^+,\qquad h_y:y^-\to y^+,\\
\widehat f:h_y\circ f^-\Rightarrow f^+\circ h_x
\quad\text{with mark inv}.
\end{gathered}
\tag{4.3}
\]

The proper boundary terms of c are x and y. Their tracks are already the supplied variables h_x and h_y; no choice of a higher boundary track is involved in this example.

The requested type is

\[
T(c)=
\bigl(h_y\circ c^-\bigr)
\Rightarrow
\bigl(c^+\circ h_x\bigr).
\tag{4.4}
\]

An opposite-direction term would have type

\[
T(c)^{\mathrm{rev}}=
\bigl(c^+\circ h_x\bigr)
\Rightarrow
\bigl(h_y\circ c^-\bigr).
\tag{4.5}
\]

## 5. Nonderivability and minimality

Interpret the **erasure** of (4.3) in S by

| Declaration | Assigned cell |
|---|---|
| x⁻, x⁺ | X |
| y⁻, y⁺ | Y |
| f⁻ | p |
| f⁺ | q |
| h_x | 1_X |
| h_y | 1_Y |
| f̂ | a |

Every type is respected. In particular, the final declaration becomes

\[
a:1_Y\circ p\Rightarrow q\circ1_X,
\]

which is exactly a:p⇒q by the strict unit laws. Equation (4.2) implies that c⁻ and c⁺ evaluate to p and q. Consequently

\[
\llbracket T(c)\rrbracket=\{a:p\Rightarrow q\},
\qquad
\llbracket T(c)^{\mathrm{rev}}\rrbracket=\varnothing.
\tag{5.1}
\]

**Theorem 5.2.** There is no L term of type (4.5) over the marked context (4.3). Hence (4.4) has no invertible L inhabitant.

**Proof.** Suppose an L term M of type (4.5) existed. Lemma 2.1 would give the same expression at the erased type over the erased context. Soundness in the preceding assignment would give a 2-cell q⇒p in S. Equation (3.2) says there is no such cell, a contradiction.

If N:T(c) were invertible in R3's sense, its inverse data would include such an M. Therefore no N can be invertible. ∎

This proof does not use a noninvertible valuation of a marked context. The assignment is deliberately a valuation of the erased context, after applying a derivation-preservation lemma. It also does not depend on an arbitrary choice of boundary-track terms: only the two prescribed 1-cell legs appear in the proper boundary.

The proof excludes every finite expression at the reverse type. In particular, an arbitrarily elaborate composite of coherences cannot avoid it. An infinite family of proposed cancellation witnesses would still have to begin with a finite opposite-direction L term, so coinductive invertibility cannot avoid it either.

**Corollary 5.3 (least dimension).** The least possible failing head dimension is 1; the corresponding track dimension is 2.

**Proof.** The coherence constructor in R3 is admitted only at arrow types. It therefore creates no dimension-0 head. The head (4.1) has dimension 1 and fails by Theorem 5.2. ∎

This is a least-dimension result, not a claim that every dimension-1 head fails. The identity head at x has an invertible track comparing h_x∘1 and 1∘h_x, supplied by unit coherences.

## 6. The forward track does exist

The failure is specifically the absence of a reverse term.

Over the pasting arity Δ, the terms c and f have the same strict image. The stipulated fullness on pasting contexts therefore supplies exact-boundary L terms

\[
\kappa:c\Rightarrow f,
\qquad
\bar\kappa:f\Rightarrow c
\tag{6.1}
\]

with identity images. Their two composites have the same images as the appropriate identity terms. Applying fullness again to the identity cells gives the cancellation comparisons.

For the coinductive step, let W consist of all positive-dimensional L terms over this fixed Δ whose Gray images are identities. For any w in W, fullness applied to the reversed exact boundary and the identity image supplies a reverse in W. Fullness applied to its two composites and the identity terms supplies both cancellation witnesses in W. Thus W is a postfixed class for the definition of weak invertibility, and every member of W is coinductively invertible. In particular κ and κ̄ have the required recursive witnesses. Equivalently, in the usual dependency-closed support convention, the needed comparisons here are coherence-case heads on Δ.

The following paste is consequently an L term at exactly (4.4):

\[
h_yc^-
\xRightarrow{h_y\kappa^-}
h_yf^-
\xRightarrow{\widehat f}
f^+h_x
\xRightarrow{\bar\kappa^+h_x}
c^+h_x.
\tag{6.2}
\]

The superscripts on κ and κ̄ here mean endpoint substitution, not inversion. Whiskering and the chosen vertical composition are existing L heads. The pasted term has image a in S. Theorem 5.2 rules out a reverse of this term and of every other possible term at the same type.

## 7. Ordinary binary composition gives the same failure

The counterexample does not depend on retaining a separate unary composition head in an implementation. Take

\[
\Delta_2=(x:\star,y:\star,f:x\to y,z:\star,g:y\to z)
\]

and its operation-case composition head

\[
c_2=\operatorname{coh}_{\Delta_2,x\to z}[\operatorname{id}_{\Delta_2}].
\]

Its strict image is g∘f. Assign its erased cylinder to S by

\[
\begin{gathered}
x^\pm=y^\pm=X,\qquad z^\pm=Y,\\
f^-=f^+=1_X,\qquad g^-=p,\qquad g^+=q,\\
h_x=h_y=1_X,\qquad h_z=1_Y,\\
\widehat f=1_{1_X},\qquad \widehat g=a.
\end{gathered}
\tag{7.1}
\]

These assignments respect every erased declaration. The endpoint instances of c₂ have values p and q. Its forward track type is again p⇒q, and its reverse is q⇒p. Lemma 2.1 and soundness therefore give the same nonderivability conclusion.

## 8. Q2: the missing pasting-context assertion is already false

The proposed reduction uses fullness on pasting contexts and reversible interchangers. Neither result can create the first missing inverse term.

### 8.1 A marked globe detects the problem

Consider the marked 2-globe

\[
P=(X:\star,Y:\star,p:X\to Y,q:X\to Y,
a:p\Rightarrow q\ [\mathrm{inv}]).
\tag{8.1}
\]

Its underlying unmarked context is a globular pasting context. The candidate pasting-context property

\[
P\vdash r:q\Rightarrow p
\tag{8.2}
\]

is false for the stated L syntax: erase the annotation and use the identity assignment of its generators into S. There is no cell q⇒p.

Thus a proposed proof that uses marked tracks as reversible gluing data needs a property stronger than the supplied unlocalized fullness. It needs syntactic access to the reverse of a marked generic cell. That necessary local step already fails on (8.1), before any decomposition of a large cylinder.

### 8.2 Fullness and localization have different targets

The given fullness theorem lifts cells of \(\mathfrak F(P)\). In (8.1), the unlocalized free category has a:p⇒q and no reverse. Fullness cannot lift a nonexistent reverse.

After formally inverting a, the localized category does have a reverse. Lifting that new cell would require fullness against the localized free category, with the same exact syntactic boundary. Theorem 5.2 and (8.2) show that this stronger lifting statement is false for an unchanged variables/`coh` language. The localization operation has added a semantic cell for which that language has no term.

This is the precise failure of the proposed route. It is not a claim that no logical reformulation of HR using pasting contexts is possible. It is a proof that no sound reduction to the stated true properties of L can establish the false conclusion HR, and that the requisite inverse-access assertion over marked globes fails.

### 8.3 The quoted interchanger formula assumes an inverse

R3's formula for reversing a naturality/interchanger cell starts with f, an inverse g, and their cancellation witnesses. Whiskering the cell at g and using those witnesses is a conditional construction from these terms. It does not produce g from a semantic annotation.

Accordingly, the reversibility fact is compatible with the counterexample when “invertible” means invertible by supplied terms. If it is read as an unconditional inverse-elimination rule for every annotated variable, then it adds syntax beyond §1. That reading is the inverse-enabled specification discussed next.

## 9. Q3 and the coherence requirements

The unary arity is

\[
\Delta=D^1=\Sigma D^0.
\]

It has one suspension summand. In the notation of R3, its sole desuspended factor Θ₁=D⁰ has dimension 0. Hence it meets the “at most two positive-dimensional summands” restriction whether the phrase counts suspension summands or positive-dimensional factors Θᵢ.

The head is an operation-case head of dimension 1. Therefore it simultaneously refutes all three requested fallback classes:

| Restricted statement | Why the same counterexample applies |
|---|---|
| HR for every head of dimension at most 3 | 1≤3 |
| HR for every arity with at most two positive-dimensional summands | Δ has only one summand, with a dimension-0 desuspension |
| HR for operation-case heads | The head is admitted by the operation case |

Substitution compatibility and coherence for a string of cylinders are further requirements on a family of invertible tracks. Such a family would in particular give an invertible term for (4.4). Since that single term cannot exist, neither strengthened conjunction can hold. No additional argument about strings of cylinders is necessary to refute them.

## 10. What changes when inverse rules are supplied

The project marking specification provides, schematically, from `t : u→v` and `t inv`,

\[
t^{-\ell},t^{-r}:v\to u,
\]

as well as left and right cancellation terms, which are themselves marked invertible. These recursive marks supply the higher witnesses. The premise is used by the term formation rule, so mark erasure is no longer valid for the produced terms. [Marks, §3.3]

With an inverse of f̂ available, the unary example has a reverse paste

\[
c^+h_x
\xRightarrow{\kappa^+h_x}
f^+h_x
\xRightarrow{\widehat f^{-1}}
h_yf^-
\xRightarrow{h_y\bar\kappa^-}
h_yc^-.
\tag{10.1}
\]

The cancellation witnesses for (6.2) and (10.1) are pastes of the supplied inverse witnesses, those for κ and κ̄, and the associativity and unit coherences. This explicitly shows why the present example is not a counterexample to the inverse-enabled calculus.

Adding access to the marked tracks' inverses does not require marking every mixed interchanger invertible. It is a smaller change than the full L⁺ extension described in R3. It removes the obstruction proved here, but it does not by itself prove all-dimensional HR for the new language.

The separate distinction between a semantic invertibility condition and explicit syntax for its witnesses also appears in ICaTT: Benjamin–Champin–Markakis add a type of coinductive invertibility structures to CaTT. Their result concerns that extended type theory; it is not an inverse-elimination theorem for an unchanged variables/`coh` grammar. [ICaTT]

**Status if (DES) was intended implicitly.** The full all-dimensional head reification theorem, including substitution compatibility and coherent composition of cylinders, is not proved or disproved by the erasure argument. The finite model S is not an admissible valuation of its marked generic cylinder, and inverse terms using (DES) cannot be erased. Calling the present counterexample a refutation of that formulation would be incorrect. Appendix A proves the smaller positive statement that every dimension-one head has an invertible track, with choices compatible with substitution, once inverse data are supplied; it does not claim the full cylinder-composition coherence clause.

## 11. Executable verification and its limits

Run:

```bash
python3 verify_diagram_parametricity_r3.py --output diagram-parametricity-r3-verification.json
```

The script uses only the Python standard library. It checks all cells and composable tuples of the specified finite strict 2-category, then evaluates the unary and binary erased-cylinder assignments. The recorded results are:

| Check | Result |
|---|---:|
| 0-cells | 2 |
| 1-cells | 4 |
| 2-cells | 5 |
| Composable 1-cell pairs | 6 |
| Composable vertical 2-cell pairs | 6 |
| Composable horizontal 2-cell pairs | 8 |
| 1-cell associativity instances | 8 |
| Vertical associativity instances | 7 |
| Horizontal associativity instances | 11 |
| Interchange instances | 10 |
| Forward 2-cells p⇒q | 1 |
| Reverse 2-cells q⇒p | 0 |

All checks pass. The executable verifies the finite semantic certificate. It does not enumerate L terms or formalize the whole typing system. Universal nonderivability follows from the derivation-induction proof of Lemma 2.1 and the soundness argument in §3, together with the finite certificate.

## 12. References and source audit

- **[R3]** The supplied `diagram-parametricity-r3.md`, especially §§1–3. It explicitly lists variables and coherence applications as L terms and describes inverses as part of the related L⁺ extension.
- **[R2]** [The pinned previous-round problem and response](https://github.com/AHartNtkn/CaTTExp/blob/1d2e6b9964e1b661fc1eb020ddb9899886b4752b/notes/conjectures/answered/diagram-parametricity-r2-2026-12-14.md). Its §1 lists marked-cell inverses and their witnesses as extra formers of the larger theory.
- **[Marks]** [The pinned marking specification](https://github.com/AHartNtkn/CaTTExp/blob/1d2e6b9964e1b661fc1eb020ddb9899886b4752b/spec/03-invertibility-markings.md), §§3.3 and 3.9. These give (DES), (DES-inv), and the interpretation of the invertibility scheme through projections.
- **[Fullness]** [The pinned lax side-condition completeness note](https://github.com/AHartNtkn/CaTTExp/blob/1d2e6b9964e1b661fc1eb020ddb9899886b4752b/notes/lax-sc-completeness.md), §1. Its FULL property lifts cells of the stated free Gray category with prescribed syntactic boundaries. It is not a lifting theorem for a newly localized category in an unchanged syntax.
- **[ICaTT]** Thibaut Benjamin, Camil Champin, and Ioannis Markakis, [A type theory for invertibility in weak ω-categories](https://arxiv.org/abs/2602.16602), revised 19 November 2026. Used here only for the stated addition of explicit invertibility-structure syntax, not as a proof of HR.

For the literal self-contained L, Theorem 5.2 and Corollary 5.3 supply the requested least-dimensional negative answer. If “declared invertible” imports the project's inverse scheme, the specification has changed at exactly the rule used in Lemma 2.1, and this report does not claim a resolution of that different HR assertion.

## Appendix A. A proved positive fragment with inverse data

**Theorem A.1.** Suppose each generic positive-dimensional track has accessible L terms for its inverse and recursive cancellation witnesses, as in the project's (DES) extension. Every dimension-one base-L head then has an invertible track term. These terms and their inverse witnesses can be chosen compatibly with substitution. This theorem does not assert coherent compatibility with composition of cylinders in every dimension.

**Proof.** A dimension-one operation head has a path arity

\[
x_0\xrightarrow{f_1}x_1\xrightarrow{f_2}\cdots
\xrightarrow{f_n}x_n.
\]

Indeed, any higher-dimensional variable would force the total Gray cell to have higher dimension. A dimension-one coherence-case head has point arity: its endpoints are 0-terms, hence variables, and full support forces the arity to consist of that single variable. It is the identity head. These cases exhaust the dimension-one heads.

For a path operation head c_n, fix

\[
b_1=f_1,\qquad b_{n+1}=f_{n+1}\circ b_n.
\]

The strict images of c_n and b_n are the same path. Fullness and the postfixed-class argument in §6 give an invertible exact-boundary connector κ_n:c_n⇒b_n over this path arity. Fix its inverse data there once.

Let the supplied tracks be

\[
\widehat f_i:h_i f_i^-\Rightarrow f_i^+h_{i-1}.
\]

Construct β_n:h_n b_n^-⇒b_n^+h_0 as follows. Set β₁=f̂₁. For the inductive step, use the following complete sequence, with a the associator from (uv)w to u(vw):

\[
\begin{aligned}
h_{n+1}(f_{n+1}^-b_n^-)
&\xRightarrow{a^{-1}}(h_{n+1}f_{n+1}^-)b_n^-\\
&\xRightarrow{\widehat f_{n+1}\,b_n^-}(f_{n+1}^+h_n)b_n^-\\
&\xRightarrow{a}f_{n+1}^+(h_nb_n^-)\\
&\xRightarrow{f_{n+1}^+\beta_n}f_{n+1}^+(b_n^+h_0)\\
&\xRightarrow{a^{-1}}(f_{n+1}^+b_n^+)h_0.
\end{aligned}
\tag{A.1}
\]

Every step is a permitted whiskering or associativity term at the displayed boundary. Associators have identity strict image over a path arity, so §6 supplies their inverse data. Each input track is invertible by hypothesis.

Whiskering preserves these inverse data: whisker the reverse and its cancellation witnesses, and insert the functoriality and unit coherences. A composite has the reverse-ordered composite of the chosen inverses; associativity and unit coherences reduce each cancellation to the supplied cancellation terms. The same construction on the cancellation terms produces the recursive witnesses. Thus every β_n is invertible.

Now paste

\[
h_nc_n^-
\xRightarrow{h_n\kappa_n^-}
h_nb_n^-
\xRightarrow{\beta_n}
b_n^+h_0
\xRightarrow{(\kappa_n^+)^{-1}h_0}
c_n^+h_0.
\tag{A.2}
\]

This has exactly T(c_n) as its type, and all its factors are invertible. For the identity head, the required term is the unitor paste

\[
h1_{x^-}\xRightarrow{r_h}h\xRightarrow{\ell_h^{-1}}1_{x^+}h.
\tag{A.3}
\]

Finally, fix these terms and their witnesses over the generic arities, and define each instance by substitution into them. Substitution preserves their types and witnesses, and the substitution equations give compatibility on the nose. ∎

### Why this does not close the inverse-enabled HR problem

HR additionally asks for coherent comparisons for composed cylinders in every dimension. The construction above proves track inhabitation, invertibility, and substitution compatibility for dimension-one heads; it does not construct that entire coherence family.

For higher heads, fullness would transfer a known track for an exact-boundary normal form N(c) to c using endpoint connectors, just as in (A.2). But obtaining such an N(c) with a track is a further requirement. An arbitrary strict atomic expression may need lower-boundary corrections. Those correcting cells can have the same dimension as c, so assuming their tracks in an induction on dimension would be circular.

The missing positive step is therefore a relative construction of the required higher Gray-prism pastes with the already chosen weak boundaries, together with their cylinder-composition comparisons. Fullness can fill the resulting pasting arities after that construction; it does not supply the construction for a nonglobular cylinder. No proof of this step, and no counterexample to it in the inverse-enabled calculus, is claimed here.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted as an answer to the question as written. That question omitted the inverse destructors, so (HR) for the project's calculus is still open.** The error was in our prompt, not in the response.

- *Scripts.* The evidence zip is in `tools/researcher-checks/diagram-parametricity-r3-evidence.zip`. I extracted it to a fresh directory, copied it to a separate run directory, and ran `python3 -I verify_diagram_parametricity_r3.py --output …`. Exit 0: the 2-category S (2, 4 and 5 cells) passes every associativity, unit and interchange instance, and both erased cylinder assignments give one forward 2-cell p ⇒ q and no reverse.
- *The counterexample is correct for the calculus the prompt stated.* §1 of our prompt listed the terms as variables and `coh` only, and read `inv` marks semantically. It never stated (DES)/(DES-inv) (spec §3.3), which build t⁻ˡ, t⁻ʳ, λ_t, ρ_t from `t inv`. Without those rules, mark erasure (Lemma 2.1) is a valid induction. The finite model S then refutes the reverse type over the unary operation head on D¹. I checked the erasure induction and the assignment (§§4–5).
- *Why this is not a counterexample for the project.* The project's L has (DES) with (DES-inv), and the marks of λ_t and ρ_t give the higher witnesses. With f̂⁻¹ available, (10.1) is a reverse paste. The response says so itself (§10) and does not claim the inverse-enabled case.
- *Positive fragment, Appendix A.1.* With (DES), every dimension-1 head has an invertible track, chosen compatibly with substitution: an exact-boundary connector κ_n from fullness, the inductive associator paste (A.1), and the unitor paste (A.3) for identities. I checked the case split for dimension-1 heads: path arities for the operation case, the point arity (the identity head) for the coherence case. I also checked the paste (A.2). It does not cover the coherence across composed cylinders.
- *What remains.* (HR) with (DES) for heads of dimension ≥ 2, plus coherence across composed cylinders. The response names the missing step: a relative construction of the Gray-prism pastes with already chosen weak boundaries. Correcting lower-boundary cells can have the same dimension as c, so a naive induction on dimension is circular. Round 4 states (DES) explicitly and asks for the general theorem: `conjectures/outbox/diagram-parametricity-r4.md`.
